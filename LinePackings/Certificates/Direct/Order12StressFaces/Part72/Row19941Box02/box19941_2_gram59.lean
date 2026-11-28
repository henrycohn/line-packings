module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box02.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box02.Bounds

/-! # Gram checks for row 19941 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box19941_2_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_2_gram3_right.bind (run row19941Orientation.signs 2 0xb051b731))).map Grid.toRows)
private def box19941_2_gram59_run0 : Option (Grid 12) := box19941_2_gram59_run0Rows.map Grid.ofRows
private theorem box19941_2_gram59_run0_eq : (box19941_2_gram3_right.bind (run row19941Orientation.signs 2 0xb051b731)) = box19941_2_gram59_run0 := by decide +kernel

private theorem box19941_2_gram59_run : box19941_2_gram3_right.bind (run row19941Orientation.signs 2 0xb051b731) = box19941_2_gram59_run0 :=
  box19941_2_gram59_run0_eq

private def box19941_2_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_2_gram59_run0 0 0 4 11 (62096059921958) false).map Grid.toRows)
private def box19941_2_gram59_left : Option (Grid 12) := box19941_2_gram59_leftRows.map Grid.ofRows
private theorem box19941_2_gram59_left_eq : splitChild? row19941Orientation.signs box19941_2_gram59_run0 0 0 4 11 (62096059921958) false = box19941_2_gram59_left := by decide +kernel

private def box19941_2_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_2_gram59_run0 0 0 4 11 (62096059921958) true).map Grid.toRows)
private def box19941_2_gram59_right : Option (Grid 12) := box19941_2_gram59_rightRows.map Grid.ofRows
private theorem box19941_2_gram59_right_eq : splitChild? row19941Orientation.signs box19941_2_gram59_run0 0 0 4 11 (62096059921958) true = box19941_2_gram59_right := by decide +kernel

private def box19941_2_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_2_gram59_left.bind (run row19941Orientation.signs 1 0xb341))).map Grid.toRows)
private def box19941_2_gram60_run0 : Option (Grid 12) := box19941_2_gram60_run0Rows.map Grid.ofRows
private theorem box19941_2_gram60_run0_eq : (box19941_2_gram59_left.bind (run row19941Orientation.signs 1 0xb341)) = box19941_2_gram60_run0 := by decide +kernel

private theorem box19941_2_gram60_run : box19941_2_gram59_left.bind (run row19941Orientation.signs 1 0xb341) = box19941_2_gram60_run0 :=
  box19941_2_gram60_run0_eq

private def box19941_2_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_2_gram60_run0 0 0 3 11 (-140623496732483) false).map Grid.toRows)
private def box19941_2_gram60_left : Option (Grid 12) := box19941_2_gram60_leftRows.map Grid.ofRows
private theorem box19941_2_gram60_left_eq : splitChild? row19941Orientation.signs box19941_2_gram60_run0 0 0 3 11 (-140623496732483) false = box19941_2_gram60_left := by decide +kernel

private def box19941_2_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_2_gram60_run0 0 0 3 11 (-140623496732483) true).map Grid.toRows)
private def box19941_2_gram60_right : Option (Grid 12) := box19941_2_gram60_rightRows.map Grid.ofRows
private theorem box19941_2_gram60_right_eq : splitChild? row19941Orientation.signs box19941_2_gram60_run0 0 0 3 11 (-140623496732483) true = box19941_2_gram60_right := by decide +kernel

private def box19941_2_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_2_gram60_left.bind (run row19941Orientation.signs 25 0xb1837183817387b3b07343b1b341b731b0318031b183817387b381b3b341b183817387b381b3b341b1838173708187b381b3))).map Grid.toRows)
private def box19941_2_gram61_run0 : Option (Grid 12) := box19941_2_gram61_run0Rows.map Grid.ofRows
private theorem box19941_2_gram61_run0_eq : (box19941_2_gram60_left.bind (run row19941Orientation.signs 25 0xb1837183817387b3b07343b1b341b731b0318031b183817387b381b3b341b183817387b381b3b341b1838173708187b381b3)) = box19941_2_gram61_run0 := by decide +kernel

private theorem box19941_2_gram61_run : box19941_2_gram60_left.bind (run row19941Orientation.signs 25 0xb1837183817387b3b07343b1b341b731b0318031b183817387b381b3b341b183817387b381b3b341b1838173708187b381b3) = box19941_2_gram61_run0 :=
  box19941_2_gram61_run0_eq

private def box19941_2_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_2_gram61_run0 0 0 4 11 (38388397075799) false).map Grid.toRows)
private def box19941_2_gram61_left : Option (Grid 12) := box19941_2_gram61_leftRows.map Grid.ofRows
private theorem box19941_2_gram61_left_eq : splitChild? row19941Orientation.signs box19941_2_gram61_run0 0 0 4 11 (38388397075799) false = box19941_2_gram61_left := by decide +kernel

private def box19941_2_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_2_gram61_run0 0 0 4 11 (38388397075799) true).map Grid.toRows)
private def box19941_2_gram61_right : Option (Grid 12) := box19941_2_gram61_rightRows.map Grid.ofRows
private theorem box19941_2_gram61_right_eq : splitChild? row19941Orientation.signs box19941_2_gram61_run0 0 0 4 11 (38388397075799) true = box19941_2_gram61_right := by decide +kernel

private def box19941_2_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_2_gram61_left.bind (run row19941Orientation.signs 32 0x80b4b0948094906292318490b98093b890626052923190318031403184b0b94093b850b49184b0739062605254b143b1b341b731923184b0b94050b49184b183817390626052923190318031403184b093b850b4918487b381b3b07354b143b1b971b341b73184b0))).map Grid.toRows)
private def box19941_2_gram62_run0 : Option (Grid 12) := box19941_2_gram62_run0Rows.map Grid.ofRows
private theorem box19941_2_gram62_run0_eq : (box19941_2_gram61_left.bind (run row19941Orientation.signs 32 0x80b4b0948094906292318490b98093b890626052923190318031403184b0b94093b850b49184b0739062605254b143b1b341b731923184b0b94050b49184b183817390626052923190318031403184b093b850b4918487b381b3b07354b143b1b971b341b73184b0)) = box19941_2_gram62_run0 := by decide +kernel

private def box19941_2_gram62_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_2_gram62_run0.bind (run row19941Orientation.signs 20 0x80b4b0948094906292318490b98093b890626052923190318031403184b0b94093b850b49184b073))).map Grid.toRows)
private def box19941_2_gram62_run32 : Option (Grid 12) := box19941_2_gram62_run32Rows.map Grid.ofRows
private theorem box19941_2_gram62_run32_eq : (box19941_2_gram62_run0.bind (run row19941Orientation.signs 20 0x80b4b0948094906292318490b98093b890626052923190318031403184b0b94093b850b49184b073)) = box19941_2_gram62_run32 := by decide +kernel

private theorem box19941_2_gram62_run : box19941_2_gram61_left.bind (run row19941Orientation.signs 52 0x80b4b0948094906292318490b98093b890626052923190318031403184b0b94093b850b49184b0739062605254b143b1b341b731923184b0b94050b49184b183817390626052923190318031403184b093b850b4918487b381b3b07354b143b1b971b341b73184b0) = box19941_2_gram62_run32 :=
  run_from_eq row19941Orientation.signs 32 20 0x80b4b0948094906292318490b98093b890626052923190318031403184b0b94093b850b49184b0739062605254b143b1b341b731923184b0b94050b49184b183817390626052923190318031403184b093b850b4918487b381b3b07354b143b1b971b341b73184b0 box19941_2_gram62_run0_eq (box19941_2_gram62_run32_eq)

def box19941_2_gram62 : Tree 12 := .close 52 0x80b4b0948094906292318490b98093b890626052923190318031403184b0b94093b850b49184b0739062605254b143b1b341b731923184b0b94050b49184b183817390626052923190318031403184b093b850b4918487b381b3b07354b143b1b971b341b73184b0
private theorem box19941_2_gram62_checked : box19941_2_gram62.checkToFrom row19941Orientation.signs (fun _ => false) box19941_2_gram61_left = true :=
  Tree.checkToFrom_close_eq box19941_2_gram62_run (by decide +kernel)

private def box19941_2_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_2_gram61_right.bind (run row19941Orientation.signs 32 0x80949062605250b1847192318031403184b043b0918487b381b3b18371838173b07343b18471b341873190318031403184b043b074ba93b8918487b381b3b073b341403184b043b0))).map Grid.toRows)
private def box19941_2_gram63_run0 : Option (Grid 12) := box19941_2_gram63_run0Rows.map Grid.ofRows
private theorem box19941_2_gram63_run0_eq : (box19941_2_gram61_right.bind (run row19941Orientation.signs 32 0x80949062605250b1847192318031403184b043b0918487b381b3b18371838173b07343b18471b341873190318031403184b043b074ba93b8918487b381b3b073b341403184b043b0)) = box19941_2_gram63_run0 := by decide +kernel

private def box19941_2_gram63_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_2_gram63_run0.bind (run row19941Orientation.signs 4 0x80949062605250b1))).map Grid.toRows)
private def box19941_2_gram63_run32 : Option (Grid 12) := box19941_2_gram63_run32Rows.map Grid.ofRows
private theorem box19941_2_gram63_run32_eq : (box19941_2_gram63_run0.bind (run row19941Orientation.signs 4 0x80949062605250b1)) = box19941_2_gram63_run32 := by decide +kernel

private theorem box19941_2_gram63_run : box19941_2_gram61_right.bind (run row19941Orientation.signs 36 0x80949062605250b1847192318031403184b043b0918487b381b3b18371838173b07343b18471b341873190318031403184b043b074ba93b8918487b381b3b073b341403184b043b0) = box19941_2_gram63_run32 :=
  run_from_eq row19941Orientation.signs 32 4 0x80949062605250b1847192318031403184b043b0918487b381b3b18371838173b07343b18471b341873190318031403184b043b074ba93b8918487b381b3b073b341403184b043b0 box19941_2_gram63_run0_eq (box19941_2_gram63_run32_eq)

def box19941_2_gram63 : Tree 12 := .close 36 0x80949062605250b1847192318031403184b043b0918487b381b3b18371838173b07343b18471b341873190318031403184b043b074ba93b8918487b381b3b073b341403184b043b0
private theorem box19941_2_gram63_checked : box19941_2_gram63.checkToFrom row19941Orientation.signs (fun _ => false) box19941_2_gram61_right = true :=
  Tree.checkToFrom_close_eq box19941_2_gram63_run (by decide +kernel)

def box19941_2_gram61 : Tree 12 := .split 25 0xb1837183817387b3b07343b1b341b731b0318031b183817387b381b3b341b183817387b381b3b341b1838173708187b381b3 4 11 (38388397075799) box19941_2_gram62 box19941_2_gram63
private theorem box19941_2_gram61_checked : box19941_2_gram61.checkToFrom row19941Orientation.signs (fun _ => false) box19941_2_gram60_left = true :=
  Tree.checkToFrom_split_eq box19941_2_gram61_run box19941_2_gram61_left_eq box19941_2_gram61_right_eq box19941_2_gram62_checked box19941_2_gram63_checked

private def box19941_2_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_2_gram60_right.bind (run row19941Orientation.signs 2 0x817387b3))).map Grid.toRows)
private def box19941_2_gram64_run0 : Option (Grid 12) := box19941_2_gram64_run0Rows.map Grid.ofRows
private theorem box19941_2_gram64_run0_eq : (box19941_2_gram60_right.bind (run row19941Orientation.signs 2 0x817387b3)) = box19941_2_gram64_run0 := by decide +kernel

private theorem box19941_2_gram64_run : box19941_2_gram60_right.bind (run row19941Orientation.signs 2 0x817387b3) = box19941_2_gram64_run0 :=
  box19941_2_gram64_run0_eq

private def box19941_2_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_2_gram64_run0 0 0 1 11 (85803722768117) false).map Grid.toRows)
private def box19941_2_gram64_left : Option (Grid 12) := box19941_2_gram64_leftRows.map Grid.ofRows
private theorem box19941_2_gram64_left_eq : splitChild? row19941Orientation.signs box19941_2_gram64_run0 0 0 1 11 (85803722768117) false = box19941_2_gram64_left := by decide +kernel

private def box19941_2_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_2_gram64_run0 0 0 1 11 (85803722768117) true).map Grid.toRows)
private def box19941_2_gram64_right : Option (Grid 12) := box19941_2_gram64_rightRows.map Grid.ofRows
private theorem box19941_2_gram64_right_eq : splitChild? row19941Orientation.signs box19941_2_gram64_run0 0 0 1 11 (85803722768117) true = box19941_2_gram64_right := by decide +kernel

private def box19941_2_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_2_gram64_left.bind (run row19941Orientation.signs 2 0xb251b051))).map Grid.toRows)
private def box19941_2_gram65_run0 : Option (Grid 12) := box19941_2_gram65_run0Rows.map Grid.ofRows
private theorem box19941_2_gram65_run0_eq : (box19941_2_gram64_left.bind (run row19941Orientation.signs 2 0xb251b051)) = box19941_2_gram65_run0 := by decide +kernel

private theorem box19941_2_gram65_run : box19941_2_gram64_left.bind (run row19941Orientation.signs 2 0xb251b051) = box19941_2_gram65_run0 :=
  box19941_2_gram65_run0_eq

private def box19941_2_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_2_gram65_run0 0 0 4 11 (38388397075799) false).map Grid.toRows)
private def box19941_2_gram65_left : Option (Grid 12) := box19941_2_gram65_leftRows.map Grid.ofRows
private theorem box19941_2_gram65_left_eq : splitChild? row19941Orientation.signs box19941_2_gram65_run0 0 0 4 11 (38388397075799) false = box19941_2_gram65_left := by decide +kernel

private def box19941_2_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_2_gram65_run0 0 0 4 11 (38388397075799) true).map Grid.toRows)
private def box19941_2_gram65_right : Option (Grid 12) := box19941_2_gram65_rightRows.map Grid.ofRows
private theorem box19941_2_gram65_right_eq : splitChild? row19941Orientation.signs box19941_2_gram65_run0 0 0 4 11 (38388397075799) true = box19941_2_gram65_right := by decide +kernel

private def box19941_2_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_2_gram65_left.bind (run row19941Orientation.signs 3 0xa2b5a5b4a1b4))).map Grid.toRows)
private def box19941_2_gram66_run0 : Option (Grid 12) := box19941_2_gram66_run0Rows.map Grid.ofRows
private theorem box19941_2_gram66_run0_eq : (box19941_2_gram65_left.bind (run row19941Orientation.signs 3 0xa2b5a5b4a1b4)) = box19941_2_gram66_run0 := by decide +kernel

private theorem box19941_2_gram66_run : box19941_2_gram65_left.bind (run row19941Orientation.signs 3 0xa2b5a5b4a1b4) = box19941_2_gram66_run0 :=
  box19941_2_gram66_run0_eq

private def box19941_2_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_2_gram66_run0 0 0 3 11 (-125067441173380) false).map Grid.toRows)
private def box19941_2_gram66_left : Option (Grid 12) := box19941_2_gram66_leftRows.map Grid.ofRows
private theorem box19941_2_gram66_left_eq : splitChild? row19941Orientation.signs box19941_2_gram66_run0 0 0 3 11 (-125067441173380) false = box19941_2_gram66_left := by decide +kernel

private def box19941_2_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_2_gram66_run0 0 0 3 11 (-125067441173380) true).map Grid.toRows)
private def box19941_2_gram66_right : Option (Grid 12) := box19941_2_gram66_rightRows.map Grid.ofRows
private theorem box19941_2_gram66_right_eq : splitChild? row19941Orientation.signs box19941_2_gram66_run0 0 0 3 11 (-125067441173380) true = box19941_2_gram66_right := by decide +kernel

private def box19941_2_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_2_gram66_left.bind (run row19941Orientation.signs 32 0xb6a7a671612060b4b6a7a671612060b4b6a7a671612060b464b0b6a7b671a671615265326320605250b184b0b07370b171838173b073708193b887b381b3b731))).map Grid.toRows)
private def box19941_2_gram67_run0 : Option (Grid 12) := box19941_2_gram67_run0Rows.map Grid.ofRows
private theorem box19941_2_gram67_run0_eq : (box19941_2_gram66_left.bind (run row19941Orientation.signs 32 0xb6a7a671612060b4b6a7a671612060b4b6a7a671612060b464b0b6a7b671a671615265326320605250b184b0b07370b171838173b073708193b887b381b3b731)) = box19941_2_gram67_run0 := by decide +kernel

private theorem box19941_2_gram67_run : box19941_2_gram66_left.bind (run row19941Orientation.signs 32 0xb6a7a671612060b4b6a7a671612060b4b6a7a671612060b464b0b6a7b671a671615265326320605250b184b0b07370b171838173b073708193b887b381b3b731) = box19941_2_gram67_run0 :=
  box19941_2_gram67_run0_eq

private def box19941_2_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_2_gram67_run0 0 0 1 11 (73949891345037) false).map Grid.toRows)
private def box19941_2_gram67_left : Option (Grid 12) := box19941_2_gram67_leftRows.map Grid.ofRows
private theorem box19941_2_gram67_left_eq : splitChild? row19941Orientation.signs box19941_2_gram67_run0 0 0 1 11 (73949891345037) false = box19941_2_gram67_left := by decide +kernel

private def box19941_2_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_2_gram67_run0 0 0 1 11 (73949891345037) true).map Grid.toRows)
private def box19941_2_gram67_right : Option (Grid 12) := box19941_2_gram67_rightRows.map Grid.ofRows
private theorem box19941_2_gram67_right_eq : splitChild? row19941Orientation.signs box19941_2_gram67_run0 0 0 1 11 (73949891345037) true = box19941_2_gram67_right := by decide +kernel

private def box19941_2_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_2_gram67_left.bind (run row19941Orientation.signs 32 0xb1808130b098809490626052653284b0b940632060b4809490629231903164b0b680b6a760b486949184b671a67184b064b06120a1b461b460b4b652605250b140b1b251b051))).map Grid.toRows)
private def box19941_2_gram68_run0 : Option (Grid 12) := box19941_2_gram68_run0Rows.map Grid.ofRows
private theorem box19941_2_gram68_run0_eq : (box19941_2_gram67_left.bind (run row19941Orientation.signs 32 0xb1808130b098809490626052653284b0b940632060b4809490629231903164b0b680b6a760b486949184b671a67184b064b06120a1b461b460b4b652605250b140b1b251b051)) = box19941_2_gram68_run0 := by decide +kernel

private def box19941_2_gram68_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_2_gram68_run0.bind (run row19941Orientation.signs 3 0xb1808130b098))).map Grid.toRows)
private def box19941_2_gram68_run32 : Option (Grid 12) := box19941_2_gram68_run32Rows.map Grid.ofRows
private theorem box19941_2_gram68_run32_eq : (box19941_2_gram68_run0.bind (run row19941Orientation.signs 3 0xb1808130b098)) = box19941_2_gram68_run32 := by decide +kernel

private theorem box19941_2_gram68_run : box19941_2_gram67_left.bind (run row19941Orientation.signs 35 0xb1808130b098809490626052653284b0b940632060b4809490629231903164b0b680b6a760b486949184b671a67184b064b06120a1b461b460b4b652605250b140b1b251b051) = box19941_2_gram68_run32 :=
  run_from_eq row19941Orientation.signs 32 3 0xb1808130b098809490626052653284b0b940632060b4809490629231903164b0b680b6a760b486949184b671a67184b064b06120a1b461b460b4b652605250b140b1b251b051 box19941_2_gram68_run0_eq (box19941_2_gram68_run32_eq)

def box19941_2_gram68 : Tree 12 := .close 35 0xb1808130b098809490626052653284b0b940632060b4809490629231903164b0b680b6a760b486949184b671a67184b064b06120a1b461b460b4b652605250b140b1b251b051
private theorem box19941_2_gram68_checked : box19941_2_gram68.checkToFrom row19941Orientation.signs (fun _ => false) box19941_2_gram67_left = true :=
  Tree.checkToFrom_close_eq box19941_2_gram68_run (by decide +kernel)

private def box19941_2_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_2_gram67_right.bind (run row19941Orientation.signs 26 0x8094906292b1b980b9404098809480739062605250b140b19231903184b060b4918487b381b370b3b07340b1b671b051b73164b0))).map Grid.toRows)
private def box19941_2_gram69_run0 : Option (Grid 12) := box19941_2_gram69_run0Rows.map Grid.ofRows
private theorem box19941_2_gram69_run0_eq : (box19941_2_gram67_right.bind (run row19941Orientation.signs 26 0x8094906292b1b980b9404098809480739062605250b140b19231903184b060b4918487b381b370b3b07340b1b671b051b73164b0)) = box19941_2_gram69_run0 := by decide +kernel

private theorem box19941_2_gram69_run : box19941_2_gram67_right.bind (run row19941Orientation.signs 26 0x8094906292b1b980b9404098809480739062605250b140b19231903184b060b4918487b381b370b3b07340b1b671b051b73164b0) = box19941_2_gram69_run0 :=
  box19941_2_gram69_run0_eq

def box19941_2_gram69 : Tree 12 := .close 26 0x8094906292b1b980b9404098809480739062605250b140b19231903184b060b4918487b381b370b3b07340b1b671b051b73164b0
private theorem box19941_2_gram69_checked : box19941_2_gram69.checkToFrom row19941Orientation.signs (fun _ => false) box19941_2_gram67_right = true :=
  Tree.checkToFrom_close_eq box19941_2_gram69_run (by decide +kernel)

def box19941_2_gram67 : Tree 12 := .split 32 0xb6a7a671612060b4b6a7a671612060b4b6a7a671612060b464b0b6a7b671a671615265326320605250b184b0b07370b171838173b073708193b887b381b3b731 1 11 (73949891345037) box19941_2_gram68 box19941_2_gram69
private theorem box19941_2_gram67_checked : box19941_2_gram67.checkToFrom row19941Orientation.signs (fun _ => false) box19941_2_gram66_left = true :=
  Tree.checkToFrom_split_eq box19941_2_gram67_run box19941_2_gram67_left_eq box19941_2_gram67_right_eq box19941_2_gram68_checked box19941_2_gram69_checked

private def box19941_2_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_2_gram66_right.bind (run row19941Orientation.signs 4 0xb073708187b381b3))).map Grid.toRows)
private def box19941_2_gram70_run0 : Option (Grid 12) := box19941_2_gram70_run0Rows.map Grid.ofRows
private theorem box19941_2_gram70_run0_eq : (box19941_2_gram66_right.bind (run row19941Orientation.signs 4 0xb073708187b381b3)) = box19941_2_gram70_run0 := by decide +kernel

private theorem box19941_2_gram70_run : box19941_2_gram66_right.bind (run row19941Orientation.signs 4 0xb073708187b381b3) = box19941_2_gram70_run0 :=
  box19941_2_gram70_run0_eq

private def box19941_2_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_2_gram70_run0 0 0 1 11 (73949891345037) false).map Grid.toRows)
private def box19941_2_gram70_left : Option (Grid 12) := box19941_2_gram70_leftRows.map Grid.ofRows
private theorem box19941_2_gram70_left_eq : splitChild? row19941Orientation.signs box19941_2_gram70_run0 0 0 1 11 (73949891345037) false = box19941_2_gram70_left := by decide +kernel

private def box19941_2_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_2_gram70_run0 0 0 1 11 (73949891345037) true).map Grid.toRows)
private def box19941_2_gram70_right : Option (Grid 12) := box19941_2_gram70_rightRows.map Grid.ofRows
private theorem box19941_2_gram70_right_eq : splitChild? row19941Orientation.signs box19941_2_gram70_run0 0 0 1 11 (73949891345037) true = box19941_2_gram70_right := by decide +kernel

private def box19941_2_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_2_gram70_left.bind (run row19941Orientation.signs 6 0x536253b13250531050b1b031))).map Grid.toRows)
private def box19941_2_gram71_run0 : Option (Grid 12) := box19941_2_gram71_run0Rows.map Grid.ofRows
private theorem box19941_2_gram71_run0_eq : (box19941_2_gram70_left.bind (run row19941Orientation.signs 6 0x536253b13250531050b1b031)) = box19941_2_gram71_run0 := by decide +kernel

private theorem box19941_2_gram71_run : box19941_2_gram70_left.bind (run row19941Orientation.signs 6 0x536253b13250531050b1b031) = box19941_2_gram71_run0 :=
  box19941_2_gram71_run0_eq

def box19941_2_gram71 : Tree 12 := .close 6 0x536253b13250531050b1b031
private theorem box19941_2_gram71_checked : box19941_2_gram71.checkToFrom row19941Orientation.signs (fun _ => false) box19941_2_gram70_left = true :=
  Tree.checkToFrom_close_eq box19941_2_gram71_run (by decide +kernel)

private def box19941_2_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_2_gram70_right.bind (run row19941Orientation.signs 32 0xb2a3a263b253a362536263b03210b6a7a27621b560b4b654a2b3b25353626052a632653250b1b671a34164b0b73063203210b6a7a276a2b372b3b073a653653270b143517051a34143b0213063206120321075ba21b5a5b4a1b4b253605254b150b1b251b051b731))).map Grid.toRows)
private def box19941_2_gram72_run0 : Option (Grid 12) := box19941_2_gram72_run0Rows.map Grid.ofRows
private theorem box19941_2_gram72_run0_eq : (box19941_2_gram70_right.bind (run row19941Orientation.signs 32 0xb2a3a263b253a362536263b03210b6a7a27621b560b4b654a2b3b25353626052a632653250b1b671a34164b0b73063203210b6a7a276a2b372b3b073a653653270b143517051a34143b0213063206120321075ba21b5a5b4a1b4b253605254b150b1b251b051b731)) = box19941_2_gram72_run0 := by decide +kernel

private def box19941_2_gram72_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_2_gram72_run0.bind (run row19941Orientation.signs 20 0xb2a3a263b253a362536263b03210b6a7a27621b560b4b654a2b3b25353626052a632653250b1b671))).map Grid.toRows)
private def box19941_2_gram72_run32 : Option (Grid 12) := box19941_2_gram72_run32Rows.map Grid.ofRows
private theorem box19941_2_gram72_run32_eq : (box19941_2_gram72_run0.bind (run row19941Orientation.signs 20 0xb2a3a263b253a362536263b03210b6a7a27621b560b4b654a2b3b25353626052a632653250b1b671)) = box19941_2_gram72_run32 := by decide +kernel

private theorem box19941_2_gram72_run : box19941_2_gram70_right.bind (run row19941Orientation.signs 52 0xb2a3a263b253a362536263b03210b6a7a27621b560b4b654a2b3b25353626052a632653250b1b671a34164b0b73063203210b6a7a276a2b372b3b073a653653270b143517051a34143b0213063206120321075ba21b5a5b4a1b4b253605254b150b1b251b051b731) = box19941_2_gram72_run32 :=
  run_from_eq row19941Orientation.signs 32 20 0xb2a3a263b253a362536263b03210b6a7a27621b560b4b654a2b3b25353626052a632653250b1b671a34164b0b73063203210b6a7a276a2b372b3b073a653653270b143517051a34143b0213063206120321075ba21b5a5b4a1b4b253605254b150b1b251b051b731 box19941_2_gram72_run0_eq (box19941_2_gram72_run32_eq)

def box19941_2_gram72 : Tree 12 := .close 52 0xb2a3a263b253a362536263b03210b6a7a27621b560b4b654a2b3b25353626052a632653250b1b671a34164b0b73063203210b6a7a276a2b372b3b073a653653270b143517051a34143b0213063206120321075ba21b5a5b4a1b4b253605254b150b1b251b051b731
private theorem box19941_2_gram72_checked : box19941_2_gram72.checkToFrom row19941Orientation.signs (fun _ => false) box19941_2_gram70_right = true :=
  Tree.checkToFrom_close_eq box19941_2_gram72_run (by decide +kernel)

def box19941_2_gram70 : Tree 12 := .split 4 0xb073708187b381b3 1 11 (73949891345037) box19941_2_gram71 box19941_2_gram72
private theorem box19941_2_gram70_checked : box19941_2_gram70.checkToFrom row19941Orientation.signs (fun _ => false) box19941_2_gram66_right = true :=
  Tree.checkToFrom_split_eq box19941_2_gram70_run box19941_2_gram70_left_eq box19941_2_gram70_right_eq box19941_2_gram71_checked box19941_2_gram72_checked

def box19941_2_gram66 : Tree 12 := .split 3 0xa2b5a5b4a1b4 3 11 (-125067441173380) box19941_2_gram67 box19941_2_gram70
private theorem box19941_2_gram66_checked : box19941_2_gram66.checkToFrom row19941Orientation.signs (fun _ => false) box19941_2_gram65_left = true :=
  Tree.checkToFrom_split_eq box19941_2_gram66_run box19941_2_gram66_left_eq box19941_2_gram66_right_eq box19941_2_gram67_checked box19941_2_gram70_checked

private def box19941_2_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_2_gram65_right.bind (run row19941Orientation.signs 32 0xb6a7a6536153615265326320605250b1b073b75474ba71ba75b4b754703174ba71ba75b4b75474bab75474ba70b4b754a34175ba74bab7544351a05175ba74baa5b4a1b474b154b1))).map Grid.toRows)
private def box19941_2_gram73_run0 : Option (Grid 12) := box19941_2_gram73_run0Rows.map Grid.ofRows
private theorem box19941_2_gram73_run0_eq : (box19941_2_gram65_right.bind (run row19941Orientation.signs 32 0xb6a7a6536153615265326320605250b1b073b75474ba71ba75b4b754703174ba71ba75b4b75474bab75474ba70b4b754a34175ba74bab7544351a05175ba74baa5b4a1b474b154b1)) = box19941_2_gram73_run0 := by decide +kernel

private def box19941_2_gram73_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_2_gram73_run0.bind (run row19941Orientation.signs 4 0xb6a7a65361536152))).map Grid.toRows)
private def box19941_2_gram73_run32 : Option (Grid 12) := box19941_2_gram73_run32Rows.map Grid.ofRows
private theorem box19941_2_gram73_run32_eq : (box19941_2_gram73_run0.bind (run row19941Orientation.signs 4 0xb6a7a65361536152)) = box19941_2_gram73_run32 := by decide +kernel

private theorem box19941_2_gram73_run : box19941_2_gram65_right.bind (run row19941Orientation.signs 36 0xb6a7a6536153615265326320605250b1b073b75474ba71ba75b4b754703174ba71ba75b4b75474bab75474ba70b4b754a34175ba74bab7544351a05175ba74baa5b4a1b474b154b1) = box19941_2_gram73_run32 :=
  run_from_eq row19941Orientation.signs 32 4 0xb6a7a6536153615265326320605250b1b073b75474ba71ba75b4b754703174ba71ba75b4b75474bab75474ba70b4b754a34175ba74bab7544351a05175ba74baa5b4a1b474b154b1 box19941_2_gram73_run0_eq (box19941_2_gram73_run32_eq)

private def box19941_2_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_2_gram73_run32 0 0 3 11 (-125067441173380) false).map Grid.toRows)
private def box19941_2_gram73_left : Option (Grid 12) := box19941_2_gram73_leftRows.map Grid.ofRows
private theorem box19941_2_gram73_left_eq : splitChild? row19941Orientation.signs box19941_2_gram73_run32 0 0 3 11 (-125067441173380) false = box19941_2_gram73_left := by decide +kernel

private def box19941_2_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_2_gram73_run32 0 0 3 11 (-125067441173380) true).map Grid.toRows)
private def box19941_2_gram73_right : Option (Grid 12) := box19941_2_gram73_rightRows.map Grid.ofRows
private theorem box19941_2_gram73_right_eq : splitChild? row19941Orientation.signs box19941_2_gram73_run32 0 0 3 11 (-125067441173380) true = box19941_2_gram73_right := by decide +kernel

private def box19941_2_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_2_gram73_left.bind (run row19941Orientation.signs 32 0x30b88094b05480b39062506292717261b05184b061b460b49764b654b0545062653264b16120b6a7637561b460b46532b680a680b6a763758694653264b1a6806120b6a7637561b460b4869491847253653264b1b6719031a8b084b0a68063206120a08775b4a0b460b4869491848173605264b150b140b1a8b084b0612074bab6a7a08761b460b4a8b387b381b3b07364b140b1b671b731))).map Grid.toRows)
private def box19941_2_gram74_run0 : Option (Grid 12) := box19941_2_gram74_run0Rows.map Grid.ofRows
private theorem box19941_2_gram74_run0_eq : (box19941_2_gram73_left.bind (run row19941Orientation.signs 32 0x30b88094b05480b39062506292717261b05184b061b460b49764b654b0545062653264b16120b6a7637561b460b46532b680a680b6a763758694653264b1a6806120b6a7637561b460b4869491847253653264b1b6719031a8b084b0a68063206120a08775b4a0b460b4869491848173605264b150b140b1a8b084b0612074bab6a7a08761b460b4a8b387b381b3b07364b140b1b671b731)) = box19941_2_gram74_run0 := by decide +kernel

private def box19941_2_gram74_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_2_gram74_run0.bind (run row19941Orientation.signs 32 0x30b88094b05480b39062506292717261b05184b061b460b49764b654b0545062653264b16120b6a7637561b460b46532b680a680b6a763758694653264b1a6806120b6a7637561b460b4869491847253653264b1b6719031))).map Grid.toRows)
private def box19941_2_gram74_run32 : Option (Grid 12) := box19941_2_gram74_run32Rows.map Grid.ofRows
private theorem box19941_2_gram74_run32_eq : (box19941_2_gram74_run0.bind (run row19941Orientation.signs 32 0x30b88094b05480b39062506292717261b05184b061b460b49764b654b0545062653264b16120b6a7637561b460b46532b680a680b6a763758694653264b1a6806120b6a7637561b460b4869491847253653264b1b6719031)) = box19941_2_gram74_run32 := by decide +kernel

private def box19941_2_gram74_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_2_gram74_run32.bind (run row19941Orientation.signs 12 0x30b88094b05480b39062506292717261b05184b061b460b4))).map Grid.toRows)
private def box19941_2_gram74_run64 : Option (Grid 12) := box19941_2_gram74_run64Rows.map Grid.ofRows
private theorem box19941_2_gram74_run64_eq : (box19941_2_gram74_run32.bind (run row19941Orientation.signs 12 0x30b88094b05480b39062506292717261b05184b061b460b4)) = box19941_2_gram74_run64 := by decide +kernel

private theorem box19941_2_gram74_run : box19941_2_gram73_left.bind (run row19941Orientation.signs 76 0x30b88094b05480b39062506292717261b05184b061b460b49764b654b0545062653264b16120b6a7637561b460b46532b680a680b6a763758694653264b1a6806120b6a7637561b460b4869491847253653264b1b6719031a8b084b0a68063206120a08775b4a0b460b4869491848173605264b150b140b1a8b084b0612074bab6a7a08761b460b4a8b387b381b3b07364b140b1b671b731) = box19941_2_gram74_run64 :=
  run_from_eq row19941Orientation.signs 32 44 0x30b88094b05480b39062506292717261b05184b061b460b49764b654b0545062653264b16120b6a7637561b460b46532b680a680b6a763758694653264b1a6806120b6a7637561b460b4869491847253653264b1b6719031a8b084b0a68063206120a08775b4a0b460b4869491848173605264b150b140b1a8b084b0612074bab6a7a08761b460b4a8b387b381b3b07364b140b1b671b731 box19941_2_gram74_run0_eq (run_from_eq row19941Orientation.signs 32 12 0x30b88094b05480b39062506292717261b05184b061b460b49764b654b0545062653264b16120b6a7637561b460b46532b680a680b6a763758694653264b1a6806120b6a7637561b460b4869491847253653264b1b6719031 box19941_2_gram74_run32_eq (box19941_2_gram74_run64_eq))

def box19941_2_gram74 : Tree 12 := .close 76 0x30b88094b05480b39062506292717261b05184b061b460b49764b654b0545062653264b16120b6a7637561b460b46532b680a680b6a763758694653264b1a6806120b6a7637561b460b4869491847253653264b1b6719031a8b084b0a68063206120a08775b4a0b460b4869491848173605264b150b140b1a8b084b0612074bab6a7a08761b460b4a8b387b381b3b07364b140b1b671b731
private theorem box19941_2_gram74_checked : box19941_2_gram74.checkToFrom row19941Orientation.signs (fun _ => false) box19941_2_gram73_left = true :=
  Tree.checkToFrom_close_eq box19941_2_gram74_run (by decide +kernel)

private def box19941_2_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_2_gram73_right.bind (run row19941Orientation.signs 32 0x631061ba61b460b4b054b653506261526052653263b0b6306320b6a760b4b6546052a6b150b140b164b0b6806120b6a761b460b48694b073a653653284b064b0b7306320b073605250b140b1b671b730b073))).map Grid.toRows)
private def box19941_2_gram75_run0 : Option (Grid 12) := box19941_2_gram75_run0Rows.map Grid.ofRows
private theorem box19941_2_gram75_run0_eq : (box19941_2_gram73_right.bind (run row19941Orientation.signs 32 0x631061ba61b460b4b054b653506261526052653263b0b6306320b6a760b4b6546052a6b150b140b164b0b6806120b6a761b460b48694b073a653653284b064b0b7306320b073605250b140b1b671b730b073)) = box19941_2_gram75_run0 := by decide +kernel

private def box19941_2_gram75_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_2_gram75_run0.bind (run row19941Orientation.signs 9 0x631061ba61b460b4b054b653506261526052))).map Grid.toRows)
private def box19941_2_gram75_run32 : Option (Grid 12) := box19941_2_gram75_run32Rows.map Grid.ofRows
private theorem box19941_2_gram75_run32_eq : (box19941_2_gram75_run0.bind (run row19941Orientation.signs 9 0x631061ba61b460b4b054b653506261526052)) = box19941_2_gram75_run32 := by decide +kernel

private theorem box19941_2_gram75_run : box19941_2_gram73_right.bind (run row19941Orientation.signs 41 0x631061ba61b460b4b054b653506261526052653263b0b6306320b6a760b4b6546052a6b150b140b164b0b6806120b6a761b460b48694b073a653653284b064b0b7306320b073605250b140b1b671b730b073) = box19941_2_gram75_run32 :=
  run_from_eq row19941Orientation.signs 32 9 0x631061ba61b460b4b054b653506261526052653263b0b6306320b6a760b4b6546052a6b150b140b164b0b6806120b6a761b460b48694b073a653653284b064b0b7306320b073605250b140b1b671b730b073 box19941_2_gram75_run0_eq (box19941_2_gram75_run32_eq)

def box19941_2_gram75 : Tree 12 := .close 41 0x631061ba61b460b4b054b653506261526052653263b0b6306320b6a760b4b6546052a6b150b140b164b0b6806120b6a761b460b48694b073a653653284b064b0b7306320b073605250b140b1b671b730b073
private theorem box19941_2_gram75_checked : box19941_2_gram75.checkToFrom row19941Orientation.signs (fun _ => false) box19941_2_gram73_right = true :=
  Tree.checkToFrom_close_eq box19941_2_gram75_run (by decide +kernel)

def box19941_2_gram73 : Tree 12 := .split 36 0xb6a7a6536153615265326320605250b1b073b75474ba71ba75b4b754703174ba71ba75b4b75474bab75474ba70b4b754a34175ba74bab7544351a05175ba74baa5b4a1b474b154b1 3 11 (-125067441173380) box19941_2_gram74 box19941_2_gram75
private theorem box19941_2_gram73_checked : box19941_2_gram73.checkToFrom row19941Orientation.signs (fun _ => false) box19941_2_gram65_right = true :=
  Tree.checkToFrom_split_eq box19941_2_gram73_run box19941_2_gram73_left_eq box19941_2_gram73_right_eq box19941_2_gram74_checked box19941_2_gram75_checked

def box19941_2_gram65 : Tree 12 := .split 2 0xb251b051 4 11 (38388397075799) box19941_2_gram66 box19941_2_gram73
private theorem box19941_2_gram65_checked : box19941_2_gram65.checkToFrom row19941Orientation.signs (fun _ => false) box19941_2_gram64_left = true :=
  Tree.checkToFrom_split_eq box19941_2_gram65_run box19941_2_gram65_left_eq box19941_2_gram65_right_eq box19941_2_gram66_checked box19941_2_gram73_checked

private def box19941_2_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_2_gram64_right.bind (run row19941Orientation.signs 14 0xb67165326320605250b1b07370817541873181b354b1b251b051b731))).map Grid.toRows)
private def box19941_2_gram76_run0 : Option (Grid 12) := box19941_2_gram76_run0Rows.map Grid.ofRows
private theorem box19941_2_gram76_run0_eq : (box19941_2_gram64_right.bind (run row19941Orientation.signs 14 0xb67165326320605250b1b07370817541873181b354b1b251b051b731)) = box19941_2_gram76_run0 := by decide +kernel

private theorem box19941_2_gram76_run : box19941_2_gram64_right.bind (run row19941Orientation.signs 14 0xb67165326320605250b1b07370817541873181b354b1b251b051b731) = box19941_2_gram76_run0 :=
  box19941_2_gram76_run0_eq

private def box19941_2_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_2_gram76_run0 0 0 4 11 (38388397075799) false).map Grid.toRows)
private def box19941_2_gram76_left : Option (Grid 12) := box19941_2_gram76_leftRows.map Grid.ofRows
private theorem box19941_2_gram76_left_eq : splitChild? row19941Orientation.signs box19941_2_gram76_run0 0 0 4 11 (38388397075799) false = box19941_2_gram76_left := by decide +kernel

private def box19941_2_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_2_gram76_run0 0 0 4 11 (38388397075799) true).map Grid.toRows)
private def box19941_2_gram76_right : Option (Grid 12) := box19941_2_gram76_rightRows.map Grid.ofRows
private theorem box19941_2_gram76_right_eq : splitChild? row19941Orientation.signs box19941_2_gram76_run0 0 0 4 11 (38388397075799) true = box19941_2_gram76_right := by decide +kernel

private def box19941_2_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_2_gram76_left.bind (run row19941Orientation.signs 32 0x429642b521b5b26592659564b654b2a3b073a263a65395626532b051954164b063b06370b730b6a79184b65470b3b073a65350626052b0516370b730652060b450b4b65470b35062605240b1b05164b06520b6a760b450b4b654a653506240b1b05164b06520b6a760b4b654a65350626052b05164b065206320b6a760b450b4b654b07350626052a6326532b05170b460b4b054506264b06320b6a760b450b4b654b0736052a632653264b0b6806320b6a770b460b450b48694b07374536052a632b67184b064b06120b6a775b470b460b450b4b073a6537453a2536532b671a34164b063206120b6a775b470b4a653745360524351a341a2b5a5b475b4a1b450b4745354b143b1))).map Grid.toRows)
private def box19941_2_gram77_run0 : Option (Grid 12) := box19941_2_gram77_run0Rows.map Grid.ofRows
private theorem box19941_2_gram77_run0_eq : (box19941_2_gram76_left.bind (run row19941Orientation.signs 32 0x429642b521b5b26592659564b654b2a3b073a263a65395626532b051954164b063b06370b730b6a79184b65470b3b073a65350626052b0516370b730652060b450b4b65470b35062605240b1b05164b06520b6a760b450b4b654a653506240b1b05164b06520b6a760b4b654a65350626052b05164b065206320b6a760b450b4b654b07350626052a6326532b05170b460b4b054506264b06320b6a760b450b4b654b0736052a632653264b0b6806320b6a770b460b450b48694b07374536052a632b67184b064b06120b6a775b470b460b450b4b073a6537453a2536532b671a34164b063206120b6a775b470b4a653745360524351a341a2b5a5b475b4a1b450b4745354b143b1)) = box19941_2_gram77_run0 := by decide +kernel

private def box19941_2_gram77_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_2_gram77_run0.bind (run row19941Orientation.signs 32 0x429642b521b5b26592659564b654b2a3b073a263a65395626532b051954164b063b06370b730b6a79184b65470b3b073a65350626052b0516370b730652060b450b4b65470b35062605240b1b05164b06520b6a760b450b4b654a653506240b1b05164b06520b6a760b4b654a65350626052b05164b065206320b6a760b450b4b654b07350626052a6326532b05170b460b4b054506264b06320b6a760b450b4b654b0736052a632653264b0b6806320b6a770b460b450b48694b07374536052a632b67184b064b0))).map Grid.toRows)
private def box19941_2_gram77_run32 : Option (Grid 12) := box19941_2_gram77_run32Rows.map Grid.ofRows
private theorem box19941_2_gram77_run32_eq : (box19941_2_gram77_run0.bind (run row19941Orientation.signs 32 0x429642b521b5b26592659564b654b2a3b073a263a65395626532b051954164b063b06370b730b6a79184b65470b3b073a65350626052b0516370b730652060b450b4b65470b35062605240b1b05164b06520b6a760b450b4b654a653506240b1b05164b06520b6a760b4b654a65350626052b05164b065206320b6a760b450b4b654b07350626052a6326532b05170b460b4b054506264b06320b6a760b450b4b654b0736052a632653264b0b6806320b6a770b460b450b48694b07374536052a632b67184b064b0)) = box19941_2_gram77_run32 := by decide +kernel

private def box19941_2_gram77_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_2_gram77_run32.bind (run row19941Orientation.signs 32 0x429642b521b5b26592659564b654b2a3b073a263a65395626532b051954164b063b06370b730b6a79184b65470b3b073a65350626052b0516370b730652060b450b4b65470b35062605240b1b05164b06520b6a760b450b4b654a653506240b1b05164b06520b6a760b4b654a65350626052b05164b065206320b6a760b450b4b654b07350626052))).map Grid.toRows)
private def box19941_2_gram77_run64 : Option (Grid 12) := box19941_2_gram77_run64Rows.map Grid.ofRows
private theorem box19941_2_gram77_run64_eq : (box19941_2_gram77_run32.bind (run row19941Orientation.signs 32 0x429642b521b5b26592659564b654b2a3b073a263a65395626532b051954164b063b06370b730b6a79184b65470b3b073a65350626052b0516370b730652060b450b4b65470b35062605240b1b05164b06520b6a760b450b4b654a653506240b1b05164b06520b6a760b4b654a65350626052b05164b065206320b6a760b450b4b654b07350626052)) = box19941_2_gram77_run64 := by decide +kernel

private def box19941_2_gram77_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_2_gram77_run64.bind (run row19941Orientation.signs 32 0x429642b521b5b26592659564b654b2a3b073a263a65395626532b051954164b063b06370b730b6a79184b65470b3b073a65350626052b0516370b730652060b450b4b65470b35062))).map Grid.toRows)
private def box19941_2_gram77_run96 : Option (Grid 12) := box19941_2_gram77_run96Rows.map Grid.ofRows
private theorem box19941_2_gram77_run96_eq : (box19941_2_gram77_run64.bind (run row19941Orientation.signs 32 0x429642b521b5b26592659564b654b2a3b073a263a65395626532b051954164b063b06370b730b6a79184b65470b3b073a65350626052b0516370b730652060b450b4b65470b35062)) = box19941_2_gram77_run96 := by decide +kernel

private def box19941_2_gram77_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_2_gram77_run96.bind (run row19941Orientation.signs 4 0x429642b521b5b265))).map Grid.toRows)
private def box19941_2_gram77_run128 : Option (Grid 12) := box19941_2_gram77_run128Rows.map Grid.ofRows
private theorem box19941_2_gram77_run128_eq : (box19941_2_gram77_run96.bind (run row19941Orientation.signs 4 0x429642b521b5b265)) = box19941_2_gram77_run128 := by decide +kernel

private theorem box19941_2_gram77_run : box19941_2_gram76_left.bind (run row19941Orientation.signs 132 0x429642b521b5b26592659564b654b2a3b073a263a65395626532b051954164b063b06370b730b6a79184b65470b3b073a65350626052b0516370b730652060b450b4b65470b35062605240b1b05164b06520b6a760b450b4b654a653506240b1b05164b06520b6a760b4b654a65350626052b05164b065206320b6a760b450b4b654b07350626052a6326532b05170b460b4b054506264b06320b6a760b450b4b654b0736052a632653264b0b6806320b6a770b460b450b48694b07374536052a632b67184b064b06120b6a775b470b460b450b4b073a6537453a2536532b671a34164b063206120b6a775b470b4a653745360524351a341a2b5a5b475b4a1b450b4745354b143b1) = box19941_2_gram77_run128 :=
  run_from_eq row19941Orientation.signs 32 100 0x429642b521b5b26592659564b654b2a3b073a263a65395626532b051954164b063b06370b730b6a79184b65470b3b073a65350626052b0516370b730652060b450b4b65470b35062605240b1b05164b06520b6a760b450b4b654a653506240b1b05164b06520b6a760b4b654a65350626052b05164b065206320b6a760b450b4b654b07350626052a6326532b05170b460b4b054506264b06320b6a760b450b4b654b0736052a632653264b0b6806320b6a770b460b450b48694b07374536052a632b67184b064b06120b6a775b470b460b450b4b073a6537453a2536532b671a34164b063206120b6a775b470b4a653745360524351a341a2b5a5b475b4a1b450b4745354b143b1 box19941_2_gram77_run0_eq (run_from_eq row19941Orientation.signs 32 68 0x429642b521b5b26592659564b654b2a3b073a263a65395626532b051954164b063b06370b730b6a79184b65470b3b073a65350626052b0516370b730652060b450b4b65470b35062605240b1b05164b06520b6a760b450b4b654a653506240b1b05164b06520b6a760b4b654a65350626052b05164b065206320b6a760b450b4b654b07350626052a6326532b05170b460b4b054506264b06320b6a760b450b4b654b0736052a632653264b0b6806320b6a770b460b450b48694b07374536052a632b67184b064b0 box19941_2_gram77_run32_eq (run_from_eq row19941Orientation.signs 32 36 0x429642b521b5b26592659564b654b2a3b073a263a65395626532b051954164b063b06370b730b6a79184b65470b3b073a65350626052b0516370b730652060b450b4b65470b35062605240b1b05164b06520b6a760b450b4b654a653506240b1b05164b06520b6a760b4b654a65350626052b05164b065206320b6a760b450b4b654b07350626052 box19941_2_gram77_run64_eq (run_from_eq row19941Orientation.signs 32 4 0x429642b521b5b26592659564b654b2a3b073a263a65395626532b051954164b063b06370b730b6a79184b65470b3b073a65350626052b0516370b730652060b450b4b65470b35062 box19941_2_gram77_run96_eq (box19941_2_gram77_run128_eq))))

private def box19941_2_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_2_gram77_run128 0 0 3 11 (-125067441173380) false).map Grid.toRows)
private def box19941_2_gram77_left : Option (Grid 12) := box19941_2_gram77_leftRows.map Grid.ofRows
private theorem box19941_2_gram77_left_eq : splitChild? row19941Orientation.signs box19941_2_gram77_run128 0 0 3 11 (-125067441173380) false = box19941_2_gram77_left := by decide +kernel

private def box19941_2_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_2_gram77_run128 0 0 3 11 (-125067441173380) true).map Grid.toRows)
private def box19941_2_gram77_right : Option (Grid 12) := box19941_2_gram77_rightRows.map Grid.ofRows
private theorem box19941_2_gram77_right_eq : splitChild? row19941Orientation.signs box19941_2_gram77_run128 0 0 3 11 (-125067441173380) true = box19941_2_gram77_right := by decide +kernel

private def box19941_2_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_2_gram77_left.bind (run row19941Orientation.signs 3 0xb42121b0b240))).map Grid.toRows)
private def box19941_2_gram78_run0 : Option (Grid 12) := box19941_2_gram78_run0Rows.map Grid.ofRows
private theorem box19941_2_gram78_run0_eq : (box19941_2_gram77_left.bind (run row19941Orientation.signs 3 0xb42121b0b240)) = box19941_2_gram78_run0 := by decide +kernel

private theorem box19941_2_gram78_run : box19941_2_gram77_left.bind (run row19941Orientation.signs 3 0xb42121b0b240) = box19941_2_gram78_run0 :=
  box19941_2_gram78_run0_eq

def box19941_2_gram78 : Tree 12 := .close 3 0xb42121b0b240
private theorem box19941_2_gram78_checked : box19941_2_gram78.checkToFrom row19941Orientation.signs (fun _ => false) box19941_2_gram77_left = true :=
  Tree.checkToFrom_close_eq box19941_2_gram78_run (by decide +kernel)

private def box19941_2_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_2_gram77_right.bind (run row19941Orientation.signs 3 0xb42121b0b240))).map Grid.toRows)
private def box19941_2_gram79_run0 : Option (Grid 12) := box19941_2_gram79_run0Rows.map Grid.ofRows
private theorem box19941_2_gram79_run0_eq : (box19941_2_gram77_right.bind (run row19941Orientation.signs 3 0xb42121b0b240)) = box19941_2_gram79_run0 := by decide +kernel

private theorem box19941_2_gram79_run : box19941_2_gram77_right.bind (run row19941Orientation.signs 3 0xb42121b0b240) = box19941_2_gram79_run0 :=
  box19941_2_gram79_run0_eq

def box19941_2_gram79 : Tree 12 := .close 3 0xb42121b0b240
private theorem box19941_2_gram79_checked : box19941_2_gram79.checkToFrom row19941Orientation.signs (fun _ => false) box19941_2_gram77_right = true :=
  Tree.checkToFrom_close_eq box19941_2_gram79_run (by decide +kernel)

def box19941_2_gram77 : Tree 12 := .split 132 0x429642b521b5b26592659564b654b2a3b073a263a65395626532b051954164b063b06370b730b6a79184b65470b3b073a65350626052b0516370b730652060b450b4b65470b35062605240b1b05164b06520b6a760b450b4b654a653506240b1b05164b06520b6a760b4b654a65350626052b05164b065206320b6a760b450b4b654b07350626052a6326532b05170b460b4b054506264b06320b6a760b450b4b654b0736052a632653264b0b6806320b6a770b460b450b48694b07374536052a632b67184b064b06120b6a775b470b460b450b4b073a6537453a2536532b671a34164b063206120b6a775b470b4a653745360524351a341a2b5a5b475b4a1b450b4745354b143b1 3 11 (-125067441173380) box19941_2_gram78 box19941_2_gram79
private theorem box19941_2_gram77_checked : box19941_2_gram77.checkToFrom row19941Orientation.signs (fun _ => false) box19941_2_gram76_left = true :=
  Tree.checkToFrom_split_eq box19941_2_gram77_run box19941_2_gram77_left_eq box19941_2_gram77_right_eq box19941_2_gram78_checked box19941_2_gram79_checked

private def box19941_2_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_2_gram76_right.bind (run row19941Orientation.signs 32 0x605265b1b65161ba60b4b654b0545062653254b664b561b5637561b460b4b6546532b6a764b56375a632653250b1b6a7a2766375b073a653a25372536532a341637575b470b4435174baa2b5a5b4a1b454b1b341))).map Grid.toRows)
private def box19941_2_gram80_run0 : Option (Grid 12) := box19941_2_gram80_run0Rows.map Grid.ofRows
private theorem box19941_2_gram80_run0_eq : (box19941_2_gram76_right.bind (run row19941Orientation.signs 32 0x605265b1b65161ba60b4b654b0545062653254b664b561b5637561b460b4b6546532b6a764b56375a632653250b1b6a7a2766375b073a653a25372536532a341637575b470b4435174baa2b5a5b4a1b454b1b341)) = box19941_2_gram80_run0 := by decide +kernel

private def box19941_2_gram80_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_2_gram80_run0.bind (run row19941Orientation.signs 10 0x605265b1b65161ba60b4b654b0545062653254b6))).map Grid.toRows)
private def box19941_2_gram80_run32 : Option (Grid 12) := box19941_2_gram80_run32Rows.map Grid.ofRows
private theorem box19941_2_gram80_run32_eq : (box19941_2_gram80_run0.bind (run row19941Orientation.signs 10 0x605265b1b65161ba60b4b654b0545062653254b6)) = box19941_2_gram80_run32 := by decide +kernel

private theorem box19941_2_gram80_run : box19941_2_gram76_right.bind (run row19941Orientation.signs 42 0x605265b1b65161ba60b4b654b0545062653254b664b561b5637561b460b4b6546532b6a764b56375a632653250b1b6a7a2766375b073a653a25372536532a341637575b470b4435174baa2b5a5b4a1b454b1b341) = box19941_2_gram80_run32 :=
  run_from_eq row19941Orientation.signs 32 10 0x605265b1b65161ba60b4b654b0545062653254b664b561b5637561b460b4b6546532b6a764b56375a632653250b1b6a7a2766375b073a653a25372536532a341637575b470b4435174baa2b5a5b4a1b454b1b341 box19941_2_gram80_run0_eq (box19941_2_gram80_run32_eq)

def box19941_2_gram80 : Tree 12 := .close 42 0x605265b1b65161ba60b4b654b0545062653254b664b561b5637561b460b4b6546532b6a764b56375a632653250b1b6a7a2766375b073a653a25372536532a341637575b470b4435174baa2b5a5b4a1b454b1b341
private theorem box19941_2_gram80_checked : box19941_2_gram80.checkToFrom row19941Orientation.signs (fun _ => false) box19941_2_gram76_right = true :=
  Tree.checkToFrom_close_eq box19941_2_gram80_run (by decide +kernel)

def box19941_2_gram76 : Tree 12 := .split 14 0xb67165326320605250b1b07370817541873181b354b1b251b051b731 4 11 (38388397075799) box19941_2_gram77 box19941_2_gram80
private theorem box19941_2_gram76_checked : box19941_2_gram76.checkToFrom row19941Orientation.signs (fun _ => false) box19941_2_gram64_right = true :=
  Tree.checkToFrom_split_eq box19941_2_gram76_run box19941_2_gram76_left_eq box19941_2_gram76_right_eq box19941_2_gram77_checked box19941_2_gram80_checked

def box19941_2_gram64 : Tree 12 := .split 2 0x817387b3 1 11 (85803722768117) box19941_2_gram65 box19941_2_gram76
private theorem box19941_2_gram64_checked : box19941_2_gram64.checkToFrom row19941Orientation.signs (fun _ => false) box19941_2_gram60_right = true :=
  Tree.checkToFrom_split_eq box19941_2_gram64_run box19941_2_gram64_left_eq box19941_2_gram64_right_eq box19941_2_gram65_checked box19941_2_gram76_checked

def box19941_2_gram60 : Tree 12 := .split 1 0xb341 3 11 (-140623496732483) box19941_2_gram61 box19941_2_gram64
private theorem box19941_2_gram60_checked : box19941_2_gram60.checkToFrom row19941Orientation.signs (fun _ => false) box19941_2_gram59_left = true :=
  Tree.checkToFrom_split_eq box19941_2_gram60_run box19941_2_gram60_left_eq box19941_2_gram60_right_eq box19941_2_gram61_checked box19941_2_gram64_checked

private def box19941_2_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_2_gram59_right.bind (run row19941Orientation.signs 32 0x219661b561b4b1749174b654653264b154b1b671b47154719271976174bab6a7637575b471b461b4b674a674b17491746152653254b1b4715471b74164b074bab6a7637597b475b491a4a974a674b174b07464b1b4715471b051b74174bab6a775b4a1b4a674b174b671b471b74174bab74174bab74174ba70b4b74174bab74174ba54b1))).map Grid.toRows)
private def box19941_2_gram81_run0 : Option (Grid 12) := box19941_2_gram81_run0Rows.map Grid.ofRows
private theorem box19941_2_gram81_run0_eq : (box19941_2_gram59_right.bind (run row19941Orientation.signs 32 0x219661b561b4b1749174b654653264b154b1b671b47154719271976174bab6a7637575b471b461b4b674a674b17491746152653254b1b4715471b74164b074bab6a7637597b475b491a4a974a674b174b07464b1b4715471b051b74174bab6a775b4a1b4a674b174b671b471b74174bab74174bab74174ba70b4b74174bab74174ba54b1)) = box19941_2_gram81_run0 := by decide +kernel

private def box19941_2_gram81_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_2_gram81_run0.bind (run row19941Orientation.signs 32 0x219661b561b4b1749174b654653264b154b1b671b47154719271976174bab6a7637575b471b461b4b674a674b17491746152653254b1b4715471b74164b074bab6a76375))).map Grid.toRows)
private def box19941_2_gram81_run32 : Option (Grid 12) := box19941_2_gram81_run32Rows.map Grid.ofRows
private theorem box19941_2_gram81_run32_eq : (box19941_2_gram81_run0.bind (run row19941Orientation.signs 32 0x219661b561b4b1749174b654653264b154b1b671b47154719271976174bab6a7637575b471b461b4b674a674b17491746152653254b1b4715471b74164b074bab6a76375)) = box19941_2_gram81_run32 := by decide +kernel

private def box19941_2_gram81_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_2_gram81_run32.bind (run row19941Orientation.signs 2 0x219661b5))).map Grid.toRows)
private def box19941_2_gram81_run64 : Option (Grid 12) := box19941_2_gram81_run64Rows.map Grid.ofRows
private theorem box19941_2_gram81_run64_eq : (box19941_2_gram81_run32.bind (run row19941Orientation.signs 2 0x219661b5)) = box19941_2_gram81_run64 := by decide +kernel

private theorem box19941_2_gram81_run : box19941_2_gram59_right.bind (run row19941Orientation.signs 66 0x219661b561b4b1749174b654653264b154b1b671b47154719271976174bab6a7637575b471b461b4b674a674b17491746152653254b1b4715471b74164b074bab6a7637597b475b491a4a974a674b174b07464b1b4715471b051b74174bab6a775b4a1b4a674b174b671b471b74174bab74174bab74174ba70b4b74174bab74174ba54b1) = box19941_2_gram81_run64 :=
  run_from_eq row19941Orientation.signs 32 34 0x219661b561b4b1749174b654653264b154b1b671b47154719271976174bab6a7637575b471b461b4b674a674b17491746152653254b1b4715471b74164b074bab6a7637597b475b491a4a974a674b174b07464b1b4715471b051b74174bab6a775b4a1b4a674b174b671b471b74174bab74174bab74174ba70b4b74174bab74174ba54b1 box19941_2_gram81_run0_eq (run_from_eq row19941Orientation.signs 32 2 0x219661b561b4b1749174b654653264b154b1b671b47154719271976174bab6a7637575b471b461b4b674a674b17491746152653254b1b4715471b74164b074bab6a76375 box19941_2_gram81_run32_eq (box19941_2_gram81_run64_eq))

def box19941_2_gram81 : Tree 12 := .close 66 0x219661b561b4b1749174b654653264b154b1b671b47154719271976174bab6a7637575b471b461b4b674a674b17491746152653254b1b4715471b74164b074bab6a7637597b475b491a4a974a674b174b07464b1b4715471b051b74174bab6a775b4a1b4a674b174b671b471b74174bab74174bab74174ba70b4b74174bab74174ba54b1
private theorem box19941_2_gram81_checked : box19941_2_gram81.checkToFrom row19941Orientation.signs (fun _ => false) box19941_2_gram59_right = true :=
  Tree.checkToFrom_close_eq box19941_2_gram81_run (by decide +kernel)

def box19941_2_gram59 : Tree 12 := .split 2 0xb051b731 4 11 (62096059921958) box19941_2_gram60 box19941_2_gram81
theorem box19941_2_gram59_checked : box19941_2_gram59.checkToFrom row19941Orientation.signs (fun _ => false) box19941_2_gram3_right = true :=
  Tree.checkToFrom_split_eq box19941_2_gram59_run box19941_2_gram59_left_eq box19941_2_gram59_right_eq box19941_2_gram60_checked box19941_2_gram81_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
