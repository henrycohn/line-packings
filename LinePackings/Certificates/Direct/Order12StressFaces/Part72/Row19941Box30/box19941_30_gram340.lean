module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box30.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box30.Bounds

/-! # Gram checks for row 19941 on coherence interval 30

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box19941_30_gram340_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram322_right.bind (run row19941Orientation.signs 7 0x653263206052b073703171baa1b4))).map Grid.toRows)
private def box19941_30_gram340_run0 : Option (Grid 12) := box19941_30_gram340_run0Rows.map Grid.ofRows
private theorem box19941_30_gram340_run0_eq : (box19941_30_gram322_right.bind (run row19941Orientation.signs 7 0x653263206052b073703171baa1b4)) = box19941_30_gram340_run0 := by decide +kernel

private theorem box19941_30_gram340_run : box19941_30_gram322_right.bind (run row19941Orientation.signs 7 0x653263206052b073703171baa1b4) = box19941_30_gram340_run0 :=
  box19941_30_gram340_run0_eq

private def box19941_30_gram340_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram340_run0 0 0 1 11 (80399494131143) false).map Grid.toRows)
private def box19941_30_gram340_left : Option (Grid 12) := box19941_30_gram340_leftRows.map Grid.ofRows
private theorem box19941_30_gram340_left_eq : splitChild? row19941Orientation.signs box19941_30_gram340_run0 0 0 1 11 (80399494131143) false = box19941_30_gram340_left := by decide +kernel

private def box19941_30_gram340_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram340_run0 0 0 1 11 (80399494131143) true).map Grid.toRows)
private def box19941_30_gram340_right : Option (Grid 12) := box19941_30_gram340_rightRows.map Grid.ofRows
private theorem box19941_30_gram340_right_eq : splitChild? row19941Orientation.signs box19941_30_gram340_run0 0 0 1 11 (80399494131143) true = box19941_30_gram340_right := by decide +kernel

private def box19941_30_gram341_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram340_left.bind (run row19941Orientation.signs 11 0xa0517031612071baa1b4b652605250b140b1b251b051))).map Grid.toRows)
private def box19941_30_gram341_run0 : Option (Grid 12) := box19941_30_gram341_run0Rows.map Grid.ofRows
private theorem box19941_30_gram341_run0_eq : (box19941_30_gram340_left.bind (run row19941Orientation.signs 11 0xa0517031612071baa1b4b652605250b140b1b251b051)) = box19941_30_gram341_run0 := by decide +kernel

private theorem box19941_30_gram341_run : box19941_30_gram340_left.bind (run row19941Orientation.signs 11 0xa0517031612071baa1b4b652605250b140b1b251b051) = box19941_30_gram341_run0 :=
  box19941_30_gram341_run0_eq

private def box19941_30_gram341_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram341_run0 0 0 3 11 (-114081575582838) false).map Grid.toRows)
private def box19941_30_gram341_left : Option (Grid 12) := box19941_30_gram341_leftRows.map Grid.ofRows
private theorem box19941_30_gram341_left_eq : splitChild? row19941Orientation.signs box19941_30_gram341_run0 0 0 3 11 (-114081575582838) false = box19941_30_gram341_left := by decide +kernel

private def box19941_30_gram341_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram341_run0 0 0 3 11 (-114081575582838) true).map Grid.toRows)
private def box19941_30_gram341_right : Option (Grid 12) := box19941_30_gram341_rightRows.map Grid.ofRows
private theorem box19941_30_gram341_right_eq : splitChild? row19941Orientation.signs box19941_30_gram341_run0 0 0 3 11 (-114081575582838) true = box19941_30_gram341_right := by decide +kernel

private def box19941_30_gram342_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram341_left.bind (run row19941Orientation.signs 32 0x60b4b67161526532637061b460b4b671b6a7615265326370a630a0b460b48073605264b150b140b1b67170316370612071ba60b487b381b3b073a3b1b671b731))).map Grid.toRows)
private def box19941_30_gram342_run0 : Option (Grid 12) := box19941_30_gram342_run0Rows.map Grid.ofRows
private theorem box19941_30_gram342_run0_eq : (box19941_30_gram341_left.bind (run row19941Orientation.signs 32 0x60b4b67161526532637061b460b4b671b6a7615265326370a630a0b460b48073605264b150b140b1b67170316370612071ba60b487b381b3b073a3b1b671b731)) = box19941_30_gram342_run0 := by decide +kernel

private theorem box19941_30_gram342_run : box19941_30_gram341_left.bind (run row19941Orientation.signs 32 0x60b4b67161526532637061b460b4b671b6a7615265326370a630a0b460b48073605264b150b140b1b67170316370612071ba60b487b381b3b073a3b1b671b731) = box19941_30_gram342_run0 :=
  box19941_30_gram342_run0_eq

private def box19941_30_gram342_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram342_run0 0 0 4 11 (69172133647245) false).map Grid.toRows)
private def box19941_30_gram342_left : Option (Grid 12) := box19941_30_gram342_leftRows.map Grid.ofRows
private theorem box19941_30_gram342_left_eq : splitChild? row19941Orientation.signs box19941_30_gram342_run0 0 0 4 11 (69172133647245) false = box19941_30_gram342_left := by decide +kernel

private def box19941_30_gram342_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram342_run0 0 0 4 11 (69172133647245) true).map Grid.toRows)
private def box19941_30_gram342_right : Option (Grid 12) := box19941_30_gram342_rightRows.map Grid.ofRows
private theorem box19941_30_gram342_right_eq : splitChild? row19941Orientation.signs box19941_30_gram342_run0 0 0 4 11 (69172133647245) true = box19941_30_gram342_right := by decide +kernel

private def box19941_30_gram343_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram342_left.bind (run row19941Orientation.signs 32 0xb8418490813080949062927197617261726061302130321021b5b26561b460b491849084b6548173653264b1b6a197819041703184b063b06370613071baa1b461b460b49184b654653264b154b140b184b06370))).map Grid.toRows)
private def box19941_30_gram343_run0 : Option (Grid 12) := box19941_30_gram343_run0Rows.map Grid.ofRows
private theorem box19941_30_gram343_run0_eq : (box19941_30_gram342_left.bind (run row19941Orientation.signs 32 0xb8418490813080949062927197617261726061302130321021b5b26561b460b491849084b6548173653264b1b6a197819041703184b063b06370613071baa1b461b460b49184b654653264b154b140b184b06370)) = box19941_30_gram343_run0 := by decide +kernel

private def box19941_30_gram343_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram343_run0.bind (run row19941Orientation.signs 10 0xb841849081308094906292719761726172606130))).map Grid.toRows)
private def box19941_30_gram343_run32 : Option (Grid 12) := box19941_30_gram343_run32Rows.map Grid.ofRows
private theorem box19941_30_gram343_run32_eq : (box19941_30_gram343_run0.bind (run row19941Orientation.signs 10 0xb841849081308094906292719761726172606130)) = box19941_30_gram343_run32 := by decide +kernel

private theorem box19941_30_gram343_run : box19941_30_gram342_left.bind (run row19941Orientation.signs 42 0xb8418490813080949062927197617261726061302130321021b5b26561b460b491849084b6548173653264b1b6a197819041703184b063b06370613071baa1b461b460b49184b654653264b154b140b184b06370) = box19941_30_gram343_run32 :=
  run_from_eq row19941Orientation.signs 32 10 0xb8418490813080949062927197617261726061302130321021b5b26561b460b491849084b6548173653264b1b6a197819041703184b063b06370613071baa1b461b460b49184b654653264b154b140b184b06370 box19941_30_gram343_run0_eq (box19941_30_gram343_run32_eq)

def box19941_30_gram343 : Tree 12 := .close 42 0xb8418490813080949062927197617261726061302130321021b5b26561b460b491849084b6548173653264b1b6a197819041703184b063b06370613071baa1b461b460b49184b654653264b154b140b184b06370
private theorem box19941_30_gram343_checked : box19941_30_gram343.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram342_left = true :=
  Tree.checkToFrom_close_eq box19941_30_gram343_run (by decide +kernel)

private def box19941_30_gram344_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram342_right.bind (run row19941Orientation.signs 21 0x63a1a671a37163a06370a3b761a7a675637561b475b1b7a1b6a1a051703175ba71baa5b4a1b460b454b1))).map Grid.toRows)
private def box19941_30_gram344_run0 : Option (Grid 12) := box19941_30_gram344_run0Rows.map Grid.ofRows
private theorem box19941_30_gram344_run0_eq : (box19941_30_gram342_right.bind (run row19941Orientation.signs 21 0x63a1a671a37163a06370a3b761a7a675637561b475b1b7a1b6a1a051703175ba71baa5b4a1b460b454b1)) = box19941_30_gram344_run0 := by decide +kernel

private theorem box19941_30_gram344_run : box19941_30_gram342_right.bind (run row19941Orientation.signs 21 0x63a1a671a37163a06370a3b761a7a675637561b475b1b7a1b6a1a051703175ba71baa5b4a1b460b454b1) = box19941_30_gram344_run0 :=
  box19941_30_gram344_run0_eq

def box19941_30_gram344 : Tree 12 := .close 21 0x63a1a671a37163a06370a3b761a7a675637561b475b1b7a1b6a1a051703175ba71baa5b4a1b460b454b1
private theorem box19941_30_gram344_checked : box19941_30_gram344.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram342_right = true :=
  Tree.checkToFrom_close_eq box19941_30_gram344_run (by decide +kernel)

def box19941_30_gram342 : Tree 12 := .split 32 0x60b4b67161526532637061b460b4b671b6a7615265326370a630a0b460b48073605264b150b140b1b67170316370612071ba60b487b381b3b073a3b1b671b731 4 11 (69172133647245) box19941_30_gram343 box19941_30_gram344
private theorem box19941_30_gram342_checked : box19941_30_gram342.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram341_left = true :=
  Tree.checkToFrom_split_eq box19941_30_gram342_run box19941_30_gram342_left_eq box19941_30_gram342_right_eq box19941_30_gram343_checked box19941_30_gram344_checked

private def box19941_30_gram345_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram341_right.bind (run row19941Orientation.signs 7 0xb153536253b13250531050b1b031))).map Grid.toRows)
private def box19941_30_gram345_run0 : Option (Grid 12) := box19941_30_gram345_run0Rows.map Grid.ofRows
private theorem box19941_30_gram345_run0_eq : (box19941_30_gram341_right.bind (run row19941Orientation.signs 7 0xb153536253b13250531050b1b031)) = box19941_30_gram345_run0 := by decide +kernel

private theorem box19941_30_gram345_run : box19941_30_gram341_right.bind (run row19941Orientation.signs 7 0xb153536253b13250531050b1b031) = box19941_30_gram345_run0 :=
  box19941_30_gram345_run0_eq

def box19941_30_gram345 : Tree 12 := .close 7 0xb153536253b13250531050b1b031
private theorem box19941_30_gram345_checked : box19941_30_gram345.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram341_right = true :=
  Tree.checkToFrom_close_eq box19941_30_gram345_run (by decide +kernel)

def box19941_30_gram341 : Tree 12 := .split 11 0xa0517031612071baa1b4b652605250b140b1b251b051 3 11 (-114081575582838) box19941_30_gram342 box19941_30_gram345
private theorem box19941_30_gram341_checked : box19941_30_gram341.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram340_left = true :=
  Tree.checkToFrom_split_eq box19941_30_gram341_run box19941_30_gram341_left_eq box19941_30_gram341_right_eq box19941_30_gram342_checked box19941_30_gram345_checked

private def box19941_30_gram346_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram340_right.bind (run row19941Orientation.signs 21 0xb6a7b67184b081738073a653653270316320612071baa1b487b36052a5b1a3b150b140b1b251b051b731))).map Grid.toRows)
private def box19941_30_gram346_run0 : Option (Grid 12) := box19941_30_gram346_run0Rows.map Grid.ofRows
private theorem box19941_30_gram346_run0_eq : (box19941_30_gram340_right.bind (run row19941Orientation.signs 21 0xb6a7b67184b081738073a653653270316320612071baa1b487b36052a5b1a3b150b140b1b251b051b731)) = box19941_30_gram346_run0 := by decide +kernel

private theorem box19941_30_gram346_run : box19941_30_gram340_right.bind (run row19941Orientation.signs 21 0xb6a7b67184b081738073a653653270316320612071baa1b487b36052a5b1a3b150b140b1b251b051b731) = box19941_30_gram346_run0 :=
  box19941_30_gram346_run0_eq

private def box19941_30_gram346_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram346_run0 0 0 3 11 (-114081575582838) false).map Grid.toRows)
private def box19941_30_gram346_left : Option (Grid 12) := box19941_30_gram346_leftRows.map Grid.ofRows
private theorem box19941_30_gram346_left_eq : splitChild? row19941Orientation.signs box19941_30_gram346_run0 0 0 3 11 (-114081575582838) false = box19941_30_gram346_left := by decide +kernel

private def box19941_30_gram346_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram346_run0 0 0 3 11 (-114081575582838) true).map Grid.toRows)
private def box19941_30_gram346_right : Option (Grid 12) := box19941_30_gram346_rightRows.map Grid.ofRows
private theorem box19941_30_gram346_right_eq : splitChild? row19941Orientation.signs box19941_30_gram346_run0 0 0 3 11 (-114081575582838) true = box19941_30_gram346_right := by decide +kernel

private def box19941_30_gram347_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram346_left.bind (run row19941Orientation.signs 32 0xb094b084906292b18490b98060949074906292b1b98190819761904184b0b98061809076b26561b460b4b9749174817380736052653264b150b140b19781b67190416370612074bab6a786a761b460b49184a8b387b381b3b07364b1b671b731b031))).map Grid.toRows)
private def box19941_30_gram347_run0 : Option (Grid 12) := box19941_30_gram347_run0Rows.map Grid.ofRows
private theorem box19941_30_gram347_run0_eq : (box19941_30_gram346_left.bind (run row19941Orientation.signs 32 0xb094b084906292b18490b98060949074906292b1b98190819761904184b0b98061809076b26561b460b4b9749174817380736052653264b150b140b19781b67190416370612074bab6a786a761b460b49184a8b387b381b3b07364b1b671b731b031)) = box19941_30_gram347_run0 := by decide +kernel

private def box19941_30_gram347_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram347_run0.bind (run row19941Orientation.signs 17 0xb094b084906292b18490b98060949074906292b1b98190819761904184b0b9806180))).map Grid.toRows)
private def box19941_30_gram347_run32 : Option (Grid 12) := box19941_30_gram347_run32Rows.map Grid.ofRows
private theorem box19941_30_gram347_run32_eq : (box19941_30_gram347_run0.bind (run row19941Orientation.signs 17 0xb094b084906292b18490b98060949074906292b1b98190819761904184b0b9806180)) = box19941_30_gram347_run32 := by decide +kernel

private theorem box19941_30_gram347_run : box19941_30_gram346_left.bind (run row19941Orientation.signs 49 0xb094b084906292b18490b98060949074906292b1b98190819761904184b0b98061809076b26561b460b4b9749174817380736052653264b150b140b19781b67190416370612074bab6a786a761b460b49184a8b387b381b3b07364b1b671b731b031) = box19941_30_gram347_run32 :=
  run_from_eq row19941Orientation.signs 32 17 0xb094b084906292b18490b98060949074906292b1b98190819761904184b0b98061809076b26561b460b4b9749174817380736052653264b150b140b19781b67190416370612074bab6a786a761b460b49184a8b387b381b3b07364b1b671b731b031 box19941_30_gram347_run0_eq (box19941_30_gram347_run32_eq)

def box19941_30_gram347 : Tree 12 := .close 49 0xb094b084906292b18490b98060949074906292b1b98190819761904184b0b98061809076b26561b460b4b9749174817380736052653264b150b140b19781b67190416370612074bab6a786a761b460b49184a8b387b381b3b07364b1b671b731b031
private theorem box19941_30_gram347_checked : box19941_30_gram347.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram346_left = true :=
  Tree.checkToFrom_close_eq box19941_30_gram347_run (by decide +kernel)

private def box19941_30_gram348_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram346_right.bind (run row19941Orientation.signs 20 0xb6a7a63060b464b1b671a0516370612060b48073605250b140b1b671612060b487b381b3b073a3b1))).map Grid.toRows)
private def box19941_30_gram348_run0 : Option (Grid 12) := box19941_30_gram348_run0Rows.map Grid.ofRows
private theorem box19941_30_gram348_run0_eq : (box19941_30_gram346_right.bind (run row19941Orientation.signs 20 0xb6a7a63060b464b1b671a0516370612060b48073605250b140b1b671612060b487b381b3b073a3b1)) = box19941_30_gram348_run0 := by decide +kernel

private theorem box19941_30_gram348_run : box19941_30_gram346_right.bind (run row19941Orientation.signs 20 0xb6a7a63060b464b1b671a0516370612060b48073605250b140b1b671612060b487b381b3b073a3b1) = box19941_30_gram348_run0 :=
  box19941_30_gram348_run0_eq

private def box19941_30_gram348_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram348_run0 0 0 4 11 (69172133647245) false).map Grid.toRows)
private def box19941_30_gram348_left : Option (Grid 12) := box19941_30_gram348_leftRows.map Grid.ofRows
private theorem box19941_30_gram348_left_eq : splitChild? row19941Orientation.signs box19941_30_gram348_run0 0 0 4 11 (69172133647245) false = box19941_30_gram348_left := by decide +kernel

private def box19941_30_gram348_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram348_run0 0 0 4 11 (69172133647245) true).map Grid.toRows)
private def box19941_30_gram348_right : Option (Grid 12) := box19941_30_gram348_rightRows.map Grid.ofRows
private theorem box19941_30_gram348_right_eq : splitChild? row19941Orientation.signs box19941_30_gram348_run0 0 0 4 11 (69172133647245) true = box19941_30_gram348_right := by decide +kernel

private def box19941_30_gram349_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram348_left.bind (run row19941Orientation.signs 32 0xb980b9409084b054b06390625062605250b140b1b6a1927197617261726061302130321021b5b26561b460b4b063653264b1b6a163b061b0b63061b460b4b654653264b19781637061b460b4b67190417031612071baa1b460b4918454b140b184b0))).map Grid.toRows)
private def box19941_30_gram349_run0 : Option (Grid 12) := box19941_30_gram349_run0Rows.map Grid.ofRows
private theorem box19941_30_gram349_run0_eq : (box19941_30_gram348_left.bind (run row19941Orientation.signs 32 0xb980b9409084b054b06390625062605250b140b1b6a1927197617261726061302130321021b5b26561b460b4b063653264b1b6a163b061b0b63061b460b4b654653264b19781637061b460b4b67190417031612071baa1b460b4918454b140b184b0)) = box19941_30_gram349_run0 := by decide +kernel

private def box19941_30_gram349_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram349_run0.bind (run row19941Orientation.signs 17 0xb980b9409084b054b06390625062605250b140b1b6a1927197617261726061302130))).map Grid.toRows)
private def box19941_30_gram349_run32 : Option (Grid 12) := box19941_30_gram349_run32Rows.map Grid.ofRows
private theorem box19941_30_gram349_run32_eq : (box19941_30_gram349_run0.bind (run row19941Orientation.signs 17 0xb980b9409084b054b06390625062605250b140b1b6a1927197617261726061302130)) = box19941_30_gram349_run32 := by decide +kernel

private theorem box19941_30_gram349_run : box19941_30_gram348_left.bind (run row19941Orientation.signs 49 0xb980b9409084b054b06390625062605250b140b1b6a1927197617261726061302130321021b5b26561b460b4b063653264b1b6a163b061b0b63061b460b4b654653264b19781637061b460b4b67190417031612071baa1b460b4918454b140b184b0) = box19941_30_gram349_run32 :=
  run_from_eq row19941Orientation.signs 32 17 0xb980b9409084b054b06390625062605250b140b1b6a1927197617261726061302130321021b5b26561b460b4b063653264b1b6a163b061b0b63061b460b4b654653264b19781637061b460b4b67190417031612071baa1b460b4918454b140b184b0 box19941_30_gram349_run0_eq (box19941_30_gram349_run32_eq)

def box19941_30_gram349 : Tree 12 := .close 49 0xb980b9409084b054b06390625062605250b140b1b6a1927197617261726061302130321021b5b26561b460b4b063653264b1b6a163b061b0b63061b460b4b654653264b19781637061b460b4b67190417031612071baa1b460b4918454b140b184b0
private theorem box19941_30_gram349_checked : box19941_30_gram349.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram348_left = true :=
  Tree.checkToFrom_close_eq box19941_30_gram349_run (by decide +kernel)

private def box19941_30_gram350_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram348_right.bind (run row19941Orientation.signs 32 0x605265a1a671613061b460b4b654b063653264b1b6a163b0b6306130321061b460b4b6542153653264b1637061b460b4b67153417031612043ba71baa5b4a1b460b454b140b1))).map Grid.toRows)
private def box19941_30_gram350_run0 : Option (Grid 12) := box19941_30_gram350_run0Rows.map Grid.ofRows
private theorem box19941_30_gram350_run0_eq : (box19941_30_gram348_right.bind (run row19941Orientation.signs 32 0x605265a1a671613061b460b4b654b063653264b1b6a163b0b6306130321061b460b4b6542153653264b1637061b460b4b67153417031612043ba71baa5b4a1b460b454b140b1)) = box19941_30_gram350_run0 := by decide +kernel

private def box19941_30_gram350_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram350_run0.bind (run row19941Orientation.signs 3 0x605265a1a671))).map Grid.toRows)
private def box19941_30_gram350_run32 : Option (Grid 12) := box19941_30_gram350_run32Rows.map Grid.ofRows
private theorem box19941_30_gram350_run32_eq : (box19941_30_gram350_run0.bind (run row19941Orientation.signs 3 0x605265a1a671)) = box19941_30_gram350_run32 := by decide +kernel

private theorem box19941_30_gram350_run : box19941_30_gram348_right.bind (run row19941Orientation.signs 35 0x605265a1a671613061b460b4b654b063653264b1b6a163b0b6306130321061b460b4b6542153653264b1637061b460b4b67153417031612043ba71baa5b4a1b460b454b140b1) = box19941_30_gram350_run32 :=
  run_from_eq row19941Orientation.signs 32 3 0x605265a1a671613061b460b4b654b063653264b1b6a163b0b6306130321061b460b4b6542153653264b1637061b460b4b67153417031612043ba71baa5b4a1b460b454b140b1 box19941_30_gram350_run0_eq (box19941_30_gram350_run32_eq)

def box19941_30_gram350 : Tree 12 := .close 35 0x605265a1a671613061b460b4b654b063653264b1b6a163b0b6306130321061b460b4b6542153653264b1637061b460b4b67153417031612043ba71baa5b4a1b460b454b140b1
private theorem box19941_30_gram350_checked : box19941_30_gram350.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram348_right = true :=
  Tree.checkToFrom_close_eq box19941_30_gram350_run (by decide +kernel)

def box19941_30_gram348 : Tree 12 := .split 20 0xb6a7a63060b464b1b671a0516370612060b48073605250b140b1b671612060b487b381b3b073a3b1 4 11 (69172133647245) box19941_30_gram349 box19941_30_gram350
private theorem box19941_30_gram348_checked : box19941_30_gram348.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram346_right = true :=
  Tree.checkToFrom_split_eq box19941_30_gram348_run box19941_30_gram348_left_eq box19941_30_gram348_right_eq box19941_30_gram349_checked box19941_30_gram350_checked

def box19941_30_gram346 : Tree 12 := .split 21 0xb6a7b67184b081738073a653653270316320612071baa1b487b36052a5b1a3b150b140b1b251b051b731 3 11 (-114081575582838) box19941_30_gram347 box19941_30_gram348
private theorem box19941_30_gram346_checked : box19941_30_gram346.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram340_right = true :=
  Tree.checkToFrom_split_eq box19941_30_gram346_run box19941_30_gram346_left_eq box19941_30_gram346_right_eq box19941_30_gram347_checked box19941_30_gram348_checked

def box19941_30_gram340 : Tree 12 := .split 7 0x653263206052b073703171baa1b4 1 11 (80399494131143) box19941_30_gram341 box19941_30_gram346
theorem box19941_30_gram340_checked : box19941_30_gram340.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram322_right = true :=
  Tree.checkToFrom_split_eq box19941_30_gram340_run box19941_30_gram340_left_eq box19941_30_gram340_right_eq box19941_30_gram341_checked box19941_30_gram346_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
