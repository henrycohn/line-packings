module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box20.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box20.Bounds

/-! # Gram checks for row 19941 on coherence interval 20

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box19941_20_gram334_run : box19941_20_gram300_right.bind (run row19941Orientation.signs 0 0x0) = box19941_20_gram300_right :=
  run_from_zero row19941Orientation.signs 0 box19941_20_gram300_right

private def box19941_20_gram334_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram300_right 0 0 3 11 (-80460429607417) false).map Grid.toRows)
private def box19941_20_gram334_left : Option (Grid 12) := box19941_20_gram334_leftRows.map Grid.ofRows
private theorem box19941_20_gram334_left_eq : splitChild? row19941Orientation.signs box19941_20_gram300_right 0 0 3 11 (-80460429607417) false = box19941_20_gram334_left := by decide +kernel

private def box19941_20_gram334_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram300_right 0 0 3 11 (-80460429607417) true).map Grid.toRows)
private def box19941_20_gram334_right : Option (Grid 12) := box19941_20_gram334_rightRows.map Grid.ofRows
private theorem box19941_20_gram334_right_eq : splitChild? row19941Orientation.signs box19941_20_gram300_right 0 0 3 11 (-80460429607417) true = box19941_20_gram334_right := by decide +kernel

private def box19941_20_gram335_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram334_left.bind (run row19941Orientation.signs 5 0xb05174ba81b3b153b731))).map Grid.toRows)
private def box19941_20_gram335_run0 : Option (Grid 12) := box19941_20_gram335_run0Rows.map Grid.ofRows
private theorem box19941_20_gram335_run0_eq : (box19941_20_gram334_left.bind (run row19941Orientation.signs 5 0xb05174ba81b3b153b731)) = box19941_20_gram335_run0 := by decide +kernel

private theorem box19941_20_gram335_run : box19941_20_gram334_left.bind (run row19941Orientation.signs 5 0xb05174ba81b3b153b731) = box19941_20_gram335_run0 :=
  box19941_20_gram335_run0_eq

private def box19941_20_gram335_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram335_run0 0 0 4 11 (161851649837042) false).map Grid.toRows)
private def box19941_20_gram335_left : Option (Grid 12) := box19941_20_gram335_leftRows.map Grid.ofRows
private theorem box19941_20_gram335_left_eq : splitChild? row19941Orientation.signs box19941_20_gram335_run0 0 0 4 11 (161851649837042) false = box19941_20_gram335_left := by decide +kernel

private def box19941_20_gram335_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram335_run0 0 0 4 11 (161851649837042) true).map Grid.toRows)
private def box19941_20_gram335_right : Option (Grid 12) := box19941_20_gram335_rightRows.map Grid.ofRows
private theorem box19941_20_gram335_right_eq : splitChild? row19941Orientation.signs box19941_20_gram335_run0 0 0 4 11 (161851649837042) true = box19941_20_gram335_right := by decide +kernel

private theorem box19941_20_gram336_run : box19941_20_gram335_left.bind (run row19941Orientation.signs 0 0x0) = box19941_20_gram335_left :=
  run_from_zero row19941Orientation.signs 0 box19941_20_gram335_left

private def box19941_20_gram336_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram335_left 0 0 1 11 (149053375449689) false).map Grid.toRows)
private def box19941_20_gram336_left : Option (Grid 12) := box19941_20_gram336_leftRows.map Grid.ofRows
private theorem box19941_20_gram336_left_eq : splitChild? row19941Orientation.signs box19941_20_gram335_left 0 0 1 11 (149053375449689) false = box19941_20_gram336_left := by decide +kernel

private def box19941_20_gram336_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram335_left 0 0 1 11 (149053375449689) true).map Grid.toRows)
private def box19941_20_gram336_right : Option (Grid 12) := box19941_20_gram336_rightRows.map Grid.ofRows
private theorem box19941_20_gram336_right_eq : splitChild? row19941Orientation.signs box19941_20_gram335_left 0 0 1 11 (149053375449689) true = box19941_20_gram336_right := by decide +kernel

private def box19941_20_gram337_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram336_left.bind (run row19941Orientation.signs 27 0xb974a974b74164a7879474ba8471b741874174ba8794b74184b074ba8471b7418741b03184b074baa1b443b1b351b251b051b731b031))).map Grid.toRows)
private def box19941_20_gram337_run0 : Option (Grid 12) := box19941_20_gram337_run0Rows.map Grid.ofRows
private theorem box19941_20_gram337_run0_eq : (box19941_20_gram336_left.bind (run row19941Orientation.signs 27 0xb974a974b74164a7879474ba8471b741874174ba8794b74184b074ba8471b7418741b03184b074baa1b443b1b351b251b051b731b031)) = box19941_20_gram337_run0 := by decide +kernel

private theorem box19941_20_gram337_run : box19941_20_gram336_left.bind (run row19941Orientation.signs 27 0xb974a974b74164a7879474ba8471b741874174ba8794b74184b074ba8471b7418741b03184b074baa1b443b1b351b251b051b731b031) = box19941_20_gram337_run0 :=
  box19941_20_gram337_run0_eq

private def box19941_20_gram337_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram337_run0 0 0 3 11 (-108465055450263) false).map Grid.toRows)
private def box19941_20_gram337_left : Option (Grid 12) := box19941_20_gram337_leftRows.map Grid.ofRows
private theorem box19941_20_gram337_left_eq : splitChild? row19941Orientation.signs box19941_20_gram337_run0 0 0 3 11 (-108465055450263) false = box19941_20_gram337_left := by decide +kernel

private def box19941_20_gram337_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram337_run0 0 0 3 11 (-108465055450263) true).map Grid.toRows)
private def box19941_20_gram337_right : Option (Grid 12) := box19941_20_gram337_rightRows.map Grid.ofRows
private theorem box19941_20_gram337_right_eq : splitChild? row19941Orientation.signs box19941_20_gram337_run0 0 0 3 11 (-108465055450263) true = box19941_20_gram337_right := by decide +kernel

private def box19941_20_gram338_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram337_left.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_20_gram338_run0 : Option (Grid 12) := box19941_20_gram338_run0Rows.map Grid.ofRows
private theorem box19941_20_gram338_run0_eq : (box19941_20_gram337_left.bind (run row19941Orientation.signs 1 0xb031)) = box19941_20_gram338_run0 := by decide +kernel

private theorem box19941_20_gram338_run : box19941_20_gram337_left.bind (run row19941Orientation.signs 1 0xb031) = box19941_20_gram338_run0 :=
  box19941_20_gram338_run0_eq

def box19941_20_gram338 : Tree 12 := .close 1 0xb031
private theorem box19941_20_gram338_checked : box19941_20_gram338.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram337_left = true :=
  Tree.checkToFrom_close_eq box19941_20_gram338_run (by decide +kernel)

private def box19941_20_gram339_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram337_right.bind (run row19941Orientation.signs 32 0x21baa196a2767294a974a6749174a2b372b3b25361925362615265326391648192617261423184b09740213061203210a29642962196709461846084a67491749074807390626152653292b1869184916391439160819761403184b0648060b9b6a787946184a67491749074807390626152653292b186918491639143919041973184b0648086a787946194a6749174978380738471874184b087949184a8b3b073807370818471874184b093b8a3b781b3b253b031))).map Grid.toRows)
private def box19941_20_gram339_run0 : Option (Grid 12) := box19941_20_gram339_run0Rows.map Grid.ofRows
private theorem box19941_20_gram339_run0_eq : (box19941_20_gram337_right.bind (run row19941Orientation.signs 32 0x21baa196a2767294a974a6749174a2b372b3b25361925362615265326391648192617261423184b09740213061203210a29642962196709461846084a67491749074807390626152653292b1869184916391439160819761403184b0648060b9b6a787946184a67491749074807390626152653292b186918491639143919041973184b0648086a787946194a6749174978380738471874184b087949184a8b3b073807370818471874184b093b8a3b781b3b253b031)) = box19941_20_gram339_run0 := by decide +kernel

private def box19941_20_gram339_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram339_run0.bind (run row19941Orientation.signs 32 0x21baa196a2767294a974a6749174a2b372b3b25361925362615265326391648192617261423184b09740213061203210a29642962196709461846084a67491749074807390626152653292b1869184916391439160819761403184b0648060b9b6a787946184a67491749074807390626152653292b1))).map Grid.toRows)
private def box19941_20_gram339_run32 : Option (Grid 12) := box19941_20_gram339_run32Rows.map Grid.ofRows
private theorem box19941_20_gram339_run32_eq : (box19941_20_gram339_run0.bind (run row19941Orientation.signs 32 0x21baa196a2767294a974a6749174a2b372b3b25361925362615265326391648192617261423184b09740213061203210a29642962196709461846084a67491749074807390626152653292b1869184916391439160819761403184b0648060b9b6a787946184a67491749074807390626152653292b1)) = box19941_20_gram339_run32 := by decide +kernel

private def box19941_20_gram339_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram339_run32.bind (run row19941Orientation.signs 27 0x21baa196a2767294a974a6749174a2b372b3b25361925362615265326391648192617261423184b09740213061203210a29642962196))).map Grid.toRows)
private def box19941_20_gram339_run64 : Option (Grid 12) := box19941_20_gram339_run64Rows.map Grid.ofRows
private theorem box19941_20_gram339_run64_eq : (box19941_20_gram339_run32.bind (run row19941Orientation.signs 27 0x21baa196a2767294a974a6749174a2b372b3b25361925362615265326391648192617261423184b09740213061203210a29642962196)) = box19941_20_gram339_run64 := by decide +kernel

private theorem box19941_20_gram339_run : box19941_20_gram337_right.bind (run row19941Orientation.signs 91 0x21baa196a2767294a974a6749174a2b372b3b25361925362615265326391648192617261423184b09740213061203210a29642962196709461846084a67491749074807390626152653292b1869184916391439160819761403184b0648060b9b6a787946184a67491749074807390626152653292b186918491639143919041973184b0648086a787946194a6749174978380738471874184b087949184a8b3b073807370818471874184b093b8a3b781b3b253b031) = box19941_20_gram339_run64 :=
  run_from_eq row19941Orientation.signs 32 59 0x21baa196a2767294a974a6749174a2b372b3b25361925362615265326391648192617261423184b09740213061203210a29642962196709461846084a67491749074807390626152653292b1869184916391439160819761403184b0648060b9b6a787946184a67491749074807390626152653292b186918491639143919041973184b0648086a787946194a6749174978380738471874184b087949184a8b3b073807370818471874184b093b8a3b781b3b253b031 box19941_20_gram339_run0_eq (run_from_eq row19941Orientation.signs 32 27 0x21baa196a2767294a974a6749174a2b372b3b25361925362615265326391648192617261423184b09740213061203210a29642962196709461846084a67491749074807390626152653292b1869184916391439160819761403184b0648060b9b6a787946184a67491749074807390626152653292b1 box19941_20_gram339_run32_eq (box19941_20_gram339_run64_eq))

def box19941_20_gram339 : Tree 12 := .close 91 0x21baa196a2767294a974a6749174a2b372b3b25361925362615265326391648192617261423184b09740213061203210a29642962196709461846084a67491749074807390626152653292b1869184916391439160819761403184b0648060b9b6a787946184a67491749074807390626152653292b186918491639143919041973184b0648086a787946194a6749174978380738471874184b087949184a8b3b073807370818471874184b093b8a3b781b3b253b031
private theorem box19941_20_gram339_checked : box19941_20_gram339.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram337_right = true :=
  Tree.checkToFrom_close_eq box19941_20_gram339_run (by decide +kernel)

def box19941_20_gram337 : Tree 12 := .split 27 0xb974a974b74164a7879474ba8471b741874174ba8794b74184b074ba8471b7418741b03184b074baa1b443b1b351b251b051b731b031 3 11 (-108465055450263) box19941_20_gram338 box19941_20_gram339
private theorem box19941_20_gram337_checked : box19941_20_gram337.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram336_left = true :=
  Tree.checkToFrom_split_eq box19941_20_gram337_run box19941_20_gram337_left_eq box19941_20_gram337_right_eq box19941_20_gram338_checked box19941_20_gram339_checked

private def box19941_20_gram340_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram336_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_20_gram340_run0 : Option (Grid 12) := box19941_20_gram340_run0Rows.map Grid.ofRows
private theorem box19941_20_gram340_run0_eq : (box19941_20_gram336_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_20_gram340_run0 := by decide +kernel

private theorem box19941_20_gram340_run : box19941_20_gram336_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_20_gram340_run0 :=
  box19941_20_gram340_run0_eq

def box19941_20_gram340 : Tree 12 := .close 1 0xb031
private theorem box19941_20_gram340_checked : box19941_20_gram340.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram336_right = true :=
  Tree.checkToFrom_close_eq box19941_20_gram340_run (by decide +kernel)

def box19941_20_gram336 : Tree 12 := .split 0 0x0 1 11 (149053375449689) box19941_20_gram337 box19941_20_gram340
private theorem box19941_20_gram336_checked : box19941_20_gram336.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram335_left = true :=
  Tree.checkToFrom_split_eq box19941_20_gram336_run box19941_20_gram336_left_eq box19941_20_gram336_right_eq box19941_20_gram337_checked box19941_20_gram340_checked

private def box19941_20_gram341_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram335_right.bind (run row19941Orientation.signs 12 0x7194978491848471874174ba84b974b9b7a48794b97484b0))).map Grid.toRows)
private def box19941_20_gram341_run0 : Option (Grid 12) := box19941_20_gram341_run0Rows.map Grid.ofRows
private theorem box19941_20_gram341_run0_eq : (box19941_20_gram335_right.bind (run row19941Orientation.signs 12 0x7194978491848471874174ba84b974b9b7a48794b97484b0)) = box19941_20_gram341_run0 := by decide +kernel

private theorem box19941_20_gram341_run : box19941_20_gram335_right.bind (run row19941Orientation.signs 12 0x7194978491848471874174ba84b974b9b7a48794b97484b0) = box19941_20_gram341_run0 :=
  box19941_20_gram341_run0_eq

def box19941_20_gram341 : Tree 12 := .close 12 0x7194978491848471874174ba84b974b9b7a48794b97484b0
private theorem box19941_20_gram341_checked : box19941_20_gram341.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram335_right = true :=
  Tree.checkToFrom_close_eq box19941_20_gram341_run (by decide +kernel)

def box19941_20_gram335 : Tree 12 := .split 5 0xb05174ba81b3b153b731 4 11 (161851649837042) box19941_20_gram336 box19941_20_gram341
private theorem box19941_20_gram335_checked : box19941_20_gram335.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram334_left = true :=
  Tree.checkToFrom_split_eq box19941_20_gram335_run box19941_20_gram335_left_eq box19941_20_gram335_right_eq box19941_20_gram336_checked box19941_20_gram341_checked

private def box19941_20_gram342_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram334_right.bind (run row19941Orientation.signs 1 0xb083))).map Grid.toRows)
private def box19941_20_gram342_run0 : Option (Grid 12) := box19941_20_gram342_run0Rows.map Grid.ofRows
private theorem box19941_20_gram342_run0_eq : (box19941_20_gram334_right.bind (run row19941Orientation.signs 1 0xb083)) = box19941_20_gram342_run0 := by decide +kernel

private theorem box19941_20_gram342_run : box19941_20_gram334_right.bind (run row19941Orientation.signs 1 0xb083) = box19941_20_gram342_run0 :=
  box19941_20_gram342_run0_eq

private def box19941_20_gram342_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram342_run0 0 0 1 11 (161851649837042) false).map Grid.toRows)
private def box19941_20_gram342_left : Option (Grid 12) := box19941_20_gram342_leftRows.map Grid.ofRows
private theorem box19941_20_gram342_left_eq : splitChild? row19941Orientation.signs box19941_20_gram342_run0 0 0 1 11 (161851649837042) false = box19941_20_gram342_left := by decide +kernel

private def box19941_20_gram342_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram342_run0 0 0 1 11 (161851649837042) true).map Grid.toRows)
private def box19941_20_gram342_right : Option (Grid 12) := box19941_20_gram342_rightRows.map Grid.ofRows
private theorem box19941_20_gram342_right_eq : splitChild? row19941Orientation.signs box19941_20_gram342_run0 0 0 1 11 (161851649837042) true = box19941_20_gram342_right := by decide +kernel

private def box19941_20_gram343_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram342_left.bind (run row19941Orientation.signs 3 0x708181b0b051))).map Grid.toRows)
private def box19941_20_gram343_run0 : Option (Grid 12) := box19941_20_gram343_run0Rows.map Grid.ofRows
private theorem box19941_20_gram343_run0_eq : (box19941_20_gram342_left.bind (run row19941Orientation.signs 3 0x708181b0b051)) = box19941_20_gram343_run0 := by decide +kernel

private theorem box19941_20_gram343_run : box19941_20_gram342_left.bind (run row19941Orientation.signs 3 0x708181b0b051) = box19941_20_gram343_run0 :=
  box19941_20_gram343_run0_eq

private def box19941_20_gram343_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram343_run0 0 0 4 11 (161851649837042) false).map Grid.toRows)
private def box19941_20_gram343_left : Option (Grid 12) := box19941_20_gram343_leftRows.map Grid.ofRows
private theorem box19941_20_gram343_left_eq : splitChild? row19941Orientation.signs box19941_20_gram343_run0 0 0 4 11 (161851649837042) false = box19941_20_gram343_left := by decide +kernel

private def box19941_20_gram343_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram343_run0 0 0 4 11 (161851649837042) true).map Grid.toRows)
private def box19941_20_gram343_right : Option (Grid 12) := box19941_20_gram343_rightRows.map Grid.ofRows
private theorem box19941_20_gram343_right_eq : splitChild? row19941Orientation.signs box19941_20_gram343_run0 0 0 4 11 (161851649837042) true = box19941_20_gram343_right := by decide +kernel

private theorem box19941_20_gram344_run : box19941_20_gram343_left.bind (run row19941Orientation.signs 0 0x0) = box19941_20_gram343_left :=
  run_from_zero row19941Orientation.signs 0 box19941_20_gram343_left

private def box19941_20_gram344_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram343_left 0 0 3 11 (-52433074235834) false).map Grid.toRows)
private def box19941_20_gram344_left : Option (Grid 12) := box19941_20_gram344_leftRows.map Grid.ofRows
private theorem box19941_20_gram344_left_eq : splitChild? row19941Orientation.signs box19941_20_gram343_left 0 0 3 11 (-52433074235834) false = box19941_20_gram344_left := by decide +kernel

private def box19941_20_gram344_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram343_left 0 0 3 11 (-52433074235834) true).map Grid.toRows)
private def box19941_20_gram344_right : Option (Grid 12) := box19941_20_gram344_rightRows.map Grid.ofRows
private theorem box19941_20_gram344_right_eq : splitChild? row19941Orientation.signs box19941_20_gram343_left 0 0 3 11 (-52433074235834) true = box19941_20_gram344_right := by decide +kernel

private def box19941_20_gram345_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram344_left.bind (run row19941Orientation.signs 2 0x43bab253))).map Grid.toRows)
private def box19941_20_gram345_run0 : Option (Grid 12) := box19941_20_gram345_run0Rows.map Grid.ofRows
private theorem box19941_20_gram345_run0_eq : (box19941_20_gram344_left.bind (run row19941Orientation.signs 2 0x43bab253)) = box19941_20_gram345_run0 := by decide +kernel

private theorem box19941_20_gram345_run : box19941_20_gram344_left.bind (run row19941Orientation.signs 2 0x43bab253) = box19941_20_gram345_run0 :=
  box19941_20_gram345_run0_eq

private def box19941_20_gram345_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram345_run0 0 0 1 11 (138943994674910) false).map Grid.toRows)
private def box19941_20_gram345_left : Option (Grid 12) := box19941_20_gram345_leftRows.map Grid.ofRows
private theorem box19941_20_gram345_left_eq : splitChild? row19941Orientation.signs box19941_20_gram345_run0 0 0 1 11 (138943994674910) false = box19941_20_gram345_left := by decide +kernel

private def box19941_20_gram345_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram345_run0 0 0 1 11 (138943994674910) true).map Grid.toRows)
private def box19941_20_gram345_right : Option (Grid 12) := box19941_20_gram345_rightRows.map Grid.ofRows
private theorem box19941_20_gram345_right_eq : splitChild? row19941Orientation.signs box19941_20_gram345_run0 0 0 1 11 (138943994674910) true = box19941_20_gram345_right := by decide +kernel

private def box19941_20_gram346_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram345_left.bind (run row19941Orientation.signs 29 0x63b2b362b6326391b29121306120321021b993b8b6a7a697b974a974917492b39783b74174ba93b8b97487b3b74174bab74174bab74174bab731))).map Grid.toRows)
private def box19941_20_gram346_run0 : Option (Grid 12) := box19941_20_gram346_run0Rows.map Grid.ofRows
private theorem box19941_20_gram346_run0_eq : (box19941_20_gram345_left.bind (run row19941Orientation.signs 29 0x63b2b362b6326391b29121306120321021b993b8b6a7a697b974a974917492b39783b74174ba93b8b97487b3b74174bab74174bab74174bab731)) = box19941_20_gram346_run0 := by decide +kernel

private theorem box19941_20_gram346_run : box19941_20_gram345_left.bind (run row19941Orientation.signs 29 0x63b2b362b6326391b29121306120321021b993b8b6a7a697b974a974917492b39783b74174ba93b8b97487b3b74174bab74174bab74174bab731) = box19941_20_gram346_run0 :=
  box19941_20_gram346_run0_eq

def box19941_20_gram346 : Tree 12 := .close 29 0x63b2b362b6326391b29121306120321021b993b8b6a7a697b974a974917492b39783b74174ba93b8b97487b3b74174bab74174bab74174bab731
private theorem box19941_20_gram346_checked : box19941_20_gram346.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram345_left = true :=
  Tree.checkToFrom_close_eq box19941_20_gram346_run (by decide +kernel)

private def box19941_20_gram347_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram345_right.bind (run row19941Orientation.signs 32 0x90767094907490b260b2605250b1b081403192b081909740431074bab6a740977094917490748073a65390b2653292b163914391b981b7419041973174ba93b88794b9749174a5b397837081b741874184b074ba93b8a3b79184b974a5b1b08190818471b74184b074baa1b481b3b051b731))).map Grid.toRows)
private def box19941_20_gram347_run0 : Option (Grid 12) := box19941_20_gram347_run0Rows.map Grid.ofRows
private theorem box19941_20_gram347_run0_eq : (box19941_20_gram345_right.bind (run row19941Orientation.signs 32 0x90767094907490b260b2605250b1b081403192b081909740431074bab6a740977094917490748073a65390b2653292b163914391b981b7419041973174ba93b88794b9749174a5b397837081b741874184b074ba93b8a3b79184b974a5b1b08190818471b74184b074baa1b481b3b051b731)) = box19941_20_gram347_run0 := by decide +kernel

private def box19941_20_gram347_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram347_run0.bind (run row19941Orientation.signs 25 0x90767094907490b260b2605250b1b081403192b081909740431074bab6a740977094917490748073a65390b2653292b16391))).map Grid.toRows)
private def box19941_20_gram347_run32 : Option (Grid 12) := box19941_20_gram347_run32Rows.map Grid.ofRows
private theorem box19941_20_gram347_run32_eq : (box19941_20_gram347_run0.bind (run row19941Orientation.signs 25 0x90767094907490b260b2605250b1b081403192b081909740431074bab6a740977094917490748073a65390b2653292b16391)) = box19941_20_gram347_run32 := by decide +kernel

private theorem box19941_20_gram347_run : box19941_20_gram345_right.bind (run row19941Orientation.signs 57 0x90767094907490b260b2605250b1b081403192b081909740431074bab6a740977094917490748073a65390b2653292b163914391b981b7419041973174ba93b88794b9749174a5b397837081b741874184b074ba93b8a3b79184b974a5b1b08190818471b74184b074baa1b481b3b051b731) = box19941_20_gram347_run32 :=
  run_from_eq row19941Orientation.signs 32 25 0x90767094907490b260b2605250b1b081403192b081909740431074bab6a740977094917490748073a65390b2653292b163914391b981b7419041973174ba93b88794b9749174a5b397837081b741874184b074ba93b8a3b79184b974a5b1b08190818471b74184b074baa1b481b3b051b731 box19941_20_gram347_run0_eq (box19941_20_gram347_run32_eq)

def box19941_20_gram347 : Tree 12 := .close 57 0x90767094907490b260b2605250b1b081403192b081909740431074bab6a740977094917490748073a65390b2653292b163914391b981b7419041973174ba93b88794b9749174a5b397837081b741874184b074ba93b8a3b79184b974a5b1b08190818471b74184b074baa1b481b3b051b731
private theorem box19941_20_gram347_checked : box19941_20_gram347.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram345_right = true :=
  Tree.checkToFrom_close_eq box19941_20_gram347_run (by decide +kernel)

def box19941_20_gram345 : Tree 12 := .split 2 0x43bab253 1 11 (138943994674910) box19941_20_gram346 box19941_20_gram347
private theorem box19941_20_gram345_checked : box19941_20_gram345.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram344_left = true :=
  Tree.checkToFrom_split_eq box19941_20_gram345_run box19941_20_gram345_left_eq box19941_20_gram345_right_eq box19941_20_gram346_checked box19941_20_gram347_checked

private def box19941_20_gram348_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram344_right.bind (run row19941Orientation.signs 8 0x632063b260b2b671b730b683b083b253))).map Grid.toRows)
private def box19941_20_gram348_run0 : Option (Grid 12) := box19941_20_gram348_run0Rows.map Grid.ofRows
private theorem box19941_20_gram348_run0_eq : (box19941_20_gram344_right.bind (run row19941Orientation.signs 8 0x632063b260b2b671b730b683b083b253)) = box19941_20_gram348_run0 := by decide +kernel

private theorem box19941_20_gram348_run : box19941_20_gram344_right.bind (run row19941Orientation.signs 8 0x632063b260b2b671b730b683b083b253) = box19941_20_gram348_run0 :=
  box19941_20_gram348_run0_eq

def box19941_20_gram348 : Tree 12 := .close 8 0x632063b260b2b671b730b683b083b253
private theorem box19941_20_gram348_checked : box19941_20_gram348.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram344_right = true :=
  Tree.checkToFrom_close_eq box19941_20_gram348_run (by decide +kernel)

def box19941_20_gram344 : Tree 12 := .split 0 0x0 3 11 (-52433074235834) box19941_20_gram345 box19941_20_gram348
private theorem box19941_20_gram344_checked : box19941_20_gram344.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram343_left = true :=
  Tree.checkToFrom_split_eq box19941_20_gram344_run box19941_20_gram344_left_eq box19941_20_gram344_right_eq box19941_20_gram345_checked box19941_20_gram348_checked

private def box19941_20_gram349_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram343_right.bind (run row19941Orientation.signs 2 0xb98484b0))).map Grid.toRows)
private def box19941_20_gram349_run0 : Option (Grid 12) := box19941_20_gram349_run0Rows.map Grid.ofRows
private theorem box19941_20_gram349_run0_eq : (box19941_20_gram343_right.bind (run row19941Orientation.signs 2 0xb98484b0)) = box19941_20_gram349_run0 := by decide +kernel

private theorem box19941_20_gram349_run : box19941_20_gram343_right.bind (run row19941Orientation.signs 2 0xb98484b0) = box19941_20_gram349_run0 :=
  box19941_20_gram349_run0_eq

private def box19941_20_gram349_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram349_run0 0 0 3 11 (-52433074235834) false).map Grid.toRows)
private def box19941_20_gram349_left : Option (Grid 12) := box19941_20_gram349_leftRows.map Grid.ofRows
private theorem box19941_20_gram349_left_eq : splitChild? row19941Orientation.signs box19941_20_gram349_run0 0 0 3 11 (-52433074235834) false = box19941_20_gram349_left := by decide +kernel

private def box19941_20_gram349_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram349_run0 0 0 3 11 (-52433074235834) true).map Grid.toRows)
private def box19941_20_gram349_right : Option (Grid 12) := box19941_20_gram349_rightRows.map Grid.ofRows
private theorem box19941_20_gram349_right_eq : splitChild? row19941Orientation.signs box19941_20_gram349_run0 0 0 3 11 (-52433074235834) true = box19941_20_gram349_right := by decide +kernel

private def box19941_20_gram350_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram349_left.bind (run row19941Orientation.signs 5 0x84b0408174ba81b3b731))).map Grid.toRows)
private def box19941_20_gram350_run0 : Option (Grid 12) := box19941_20_gram350_run0Rows.map Grid.ofRows
private theorem box19941_20_gram350_run0_eq : (box19941_20_gram349_left.bind (run row19941Orientation.signs 5 0x84b0408174ba81b3b731)) = box19941_20_gram350_run0 := by decide +kernel

private theorem box19941_20_gram350_run : box19941_20_gram349_left.bind (run row19941Orientation.signs 5 0x84b0408174ba81b3b731) = box19941_20_gram350_run0 :=
  box19941_20_gram350_run0_eq

private def box19941_20_gram350_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram350_run0 0 0 4 11 (184759304999174) false).map Grid.toRows)
private def box19941_20_gram350_left : Option (Grid 12) := box19941_20_gram350_leftRows.map Grid.ofRows
private theorem box19941_20_gram350_left_eq : splitChild? row19941Orientation.signs box19941_20_gram350_run0 0 0 4 11 (184759304999174) false = box19941_20_gram350_left := by decide +kernel

private def box19941_20_gram350_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram350_run0 0 0 4 11 (184759304999174) true).map Grid.toRows)
private def box19941_20_gram350_right : Option (Grid 12) := box19941_20_gram350_rightRows.map Grid.ofRows
private theorem box19941_20_gram350_right_eq : splitChild? row19941Orientation.signs box19941_20_gram350_run0 0 0 4 11 (184759304999174) true = box19941_20_gram350_right := by decide +kernel

private def box19941_20_gram351_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram350_left.bind (run row19941Orientation.signs 11 0x71949784918481748471874174bab7a4b74174bab741))).map Grid.toRows)
private def box19941_20_gram351_run0 : Option (Grid 12) := box19941_20_gram351_run0Rows.map Grid.ofRows
private theorem box19941_20_gram351_run0_eq : (box19941_20_gram350_left.bind (run row19941Orientation.signs 11 0x71949784918481748471874174bab7a4b74174bab741)) = box19941_20_gram351_run0 := by decide +kernel

private theorem box19941_20_gram351_run : box19941_20_gram350_left.bind (run row19941Orientation.signs 11 0x71949784918481748471874174bab7a4b74174bab741) = box19941_20_gram351_run0 :=
  box19941_20_gram351_run0_eq

def box19941_20_gram351 : Tree 12 := .close 11 0x71949784918481748471874174bab7a4b74174bab741
private theorem box19941_20_gram351_checked : box19941_20_gram351.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram350_left = true :=
  Tree.checkToFrom_close_eq box19941_20_gram351_run (by decide +kernel)

private def box19941_20_gram352_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram350_right.bind (run row19941Orientation.signs 1 0xb084))).map Grid.toRows)
private def box19941_20_gram352_run0 : Option (Grid 12) := box19941_20_gram352_run0Rows.map Grid.ofRows
private theorem box19941_20_gram352_run0_eq : (box19941_20_gram350_right.bind (run row19941Orientation.signs 1 0xb084)) = box19941_20_gram352_run0 := by decide +kernel

private theorem box19941_20_gram352_run : box19941_20_gram350_right.bind (run row19941Orientation.signs 1 0xb084) = box19941_20_gram352_run0 :=
  box19941_20_gram352_run0_eq

def box19941_20_gram352 : Tree 12 := .close 1 0xb084
private theorem box19941_20_gram352_checked : box19941_20_gram352.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram350_right = true :=
  Tree.checkToFrom_close_eq box19941_20_gram352_run (by decide +kernel)

def box19941_20_gram350 : Tree 12 := .split 5 0x84b0408174ba81b3b731 4 11 (184759304999174) box19941_20_gram351 box19941_20_gram352
private theorem box19941_20_gram350_checked : box19941_20_gram350.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram349_left = true :=
  Tree.checkToFrom_split_eq box19941_20_gram350_run box19941_20_gram350_left_eq box19941_20_gram350_right_eq box19941_20_gram351_checked box19941_20_gram352_checked

private def box19941_20_gram353_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram349_right.bind (run row19941Orientation.signs 7 0xb362b652653263b993b8b683b253))).map Grid.toRows)
private def box19941_20_gram353_run0 : Option (Grid 12) := box19941_20_gram353_run0Rows.map Grid.ofRows
private theorem box19941_20_gram353_run0_eq : (box19941_20_gram349_right.bind (run row19941Orientation.signs 7 0xb362b652653263b993b8b683b253)) = box19941_20_gram353_run0 := by decide +kernel

private theorem box19941_20_gram353_run : box19941_20_gram349_right.bind (run row19941Orientation.signs 7 0xb362b652653263b993b8b683b253) = box19941_20_gram353_run0 :=
  box19941_20_gram353_run0_eq

def box19941_20_gram353 : Tree 12 := .close 7 0xb362b652653263b993b8b683b253
private theorem box19941_20_gram353_checked : box19941_20_gram353.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram349_right = true :=
  Tree.checkToFrom_close_eq box19941_20_gram353_run (by decide +kernel)

def box19941_20_gram349 : Tree 12 := .split 2 0xb98484b0 3 11 (-52433074235834) box19941_20_gram350 box19941_20_gram353
private theorem box19941_20_gram349_checked : box19941_20_gram349.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram343_right = true :=
  Tree.checkToFrom_split_eq box19941_20_gram349_run box19941_20_gram349_left_eq box19941_20_gram349_right_eq box19941_20_gram350_checked box19941_20_gram353_checked

def box19941_20_gram343 : Tree 12 := .split 3 0x708181b0b051 4 11 (161851649837042) box19941_20_gram344 box19941_20_gram349
private theorem box19941_20_gram343_checked : box19941_20_gram343.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram342_left = true :=
  Tree.checkToFrom_split_eq box19941_20_gram343_run box19941_20_gram343_left_eq box19941_20_gram343_right_eq box19941_20_gram344_checked box19941_20_gram349_checked

private def box19941_20_gram354_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram342_right.bind (run row19941Orientation.signs 30 0xb031b386b6326381b652615265326381615265326381615265326381615265326381615265326381615265326381618361526532638181b3b253b351))).map Grid.toRows)
private def box19941_20_gram354_run0 : Option (Grid 12) := box19941_20_gram354_run0Rows.map Grid.ofRows
private theorem box19941_20_gram354_run0_eq : (box19941_20_gram342_right.bind (run row19941Orientation.signs 30 0xb031b386b6326381b652615265326381615265326381615265326381615265326381615265326381615265326381618361526532638181b3b253b351)) = box19941_20_gram354_run0 := by decide +kernel

private theorem box19941_20_gram354_run : box19941_20_gram342_right.bind (run row19941Orientation.signs 30 0xb031b386b6326381b652615265326381615265326381615265326381615265326381615265326381615265326381618361526532638181b3b253b351) = box19941_20_gram354_run0 :=
  box19941_20_gram354_run0_eq

def box19941_20_gram354 : Tree 12 := .close 30 0xb031b386b6326381b652615265326381615265326381615265326381615265326381615265326381615265326381618361526532638181b3b253b351
private theorem box19941_20_gram354_checked : box19941_20_gram354.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram342_right = true :=
  Tree.checkToFrom_close_eq box19941_20_gram354_run (by decide +kernel)

def box19941_20_gram342 : Tree 12 := .split 1 0xb083 1 11 (161851649837042) box19941_20_gram343 box19941_20_gram354
private theorem box19941_20_gram342_checked : box19941_20_gram342.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram334_right = true :=
  Tree.checkToFrom_split_eq box19941_20_gram342_run box19941_20_gram342_left_eq box19941_20_gram342_right_eq box19941_20_gram343_checked box19941_20_gram354_checked

def box19941_20_gram334 : Tree 12 := .split 0 0x0 3 11 (-80460429607417) box19941_20_gram335 box19941_20_gram342
theorem box19941_20_gram334_checked : box19941_20_gram334.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram300_right = true :=
  Tree.checkToFrom_split_eq box19941_20_gram334_run box19941_20_gram334_left_eq box19941_20_gram334_right_eq box19941_20_gram335_checked box19941_20_gram342_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
