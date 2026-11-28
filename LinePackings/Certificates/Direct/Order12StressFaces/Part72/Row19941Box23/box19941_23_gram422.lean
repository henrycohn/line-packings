module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box23.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box23.Bounds

/-! # Gram checks for row 19941 on coherence interval 23

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box19941_23_gram422_run : box19941_23_gram390_right.bind (run row19941Orientation.signs 0 0x0) = box19941_23_gram390_right :=
  run_from_zero row19941Orientation.signs 0 box19941_23_gram390_right

private def box19941_23_gram422_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram390_right 0 0 3 11 (-80263517569960) false).map Grid.toRows)
private def box19941_23_gram422_left : Option (Grid 12) := box19941_23_gram422_leftRows.map Grid.ofRows
private theorem box19941_23_gram422_left_eq : splitChild? row19941Orientation.signs box19941_23_gram390_right 0 0 3 11 (-80263517569960) false = box19941_23_gram422_left := by decide +kernel

private def box19941_23_gram422_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram390_right 0 0 3 11 (-80263517569960) true).map Grid.toRows)
private def box19941_23_gram422_right : Option (Grid 12) := box19941_23_gram422_rightRows.map Grid.ofRows
private theorem box19941_23_gram422_right_eq : splitChild? row19941Orientation.signs box19941_23_gram390_right 0 0 3 11 (-80263517569960) true = box19941_23_gram422_right := by decide +kernel

private def box19941_23_gram423_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram422_left.bind (run row19941Orientation.signs 4 0xb73174bab153b731))).map Grid.toRows)
private def box19941_23_gram423_run0 : Option (Grid 12) := box19941_23_gram423_run0Rows.map Grid.ofRows
private theorem box19941_23_gram423_run0_eq : (box19941_23_gram422_left.bind (run row19941Orientation.signs 4 0xb73174bab153b731)) = box19941_23_gram423_run0 := by decide +kernel

private theorem box19941_23_gram423_run : box19941_23_gram422_left.bind (run row19941Orientation.signs 4 0xb73174bab153b731) = box19941_23_gram423_run0 :=
  box19941_23_gram423_run0_eq

private def box19941_23_gram423_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram423_run0 0 0 4 11 (162676291391895) false).map Grid.toRows)
private def box19941_23_gram423_left : Option (Grid 12) := box19941_23_gram423_leftRows.map Grid.ofRows
private theorem box19941_23_gram423_left_eq : splitChild? row19941Orientation.signs box19941_23_gram423_run0 0 0 4 11 (162676291391895) false = box19941_23_gram423_left := by decide +kernel

private def box19941_23_gram423_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram423_run0 0 0 4 11 (162676291391895) true).map Grid.toRows)
private def box19941_23_gram423_right : Option (Grid 12) := box19941_23_gram423_rightRows.map Grid.ofRows
private theorem box19941_23_gram423_right_eq : splitChild? row19941Orientation.signs box19941_23_gram423_run0 0 0 4 11 (162676291391895) true = box19941_23_gram423_right := by decide +kernel

private theorem box19941_23_gram424_run : box19941_23_gram423_left.bind (run row19941Orientation.signs 0 0x0) = box19941_23_gram423_left :=
  run_from_zero row19941Orientation.signs 0 box19941_23_gram423_left

private def box19941_23_gram424_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram423_left 0 0 1 11 (149505237467768) false).map Grid.toRows)
private def box19941_23_gram424_left : Option (Grid 12) := box19941_23_gram424_leftRows.map Grid.ofRows
private theorem box19941_23_gram424_left_eq : splitChild? row19941Orientation.signs box19941_23_gram423_left 0 0 1 11 (149505237467768) false = box19941_23_gram424_left := by decide +kernel

private def box19941_23_gram424_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram423_left 0 0 1 11 (149505237467768) true).map Grid.toRows)
private def box19941_23_gram424_right : Option (Grid 12) := box19941_23_gram424_rightRows.map Grid.ofRows
private theorem box19941_23_gram424_right_eq : splitChild? row19941Orientation.signs box19941_23_gram423_left 0 0 1 11 (149505237467768) true = box19941_23_gram424_right := by decide +kernel

private def box19941_23_gram425_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram424_left.bind (run row19941Orientation.signs 15 0x8794b974847174ba64a78794b74184b074ba81b343b1b351b251b051b731))).map Grid.toRows)
private def box19941_23_gram425_run0 : Option (Grid 12) := box19941_23_gram425_run0Rows.map Grid.ofRows
private theorem box19941_23_gram425_run0_eq : (box19941_23_gram424_left.bind (run row19941Orientation.signs 15 0x8794b974847174ba64a78794b74184b074ba81b343b1b351b251b051b731)) = box19941_23_gram425_run0 := by decide +kernel

private theorem box19941_23_gram425_run : box19941_23_gram424_left.bind (run row19941Orientation.signs 15 0x8794b974847174ba64a78794b74184b074ba81b343b1b351b251b051b731) = box19941_23_gram425_run0 :=
  box19941_23_gram425_run0_eq

private def box19941_23_gram425_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram425_run0 0 0 3 11 (-107346941301522) false).map Grid.toRows)
private def box19941_23_gram425_left : Option (Grid 12) := box19941_23_gram425_leftRows.map Grid.ofRows
private theorem box19941_23_gram425_left_eq : splitChild? row19941Orientation.signs box19941_23_gram425_run0 0 0 3 11 (-107346941301522) false = box19941_23_gram425_left := by decide +kernel

private def box19941_23_gram425_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram425_run0 0 0 3 11 (-107346941301522) true).map Grid.toRows)
private def box19941_23_gram425_right : Option (Grid 12) := box19941_23_gram425_rightRows.map Grid.ofRows
private theorem box19941_23_gram425_right_eq : splitChild? row19941Orientation.signs box19941_23_gram425_run0 0 0 3 11 (-107346941301522) true = box19941_23_gram425_right := by decide +kernel

private def box19941_23_gram426_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram425_left.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_23_gram426_run0 : Option (Grid 12) := box19941_23_gram426_run0Rows.map Grid.ofRows
private theorem box19941_23_gram426_run0_eq : (box19941_23_gram425_left.bind (run row19941Orientation.signs 1 0xb031)) = box19941_23_gram426_run0 := by decide +kernel

private theorem box19941_23_gram426_run : box19941_23_gram425_left.bind (run row19941Orientation.signs 1 0xb031) = box19941_23_gram426_run0 :=
  box19941_23_gram426_run0_eq

def box19941_23_gram426 : Tree 12 := .close 1 0xb031
private theorem box19941_23_gram426_checked : box19941_23_gram426.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram425_left = true :=
  Tree.checkToFrom_close_eq box19941_23_gram426_run (by decide +kernel)

private def box19941_23_gram427_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram425_right.bind (run row19941Orientation.signs 32 0x4321219021309120431032104097429621967094618491749074906261526052653286916391608192614031502184b0648097402130921032102196618491749074807390626152653292b186918491639143916481608197618741403184b08794618491748073615265328691849163914391648187419731403184b087946194917461526532869184916391439190419731917497838073874184b0879491848073708186718471874184b093b881b3b253b031))).map Grid.toRows)
private def box19941_23_gram427_run0 : Option (Grid 12) := box19941_23_gram427_run0Rows.map Grid.ofRows
private theorem box19941_23_gram427_run0_eq : (box19941_23_gram425_right.bind (run row19941Orientation.signs 32 0x4321219021309120431032104097429621967094618491749074906261526052653286916391608192614031502184b0648097402130921032102196618491749074807390626152653292b186918491639143916481608197618741403184b08794618491748073615265328691849163914391648187419731403184b087946194917461526532869184916391439190419731917497838073874184b0879491848073708186718471874184b093b881b3b253b031)) = box19941_23_gram427_run0 := by decide +kernel

private def box19941_23_gram427_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram427_run0.bind (run row19941Orientation.signs 32 0x4321219021309120431032104097429621967094618491749074906261526052653286916391608192614031502184b0648097402130921032102196618491749074807390626152653292b186918491639143916481608197618741403184b087946184917480736152653286918491639143916481))).map Grid.toRows)
private def box19941_23_gram427_run32 : Option (Grid 12) := box19941_23_gram427_run32Rows.map Grid.ofRows
private theorem box19941_23_gram427_run32_eq : (box19941_23_gram427_run0.bind (run row19941Orientation.signs 32 0x4321219021309120431032104097429621967094618491749074906261526052653286916391608192614031502184b0648097402130921032102196618491749074807390626152653292b186918491639143916481608197618741403184b087946184917480736152653286918491639143916481)) = box19941_23_gram427_run32 := by decide +kernel

private def box19941_23_gram427_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram427_run32.bind (run row19941Orientation.signs 27 0x4321219021309120431032104097429621967094618491749074906261526052653286916391608192614031502184b0648097402130))).map Grid.toRows)
private def box19941_23_gram427_run64 : Option (Grid 12) := box19941_23_gram427_run64Rows.map Grid.ofRows
private theorem box19941_23_gram427_run64_eq : (box19941_23_gram427_run32.bind (run row19941Orientation.signs 27 0x4321219021309120431032104097429621967094618491749074906261526052653286916391608192614031502184b0648097402130)) = box19941_23_gram427_run64 := by decide +kernel

private theorem box19941_23_gram427_run : box19941_23_gram425_right.bind (run row19941Orientation.signs 91 0x4321219021309120431032104097429621967094618491749074906261526052653286916391608192614031502184b0648097402130921032102196618491749074807390626152653292b186918491639143916481608197618741403184b08794618491748073615265328691849163914391648187419731403184b087946194917461526532869184916391439190419731917497838073874184b0879491848073708186718471874184b093b881b3b253b031) = box19941_23_gram427_run64 :=
  run_from_eq row19941Orientation.signs 32 59 0x4321219021309120431032104097429621967094618491749074906261526052653286916391608192614031502184b0648097402130921032102196618491749074807390626152653292b186918491639143916481608197618741403184b08794618491748073615265328691849163914391648187419731403184b087946194917461526532869184916391439190419731917497838073874184b0879491848073708186718471874184b093b881b3b253b031 box19941_23_gram427_run0_eq (run_from_eq row19941Orientation.signs 32 27 0x4321219021309120431032104097429621967094618491749074906261526052653286916391608192614031502184b0648097402130921032102196618491749074807390626152653292b186918491639143916481608197618741403184b087946184917480736152653286918491639143916481 box19941_23_gram427_run32_eq (box19941_23_gram427_run64_eq))

def box19941_23_gram427 : Tree 12 := .close 91 0x4321219021309120431032104097429621967094618491749074906261526052653286916391608192614031502184b0648097402130921032102196618491749074807390626152653292b186918491639143916481608197618741403184b08794618491748073615265328691849163914391648187419731403184b087946194917461526532869184916391439190419731917497838073874184b0879491848073708186718471874184b093b881b3b253b031
private theorem box19941_23_gram427_checked : box19941_23_gram427.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram425_right = true :=
  Tree.checkToFrom_close_eq box19941_23_gram427_run (by decide +kernel)

def box19941_23_gram425 : Tree 12 := .split 15 0x8794b974847174ba64a78794b74184b074ba81b343b1b351b251b051b731 3 11 (-107346941301522) box19941_23_gram426 box19941_23_gram427
private theorem box19941_23_gram425_checked : box19941_23_gram425.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram424_left = true :=
  Tree.checkToFrom_split_eq box19941_23_gram425_run box19941_23_gram425_left_eq box19941_23_gram425_right_eq box19941_23_gram426_checked box19941_23_gram427_checked

private def box19941_23_gram428_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram424_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_23_gram428_run0 : Option (Grid 12) := box19941_23_gram428_run0Rows.map Grid.ofRows
private theorem box19941_23_gram428_run0_eq : (box19941_23_gram424_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_23_gram428_run0 := by decide +kernel

private theorem box19941_23_gram428_run : box19941_23_gram424_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_23_gram428_run0 :=
  box19941_23_gram428_run0_eq

def box19941_23_gram428 : Tree 12 := .close 1 0xb031
private theorem box19941_23_gram428_checked : box19941_23_gram428.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram424_right = true :=
  Tree.checkToFrom_close_eq box19941_23_gram428_run (by decide +kernel)

def box19941_23_gram424 : Tree 12 := .split 0 0x0 1 11 (149505237467768) box19941_23_gram425 box19941_23_gram428
private theorem box19941_23_gram424_checked : box19941_23_gram424.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram423_left = true :=
  Tree.checkToFrom_split_eq box19941_23_gram424_run box19941_23_gram424_left_eq box19941_23_gram424_right_eq box19941_23_gram425_checked box19941_23_gram428_checked

private def box19941_23_gram429_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram423_right.bind (run row19941Orientation.signs 6 0x74ba74b9b49797b4b794b974))).map Grid.toRows)
private def box19941_23_gram429_run0 : Option (Grid 12) := box19941_23_gram429_run0Rows.map Grid.ofRows
private theorem box19941_23_gram429_run0_eq : (box19941_23_gram423_right.bind (run row19941Orientation.signs 6 0x74ba74b9b49797b4b794b974)) = box19941_23_gram429_run0 := by decide +kernel

private theorem box19941_23_gram429_run : box19941_23_gram423_right.bind (run row19941Orientation.signs 6 0x74ba74b9b49797b4b794b974) = box19941_23_gram429_run0 :=
  box19941_23_gram429_run0_eq

def box19941_23_gram429 : Tree 12 := .close 6 0x74ba74b9b49797b4b794b974
private theorem box19941_23_gram429_checked : box19941_23_gram429.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram423_right = true :=
  Tree.checkToFrom_close_eq box19941_23_gram429_run (by decide +kernel)

def box19941_23_gram423 : Tree 12 := .split 4 0xb73174bab153b731 4 11 (162676291391895) box19941_23_gram424 box19941_23_gram429
private theorem box19941_23_gram423_checked : box19941_23_gram423.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram422_left = true :=
  Tree.checkToFrom_split_eq box19941_23_gram423_run box19941_23_gram423_left_eq box19941_23_gram423_right_eq box19941_23_gram424_checked box19941_23_gram429_checked

private def box19941_23_gram430_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram422_right.bind (run row19941Orientation.signs 1 0xb083))).map Grid.toRows)
private def box19941_23_gram430_run0 : Option (Grid 12) := box19941_23_gram430_run0Rows.map Grid.ofRows
private theorem box19941_23_gram430_run0_eq : (box19941_23_gram422_right.bind (run row19941Orientation.signs 1 0xb083)) = box19941_23_gram430_run0 := by decide +kernel

private theorem box19941_23_gram430_run : box19941_23_gram422_right.bind (run row19941Orientation.signs 1 0xb083) = box19941_23_gram430_run0 :=
  box19941_23_gram430_run0_eq

private def box19941_23_gram430_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram430_run0 0 0 1 11 (162676291391895) false).map Grid.toRows)
private def box19941_23_gram430_left : Option (Grid 12) := box19941_23_gram430_leftRows.map Grid.ofRows
private theorem box19941_23_gram430_left_eq : splitChild? row19941Orientation.signs box19941_23_gram430_run0 0 0 1 11 (162676291391895) false = box19941_23_gram430_left := by decide +kernel

private def box19941_23_gram430_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram430_run0 0 0 1 11 (162676291391895) true).map Grid.toRows)
private def box19941_23_gram430_right : Option (Grid 12) := box19941_23_gram430_rightRows.map Grid.ofRows
private theorem box19941_23_gram430_right_eq : splitChild? row19941Orientation.signs box19941_23_gram430_run0 0 0 1 11 (162676291391895) true = box19941_23_gram430_right := by decide +kernel

private def box19941_23_gram431_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram430_left.bind (run row19941Orientation.signs 1 0xb051))).map Grid.toRows)
private def box19941_23_gram431_run0 : Option (Grid 12) := box19941_23_gram431_run0Rows.map Grid.ofRows
private theorem box19941_23_gram431_run0_eq : (box19941_23_gram430_left.bind (run row19941Orientation.signs 1 0xb051)) = box19941_23_gram431_run0 := by decide +kernel

private theorem box19941_23_gram431_run : box19941_23_gram430_left.bind (run row19941Orientation.signs 1 0xb051) = box19941_23_gram431_run0 :=
  box19941_23_gram431_run0_eq

private def box19941_23_gram431_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram431_run0 0 0 4 11 (162676291391895) false).map Grid.toRows)
private def box19941_23_gram431_left : Option (Grid 12) := box19941_23_gram431_leftRows.map Grid.ofRows
private theorem box19941_23_gram431_left_eq : splitChild? row19941Orientation.signs box19941_23_gram431_run0 0 0 4 11 (162676291391895) false = box19941_23_gram431_left := by decide +kernel

private def box19941_23_gram431_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram431_run0 0 0 4 11 (162676291391895) true).map Grid.toRows)
private def box19941_23_gram431_right : Option (Grid 12) := box19941_23_gram431_rightRows.map Grid.ofRows
private theorem box19941_23_gram431_right_eq : splitChild? row19941Orientation.signs box19941_23_gram431_run0 0 0 4 11 (162676291391895) true = box19941_23_gram431_right := by decide +kernel

private theorem box19941_23_gram432_run : box19941_23_gram431_left.bind (run row19941Orientation.signs 0 0x0) = box19941_23_gram431_left :=
  run_from_zero row19941Orientation.signs 0 box19941_23_gram431_left

private def box19941_23_gram432_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram431_left 0 0 3 11 (-53152670536211) false).map Grid.toRows)
private def box19941_23_gram432_left : Option (Grid 12) := box19941_23_gram432_leftRows.map Grid.ofRows
private theorem box19941_23_gram432_left_eq : splitChild? row19941Orientation.signs box19941_23_gram431_left 0 0 3 11 (-53152670536211) false = box19941_23_gram432_left := by decide +kernel

private def box19941_23_gram432_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram431_left 0 0 3 11 (-53152670536211) true).map Grid.toRows)
private def box19941_23_gram432_right : Option (Grid 12) := box19941_23_gram432_rightRows.map Grid.ofRows
private theorem box19941_23_gram432_right_eq : splitChild? row19941Orientation.signs box19941_23_gram431_left 0 0 3 11 (-53152670536211) true = box19941_23_gram432_right := by decide +kernel

private def box19941_23_gram433_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram432_left.bind (run row19941Orientation.signs 3 0x43baa2b5b253))).map Grid.toRows)
private def box19941_23_gram433_run0 : Option (Grid 12) := box19941_23_gram433_run0Rows.map Grid.ofRows
private theorem box19941_23_gram433_run0_eq : (box19941_23_gram432_left.bind (run row19941Orientation.signs 3 0x43baa2b5b253)) = box19941_23_gram433_run0 := by decide +kernel

private theorem box19941_23_gram433_run : box19941_23_gram432_left.bind (run row19941Orientation.signs 3 0x43baa2b5b253) = box19941_23_gram433_run0 :=
  box19941_23_gram433_run0_eq

private def box19941_23_gram433_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram433_run0 0 0 1 11 (139903880076989) false).map Grid.toRows)
private def box19941_23_gram433_left : Option (Grid 12) := box19941_23_gram433_leftRows.map Grid.ofRows
private theorem box19941_23_gram433_left_eq : splitChild? row19941Orientation.signs box19941_23_gram433_run0 0 0 1 11 (139903880076989) false = box19941_23_gram433_left := by decide +kernel

private def box19941_23_gram433_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram433_run0 0 0 1 11 (139903880076989) true).map Grid.toRows)
private def box19941_23_gram433_right : Option (Grid 12) := box19941_23_gram433_rightRows.map Grid.ofRows
private theorem box19941_23_gram433_right_eq : splitChild? row19941Orientation.signs box19941_23_gram433_run0 0 0 1 11 (139903880076989) true = box19941_23_gram433_right := by decide +kernel

private def box19941_23_gram434_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram433_left.bind (run row19941Orientation.signs 32 0x312032ba2196a276a394a6b3a2b3619372536152b632653263914391729193719271973121306120321021b993b8a3b7b6a7b974a974a674917492b39783b74174ba93b8b97487b3b74174bab74174bab74174bab731))).map Grid.toRows)
private def box19941_23_gram434_run0 : Option (Grid 12) := box19941_23_gram434_run0Rows.map Grid.ofRows
private theorem box19941_23_gram434_run0_eq : (box19941_23_gram433_left.bind (run row19941Orientation.signs 32 0x312032ba2196a276a394a6b3a2b3619372536152b632653263914391729193719271973121306120321021b993b8a3b7b6a7b974a974a674917492b39783b74174ba93b8b97487b3b74174bab74174bab74174bab731)) = box19941_23_gram434_run0 := by decide +kernel

private def box19941_23_gram434_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram434_run0.bind (run row19941Orientation.signs 11 0x312032ba2196a276a394a6b3a2b3619372536152b632))).map Grid.toRows)
private def box19941_23_gram434_run32 : Option (Grid 12) := box19941_23_gram434_run32Rows.map Grid.ofRows
private theorem box19941_23_gram434_run32_eq : (box19941_23_gram434_run0.bind (run row19941Orientation.signs 11 0x312032ba2196a276a394a6b3a2b3619372536152b632)) = box19941_23_gram434_run32 := by decide +kernel

private theorem box19941_23_gram434_run : box19941_23_gram433_left.bind (run row19941Orientation.signs 43 0x312032ba2196a276a394a6b3a2b3619372536152b632653263914391729193719271973121306120321021b993b8a3b7b6a7b974a974a674917492b39783b74174ba93b8b97487b3b74174bab74174bab74174bab731) = box19941_23_gram434_run32 :=
  run_from_eq row19941Orientation.signs 32 11 0x312032ba2196a276a394a6b3a2b3619372536152b632653263914391729193719271973121306120321021b993b8a3b7b6a7b974a974a674917492b39783b74174ba93b8b97487b3b74174bab74174bab74174bab731 box19941_23_gram434_run0_eq (box19941_23_gram434_run32_eq)

def box19941_23_gram434 : Tree 12 := .close 43 0x312032ba2196a276a394a6b3a2b3619372536152b632653263914391729193719271973121306120321021b993b8a3b7b6a7b974a974a674917492b39783b74174ba93b8b97487b3b74174bab74174bab74174bab731
private theorem box19941_23_gram434_checked : box19941_23_gram434.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram433_left = true :=
  Tree.checkToFrom_close_eq box19941_23_gram434_run (by decide +kernel)

private def box19941_23_gram435_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram433_right.bind (run row19941Orientation.signs 32 0xa043a3b2a362b3414310321063b84097a296219670946184a97491749074a9b3a6b386b3a2b390b290626152b632653292b1849163914391b9816481b08193719041973184b074ba93b8a3b7b6a76497b974a67491749783807361526532648163817081b67186718471b741403184b074ba93b864a787949184b97487b36183615265326381b08184714351b741873184b074baa2b581b3a5b154b1b081b051b73181b0))).map Grid.toRows)
private def box19941_23_gram435_run0 : Option (Grid 12) := box19941_23_gram435_run0Rows.map Grid.ofRows
private theorem box19941_23_gram435_run0_eq : (box19941_23_gram433_right.bind (run row19941Orientation.signs 32 0xa043a3b2a362b3414310321063b84097a296219670946184a97491749074a9b3a6b386b3a2b390b290626152b632653292b1849163914391b9816481b08193719041973184b074ba93b8a3b7b6a76497b974a67491749783807361526532648163817081b67186718471b741403184b074ba93b864a787949184b97487b36183615265326381b08184714351b741873184b074baa2b581b3a5b154b1b081b051b73181b0)) = box19941_23_gram435_run0 := by decide +kernel

private def box19941_23_gram435_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram435_run0.bind (run row19941Orientation.signs 32 0xa043a3b2a362b3414310321063b84097a296219670946184a97491749074a9b3a6b386b3a2b390b290626152b632653292b1849163914391b9816481b08193719041973184b074ba93b8a3b7b6a76497b974a67491749783807361526532648163817081))).map Grid.toRows)
private def box19941_23_gram435_run32 : Option (Grid 12) := box19941_23_gram435_run32Rows.map Grid.ofRows
private theorem box19941_23_gram435_run32_eq : (box19941_23_gram435_run0.bind (run row19941Orientation.signs 32 0xa043a3b2a362b3414310321063b84097a296219670946184a97491749074a9b3a6b386b3a2b390b290626152b632653292b1849163914391b9816481b08193719041973184b074ba93b8a3b7b6a76497b974a67491749783807361526532648163817081)) = box19941_23_gram435_run32 := by decide +kernel

private def box19941_23_gram435_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram435_run32.bind (run row19941Orientation.signs 18 0xa043a3b2a362b3414310321063b84097a296219670946184a97491749074a9b3a6b386b3))).map Grid.toRows)
private def box19941_23_gram435_run64 : Option (Grid 12) := box19941_23_gram435_run64Rows.map Grid.ofRows
private theorem box19941_23_gram435_run64_eq : (box19941_23_gram435_run32.bind (run row19941Orientation.signs 18 0xa043a3b2a362b3414310321063b84097a296219670946184a97491749074a9b3a6b386b3)) = box19941_23_gram435_run64 := by decide +kernel

private theorem box19941_23_gram435_run : box19941_23_gram433_right.bind (run row19941Orientation.signs 82 0xa043a3b2a362b3414310321063b84097a296219670946184a97491749074a9b3a6b386b3a2b390b290626152b632653292b1849163914391b9816481b08193719041973184b074ba93b8a3b7b6a76497b974a67491749783807361526532648163817081b67186718471b741403184b074ba93b864a787949184b97487b36183615265326381b08184714351b741873184b074baa2b581b3a5b154b1b081b051b73181b0) = box19941_23_gram435_run64 :=
  run_from_eq row19941Orientation.signs 32 50 0xa043a3b2a362b3414310321063b84097a296219670946184a97491749074a9b3a6b386b3a2b390b290626152b632653292b1849163914391b9816481b08193719041973184b074ba93b8a3b7b6a76497b974a67491749783807361526532648163817081b67186718471b741403184b074ba93b864a787949184b97487b36183615265326381b08184714351b741873184b074baa2b581b3a5b154b1b081b051b73181b0 box19941_23_gram435_run0_eq (run_from_eq row19941Orientation.signs 32 18 0xa043a3b2a362b3414310321063b84097a296219670946184a97491749074a9b3a6b386b3a2b390b290626152b632653292b1849163914391b9816481b08193719041973184b074ba93b8a3b7b6a76497b974a67491749783807361526532648163817081 box19941_23_gram435_run32_eq (box19941_23_gram435_run64_eq))

def box19941_23_gram435 : Tree 12 := .close 82 0xa043a3b2a362b3414310321063b84097a296219670946184a97491749074a9b3a6b386b3a2b390b290626152b632653292b1849163914391b9816481b08193719041973184b074ba93b8a3b7b6a76497b974a67491749783807361526532648163817081b67186718471b741403184b074ba93b864a787949184b97487b36183615265326381b08184714351b741873184b074baa2b581b3a5b154b1b081b051b73181b0
private theorem box19941_23_gram435_checked : box19941_23_gram435.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram433_right = true :=
  Tree.checkToFrom_close_eq box19941_23_gram435_run (by decide +kernel)

def box19941_23_gram433 : Tree 12 := .split 3 0x43baa2b5b253 1 11 (139903880076989) box19941_23_gram434 box19941_23_gram435
private theorem box19941_23_gram433_checked : box19941_23_gram433.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram432_left = true :=
  Tree.checkToFrom_split_eq box19941_23_gram433_run box19941_23_gram433_left_eq box19941_23_gram433_right_eq box19941_23_gram434_checked box19941_23_gram435_checked

private def box19941_23_gram436_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram432_right.bind (run row19941Orientation.signs 13 0x653163b06130632063b260b26032b671b72132b0b683b083b253))).map Grid.toRows)
private def box19941_23_gram436_run0 : Option (Grid 12) := box19941_23_gram436_run0Rows.map Grid.ofRows
private theorem box19941_23_gram436_run0_eq : (box19941_23_gram432_right.bind (run row19941Orientation.signs 13 0x653163b06130632063b260b26032b671b72132b0b683b083b253)) = box19941_23_gram436_run0 := by decide +kernel

private theorem box19941_23_gram436_run : box19941_23_gram432_right.bind (run row19941Orientation.signs 13 0x653163b06130632063b260b26032b671b72132b0b683b083b253) = box19941_23_gram436_run0 :=
  box19941_23_gram436_run0_eq

def box19941_23_gram436 : Tree 12 := .close 13 0x653163b06130632063b260b26032b671b72132b0b683b083b253
private theorem box19941_23_gram436_checked : box19941_23_gram436.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram432_right = true :=
  Tree.checkToFrom_close_eq box19941_23_gram436_run (by decide +kernel)

def box19941_23_gram432 : Tree 12 := .split 0 0x0 3 11 (-53152670536211) box19941_23_gram433 box19941_23_gram436
private theorem box19941_23_gram432_checked : box19941_23_gram432.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram431_left = true :=
  Tree.checkToFrom_split_eq box19941_23_gram432_run box19941_23_gram432_left_eq box19941_23_gram432_right_eq box19941_23_gram433_checked box19941_23_gram436_checked

private def box19941_23_gram437_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram431_right.bind (run row19941Orientation.signs 2 0xb98484b0))).map Grid.toRows)
private def box19941_23_gram437_run0 : Option (Grid 12) := box19941_23_gram437_run0Rows.map Grid.ofRows
private theorem box19941_23_gram437_run0_eq : (box19941_23_gram431_right.bind (run row19941Orientation.signs 2 0xb98484b0)) = box19941_23_gram437_run0 := by decide +kernel

private theorem box19941_23_gram437_run : box19941_23_gram431_right.bind (run row19941Orientation.signs 2 0xb98484b0) = box19941_23_gram437_run0 :=
  box19941_23_gram437_run0_eq

private def box19941_23_gram437_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram437_run0 0 0 3 11 (-53152670536211) false).map Grid.toRows)
private def box19941_23_gram437_left : Option (Grid 12) := box19941_23_gram437_leftRows.map Grid.ofRows
private theorem box19941_23_gram437_left_eq : splitChild? row19941Orientation.signs box19941_23_gram437_run0 0 0 3 11 (-53152670536211) false = box19941_23_gram437_left := by decide +kernel

private def box19941_23_gram437_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram437_run0 0 0 3 11 (-53152670536211) true).map Grid.toRows)
private def box19941_23_gram437_right : Option (Grid 12) := box19941_23_gram437_rightRows.map Grid.ofRows
private theorem box19941_23_gram437_right_eq : splitChild? row19941Orientation.signs box19941_23_gram437_run0 0 0 3 11 (-53152670536211) true = box19941_23_gram437_right := by decide +kernel

private def box19941_23_gram438_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram437_left.bind (run row19941Orientation.signs 5 0x84b0408174ba81b3b731))).map Grid.toRows)
private def box19941_23_gram438_run0 : Option (Grid 12) := box19941_23_gram438_run0Rows.map Grid.ofRows
private theorem box19941_23_gram438_run0_eq : (box19941_23_gram437_left.bind (run row19941Orientation.signs 5 0x84b0408174ba81b3b731)) = box19941_23_gram438_run0 := by decide +kernel

private theorem box19941_23_gram438_run : box19941_23_gram437_left.bind (run row19941Orientation.signs 5 0x84b0408174ba81b3b731) = box19941_23_gram438_run0 :=
  box19941_23_gram438_run0_eq

private def box19941_23_gram438_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram438_run0 0 0 4 11 (185448702706801) false).map Grid.toRows)
private def box19941_23_gram438_left : Option (Grid 12) := box19941_23_gram438_leftRows.map Grid.ofRows
private theorem box19941_23_gram438_left_eq : splitChild? row19941Orientation.signs box19941_23_gram438_run0 0 0 4 11 (185448702706801) false = box19941_23_gram438_left := by decide +kernel

private def box19941_23_gram438_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram438_run0 0 0 4 11 (185448702706801) true).map Grid.toRows)
private def box19941_23_gram438_right : Option (Grid 12) := box19941_23_gram438_rightRows.map Grid.ofRows
private theorem box19941_23_gram438_right_eq : splitChild? row19941Orientation.signs box19941_23_gram438_run0 0 0 4 11 (185448702706801) true = box19941_23_gram438_right := by decide +kernel

private def box19941_23_gram439_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram438_left.bind (run row19941Orientation.signs 10 0x719497849184874174ba74b9b7a4b74174bab741))).map Grid.toRows)
private def box19941_23_gram439_run0 : Option (Grid 12) := box19941_23_gram439_run0Rows.map Grid.ofRows
private theorem box19941_23_gram439_run0_eq : (box19941_23_gram438_left.bind (run row19941Orientation.signs 10 0x719497849184874174ba74b9b7a4b74174bab741)) = box19941_23_gram439_run0 := by decide +kernel

private theorem box19941_23_gram439_run : box19941_23_gram438_left.bind (run row19941Orientation.signs 10 0x719497849184874174ba74b9b7a4b74174bab741) = box19941_23_gram439_run0 :=
  box19941_23_gram439_run0_eq

def box19941_23_gram439 : Tree 12 := .close 10 0x719497849184874174ba74b9b7a4b74174bab741
private theorem box19941_23_gram439_checked : box19941_23_gram439.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram438_left = true :=
  Tree.checkToFrom_close_eq box19941_23_gram439_run (by decide +kernel)

private def box19941_23_gram440_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram438_right.bind (run row19941Orientation.signs 1 0xb084))).map Grid.toRows)
private def box19941_23_gram440_run0 : Option (Grid 12) := box19941_23_gram440_run0Rows.map Grid.ofRows
private theorem box19941_23_gram440_run0_eq : (box19941_23_gram438_right.bind (run row19941Orientation.signs 1 0xb084)) = box19941_23_gram440_run0 := by decide +kernel

private theorem box19941_23_gram440_run : box19941_23_gram438_right.bind (run row19941Orientation.signs 1 0xb084) = box19941_23_gram440_run0 :=
  box19941_23_gram440_run0_eq

def box19941_23_gram440 : Tree 12 := .close 1 0xb084
private theorem box19941_23_gram440_checked : box19941_23_gram440.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram438_right = true :=
  Tree.checkToFrom_close_eq box19941_23_gram440_run (by decide +kernel)

def box19941_23_gram438 : Tree 12 := .split 5 0x84b0408174ba81b3b731 4 11 (185448702706801) box19941_23_gram439 box19941_23_gram440
private theorem box19941_23_gram438_checked : box19941_23_gram438.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram437_left = true :=
  Tree.checkToFrom_split_eq box19941_23_gram438_run box19941_23_gram438_left_eq box19941_23_gram438_right_eq box19941_23_gram439_checked box19941_23_gram440_checked

private def box19941_23_gram441_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram437_right.bind (run row19941Orientation.signs 7 0xb362b652653263b993b8b683b253))).map Grid.toRows)
private def box19941_23_gram441_run0 : Option (Grid 12) := box19941_23_gram441_run0Rows.map Grid.ofRows
private theorem box19941_23_gram441_run0_eq : (box19941_23_gram437_right.bind (run row19941Orientation.signs 7 0xb362b652653263b993b8b683b253)) = box19941_23_gram441_run0 := by decide +kernel

private theorem box19941_23_gram441_run : box19941_23_gram437_right.bind (run row19941Orientation.signs 7 0xb362b652653263b993b8b683b253) = box19941_23_gram441_run0 :=
  box19941_23_gram441_run0_eq

def box19941_23_gram441 : Tree 12 := .close 7 0xb362b652653263b993b8b683b253
private theorem box19941_23_gram441_checked : box19941_23_gram441.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram437_right = true :=
  Tree.checkToFrom_close_eq box19941_23_gram441_run (by decide +kernel)

def box19941_23_gram437 : Tree 12 := .split 2 0xb98484b0 3 11 (-53152670536211) box19941_23_gram438 box19941_23_gram441
private theorem box19941_23_gram437_checked : box19941_23_gram437.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram431_right = true :=
  Tree.checkToFrom_split_eq box19941_23_gram437_run box19941_23_gram437_left_eq box19941_23_gram437_right_eq box19941_23_gram438_checked box19941_23_gram441_checked

def box19941_23_gram431 : Tree 12 := .split 1 0xb051 4 11 (162676291391895) box19941_23_gram432 box19941_23_gram437
private theorem box19941_23_gram431_checked : box19941_23_gram431.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram430_left = true :=
  Tree.checkToFrom_split_eq box19941_23_gram431_run box19941_23_gram431_left_eq box19941_23_gram431_right_eq box19941_23_gram432_checked box19941_23_gram437_checked

private def box19941_23_gram442_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram430_right.bind (run row19941Orientation.signs 23 0x60b3b683607363b260b2b6526052653250b1b6816381b130b3106183615265326381b081708181b3b253b351b051))).map Grid.toRows)
private def box19941_23_gram442_run0 : Option (Grid 12) := box19941_23_gram442_run0Rows.map Grid.ofRows
private theorem box19941_23_gram442_run0_eq : (box19941_23_gram430_right.bind (run row19941Orientation.signs 23 0x60b3b683607363b260b2b6526052653250b1b6816381b130b3106183615265326381b081708181b3b253b351b051)) = box19941_23_gram442_run0 := by decide +kernel

private theorem box19941_23_gram442_run : box19941_23_gram430_right.bind (run row19941Orientation.signs 23 0x60b3b683607363b260b2b6526052653250b1b6816381b130b3106183615265326381b081708181b3b253b351b051) = box19941_23_gram442_run0 :=
  box19941_23_gram442_run0_eq

def box19941_23_gram442 : Tree 12 := .close 23 0x60b3b683607363b260b2b6526052653250b1b6816381b130b3106183615265326381b081708181b3b253b351b051
private theorem box19941_23_gram442_checked : box19941_23_gram442.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram430_right = true :=
  Tree.checkToFrom_close_eq box19941_23_gram442_run (by decide +kernel)

def box19941_23_gram430 : Tree 12 := .split 1 0xb083 1 11 (162676291391895) box19941_23_gram431 box19941_23_gram442
private theorem box19941_23_gram430_checked : box19941_23_gram430.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram422_right = true :=
  Tree.checkToFrom_split_eq box19941_23_gram430_run box19941_23_gram430_left_eq box19941_23_gram430_right_eq box19941_23_gram431_checked box19941_23_gram442_checked

def box19941_23_gram422 : Tree 12 := .split 0 0x0 3 11 (-80263517569960) box19941_23_gram423 box19941_23_gram430
theorem box19941_23_gram422_checked : box19941_23_gram422.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram390_right = true :=
  Tree.checkToFrom_split_eq box19941_23_gram422_run box19941_23_gram422_left_eq box19941_23_gram422_right_eq box19941_23_gram423_checked box19941_23_gram430_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
