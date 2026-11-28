module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box22.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box22.Bounds

/-! # Gram checks for row 19941 on coherence interval 22

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box19941_22_gram396_run : box19941_22_gram362_right.bind (run row19941Orientation.signs 0 0x0) = box19941_22_gram362_right :=
  run_from_zero row19941Orientation.signs 0 box19941_22_gram362_right

private def box19941_22_gram396_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram362_right 0 0 3 11 (-80329771010591) false).map Grid.toRows)
private def box19941_22_gram396_left : Option (Grid 12) := box19941_22_gram396_leftRows.map Grid.ofRows
private theorem box19941_22_gram396_left_eq : splitChild? row19941Orientation.signs box19941_22_gram362_right 0 0 3 11 (-80329771010591) false = box19941_22_gram396_left := by decide +kernel

private def box19941_22_gram396_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram362_right 0 0 3 11 (-80329771010591) true).map Grid.toRows)
private def box19941_22_gram396_right : Option (Grid 12) := box19941_22_gram396_rightRows.map Grid.ofRows
private theorem box19941_22_gram396_right_eq : splitChild? row19941Orientation.signs box19941_22_gram362_right 0 0 3 11 (-80329771010591) true = box19941_22_gram396_right := by decide +kernel

private def box19941_22_gram397_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram396_left.bind (run row19941Orientation.signs 4 0xb73174bab153b731))).map Grid.toRows)
private def box19941_22_gram397_run0 : Option (Grid 12) := box19941_22_gram397_run0Rows.map Grid.ofRows
private theorem box19941_22_gram397_run0_eq : (box19941_22_gram396_left.bind (run row19941Orientation.signs 4 0xb73174bab153b731)) = box19941_22_gram397_run0 := by decide +kernel

private theorem box19941_22_gram397_run : box19941_22_gram396_left.bind (run row19941Orientation.signs 4 0xb73174bab153b731) = box19941_22_gram397_run0 :=
  box19941_22_gram397_run0_eq

private def box19941_22_gram397_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram397_run0 0 0 4 11 (162401289652454) false).map Grid.toRows)
private def box19941_22_gram397_left : Option (Grid 12) := box19941_22_gram397_leftRows.map Grid.ofRows
private theorem box19941_22_gram397_left_eq : splitChild? row19941Orientation.signs box19941_22_gram397_run0 0 0 4 11 (162401289652454) false = box19941_22_gram397_left := by decide +kernel

private def box19941_22_gram397_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram397_run0 0 0 4 11 (162401289652454) true).map Grid.toRows)
private def box19941_22_gram397_right : Option (Grid 12) := box19941_22_gram397_rightRows.map Grid.ofRows
private theorem box19941_22_gram397_right_eq : splitChild? row19941Orientation.signs box19941_22_gram397_run0 0 0 4 11 (162401289652454) true = box19941_22_gram397_right := by decide +kernel

private theorem box19941_22_gram398_run : box19941_22_gram397_left.bind (run row19941Orientation.signs 0 0x0) = box19941_22_gram397_left :=
  run_from_zero row19941Orientation.signs 0 box19941_22_gram397_left

private def box19941_22_gram398_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram397_left 0 0 1 11 (149355947122875) false).map Grid.toRows)
private def box19941_22_gram398_left : Option (Grid 12) := box19941_22_gram398_leftRows.map Grid.ofRows
private theorem box19941_22_gram398_left_eq : splitChild? row19941Orientation.signs box19941_22_gram397_left 0 0 1 11 (149355947122875) false = box19941_22_gram398_left := by decide +kernel

private def box19941_22_gram398_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram397_left 0 0 1 11 (149355947122875) true).map Grid.toRows)
private def box19941_22_gram398_right : Option (Grid 12) := box19941_22_gram398_rightRows.map Grid.ofRows
private theorem box19941_22_gram398_right_eq : splitChild? row19941Orientation.signs box19941_22_gram397_left 0 0 1 11 (149355947122875) true = box19941_22_gram398_right := by decide +kernel

private def box19941_22_gram399_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram398_left.bind (run row19941Orientation.signs 17 0x74ba64a78794b9748471b741874174bab74184b074ba81b343b1b251b051b731b031))).map Grid.toRows)
private def box19941_22_gram399_run0 : Option (Grid 12) := box19941_22_gram399_run0Rows.map Grid.ofRows
private theorem box19941_22_gram399_run0_eq : (box19941_22_gram398_left.bind (run row19941Orientation.signs 17 0x74ba64a78794b9748471b741874174bab74184b074ba81b343b1b251b051b731b031)) = box19941_22_gram399_run0 := by decide +kernel

private theorem box19941_22_gram399_run : box19941_22_gram398_left.bind (run row19941Orientation.signs 17 0x74ba64a78794b9748471b741874174bab74184b074ba81b343b1b251b051b731b031) = box19941_22_gram399_run0 :=
  box19941_22_gram399_run0_eq

private def box19941_22_gram399_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram399_run0 0 0 3 11 (-107720885313546) false).map Grid.toRows)
private def box19941_22_gram399_left : Option (Grid 12) := box19941_22_gram399_leftRows.map Grid.ofRows
private theorem box19941_22_gram399_left_eq : splitChild? row19941Orientation.signs box19941_22_gram399_run0 0 0 3 11 (-107720885313546) false = box19941_22_gram399_left := by decide +kernel

private def box19941_22_gram399_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram399_run0 0 0 3 11 (-107720885313546) true).map Grid.toRows)
private def box19941_22_gram399_right : Option (Grid 12) := box19941_22_gram399_rightRows.map Grid.ofRows
private theorem box19941_22_gram399_right_eq : splitChild? row19941Orientation.signs box19941_22_gram399_run0 0 0 3 11 (-107720885313546) true = box19941_22_gram399_right := by decide +kernel

private def box19941_22_gram400_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram399_left.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_22_gram400_run0 : Option (Grid 12) := box19941_22_gram400_run0Rows.map Grid.ofRows
private theorem box19941_22_gram400_run0_eq : (box19941_22_gram399_left.bind (run row19941Orientation.signs 1 0xb031)) = box19941_22_gram400_run0 := by decide +kernel

private theorem box19941_22_gram400_run : box19941_22_gram399_left.bind (run row19941Orientation.signs 1 0xb031) = box19941_22_gram400_run0 :=
  box19941_22_gram400_run0_eq

def box19941_22_gram400 : Tree 12 := .close 1 0xb031
private theorem box19941_22_gram400_checked : box19941_22_gram400.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram399_left = true :=
  Tree.checkToFrom_close_eq box19941_22_gram400_run (by decide +kernel)

private def box19941_22_gram401_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram399_right.bind (run row19941Orientation.signs 32 0xa276a2b3b253536272917261974021303210a29621966184a67491749074906261526052653292b18691849163916481608197614031502184b02130321021966184917480736152653292b1869184916391439187419731403184b0648087946194917480736152653286918491639143919041973184b0879461949174978380738471874184b0879491848073708186718471874184b093b8a3b781b3b2538471b031))).map Grid.toRows)
private def box19941_22_gram401_run0 : Option (Grid 12) := box19941_22_gram401_run0Rows.map Grid.ofRows
private theorem box19941_22_gram401_run0_eq : (box19941_22_gram399_right.bind (run row19941Orientation.signs 32 0xa276a2b3b253536272917261974021303210a29621966184a67491749074906261526052653292b18691849163916481608197614031502184b02130321021966184917480736152653292b1869184916391439187419731403184b0648087946194917480736152653286918491639143919041973184b0879461949174978380738471874184b0879491848073708186718471874184b093b8a3b781b3b2538471b031)) = box19941_22_gram401_run0 := by decide +kernel

private def box19941_22_gram401_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram401_run0.bind (run row19941Orientation.signs 32 0xa276a2b3b253536272917261974021303210a29621966184a67491749074906261526052653292b18691849163916481608197614031502184b02130321021966184917480736152653292b1869184916391439187419731403184b06480879461949174))).map Grid.toRows)
private def box19941_22_gram401_run32 : Option (Grid 12) := box19941_22_gram401_run32Rows.map Grid.ofRows
private theorem box19941_22_gram401_run32_eq : (box19941_22_gram401_run0.bind (run row19941Orientation.signs 32 0xa276a2b3b253536272917261974021303210a29621966184a67491749074906261526052653292b18691849163916481608197614031502184b02130321021966184917480736152653292b1869184916391439187419731403184b06480879461949174)) = box19941_22_gram401_run32 := by decide +kernel

private def box19941_22_gram401_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram401_run32.bind (run row19941Orientation.signs 18 0xa276a2b3b253536272917261974021303210a29621966184a67491749074906261526052))).map Grid.toRows)
private def box19941_22_gram401_run64 : Option (Grid 12) := box19941_22_gram401_run64Rows.map Grid.ofRows
private theorem box19941_22_gram401_run64_eq : (box19941_22_gram401_run32.bind (run row19941Orientation.signs 18 0xa276a2b3b253536272917261974021303210a29621966184a67491749074906261526052)) = box19941_22_gram401_run64 := by decide +kernel

private theorem box19941_22_gram401_run : box19941_22_gram399_right.bind (run row19941Orientation.signs 82 0xa276a2b3b253536272917261974021303210a29621966184a67491749074906261526052653292b18691849163916481608197614031502184b02130321021966184917480736152653292b1869184916391439187419731403184b0648087946194917480736152653286918491639143919041973184b0879461949174978380738471874184b0879491848073708186718471874184b093b8a3b781b3b2538471b031) = box19941_22_gram401_run64 :=
  run_from_eq row19941Orientation.signs 32 50 0xa276a2b3b253536272917261974021303210a29621966184a67491749074906261526052653292b18691849163916481608197614031502184b02130321021966184917480736152653292b1869184916391439187419731403184b0648087946194917480736152653286918491639143919041973184b0879461949174978380738471874184b0879491848073708186718471874184b093b8a3b781b3b2538471b031 box19941_22_gram401_run0_eq (run_from_eq row19941Orientation.signs 32 18 0xa276a2b3b253536272917261974021303210a29621966184a67491749074906261526052653292b18691849163916481608197614031502184b02130321021966184917480736152653292b1869184916391439187419731403184b06480879461949174 box19941_22_gram401_run32_eq (box19941_22_gram401_run64_eq))

def box19941_22_gram401 : Tree 12 := .close 82 0xa276a2b3b253536272917261974021303210a29621966184a67491749074906261526052653292b18691849163916481608197614031502184b02130321021966184917480736152653292b1869184916391439187419731403184b0648087946194917480736152653286918491639143919041973184b0879461949174978380738471874184b0879491848073708186718471874184b093b8a3b781b3b2538471b031
private theorem box19941_22_gram401_checked : box19941_22_gram401.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram399_right = true :=
  Tree.checkToFrom_close_eq box19941_22_gram401_run (by decide +kernel)

def box19941_22_gram399 : Tree 12 := .split 17 0x74ba64a78794b9748471b741874174bab74184b074ba81b343b1b251b051b731b031 3 11 (-107720885313546) box19941_22_gram400 box19941_22_gram401
private theorem box19941_22_gram399_checked : box19941_22_gram399.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram398_left = true :=
  Tree.checkToFrom_split_eq box19941_22_gram399_run box19941_22_gram399_left_eq box19941_22_gram399_right_eq box19941_22_gram400_checked box19941_22_gram401_checked

private def box19941_22_gram402_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram398_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_22_gram402_run0 : Option (Grid 12) := box19941_22_gram402_run0Rows.map Grid.ofRows
private theorem box19941_22_gram402_run0_eq : (box19941_22_gram398_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_22_gram402_run0 := by decide +kernel

private theorem box19941_22_gram402_run : box19941_22_gram398_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_22_gram402_run0 :=
  box19941_22_gram402_run0_eq

def box19941_22_gram402 : Tree 12 := .close 1 0xb031
private theorem box19941_22_gram402_checked : box19941_22_gram402.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram398_right = true :=
  Tree.checkToFrom_close_eq box19941_22_gram402_run (by decide +kernel)

def box19941_22_gram398 : Tree 12 := .split 0 0x0 1 11 (149355947122875) box19941_22_gram399 box19941_22_gram402
private theorem box19941_22_gram398_checked : box19941_22_gram398.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram397_left = true :=
  Tree.checkToFrom_split_eq box19941_22_gram398_run box19941_22_gram398_left_eq box19941_22_gram398_right_eq box19941_22_gram399_checked box19941_22_gram402_checked

private def box19941_22_gram403_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram397_right.bind (run row19941Orientation.signs 6 0x74ba74b9b49797b4b794b974))).map Grid.toRows)
private def box19941_22_gram403_run0 : Option (Grid 12) := box19941_22_gram403_run0Rows.map Grid.ofRows
private theorem box19941_22_gram403_run0_eq : (box19941_22_gram397_right.bind (run row19941Orientation.signs 6 0x74ba74b9b49797b4b794b974)) = box19941_22_gram403_run0 := by decide +kernel

private theorem box19941_22_gram403_run : box19941_22_gram397_right.bind (run row19941Orientation.signs 6 0x74ba74b9b49797b4b794b974) = box19941_22_gram403_run0 :=
  box19941_22_gram403_run0_eq

def box19941_22_gram403 : Tree 12 := .close 6 0x74ba74b9b49797b4b794b974
private theorem box19941_22_gram403_checked : box19941_22_gram403.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram397_right = true :=
  Tree.checkToFrom_close_eq box19941_22_gram403_run (by decide +kernel)

def box19941_22_gram397 : Tree 12 := .split 4 0xb73174bab153b731 4 11 (162401289652454) box19941_22_gram398 box19941_22_gram403
private theorem box19941_22_gram397_checked : box19941_22_gram397.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram396_left = true :=
  Tree.checkToFrom_split_eq box19941_22_gram397_run box19941_22_gram397_left_eq box19941_22_gram397_right_eq box19941_22_gram398_checked box19941_22_gram403_checked

private def box19941_22_gram404_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram396_right.bind (run row19941Orientation.signs 1 0xb083))).map Grid.toRows)
private def box19941_22_gram404_run0 : Option (Grid 12) := box19941_22_gram404_run0Rows.map Grid.ofRows
private theorem box19941_22_gram404_run0_eq : (box19941_22_gram396_right.bind (run row19941Orientation.signs 1 0xb083)) = box19941_22_gram404_run0 := by decide +kernel

private theorem box19941_22_gram404_run : box19941_22_gram396_right.bind (run row19941Orientation.signs 1 0xb083) = box19941_22_gram404_run0 :=
  box19941_22_gram404_run0_eq

private def box19941_22_gram404_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram404_run0 0 0 1 11 (162401289652454) false).map Grid.toRows)
private def box19941_22_gram404_left : Option (Grid 12) := box19941_22_gram404_leftRows.map Grid.ofRows
private theorem box19941_22_gram404_left_eq : splitChild? row19941Orientation.signs box19941_22_gram404_run0 0 0 1 11 (162401289652454) false = box19941_22_gram404_left := by decide +kernel

private def box19941_22_gram404_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram404_run0 0 0 1 11 (162401289652454) true).map Grid.toRows)
private def box19941_22_gram404_right : Option (Grid 12) := box19941_22_gram404_rightRows.map Grid.ofRows
private theorem box19941_22_gram404_right_eq : splitChild? row19941Orientation.signs box19941_22_gram404_run0 0 0 1 11 (162401289652454) true = box19941_22_gram404_right := by decide +kernel

private def box19941_22_gram405_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram404_left.bind (run row19941Orientation.signs 1 0xb051))).map Grid.toRows)
private def box19941_22_gram405_run0 : Option (Grid 12) := box19941_22_gram405_run0Rows.map Grid.ofRows
private theorem box19941_22_gram405_run0_eq : (box19941_22_gram404_left.bind (run row19941Orientation.signs 1 0xb051)) = box19941_22_gram405_run0 := by decide +kernel

private theorem box19941_22_gram405_run : box19941_22_gram404_left.bind (run row19941Orientation.signs 1 0xb051) = box19941_22_gram405_run0 :=
  box19941_22_gram405_run0_eq

private def box19941_22_gram405_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram405_run0 0 0 4 11 (162401289652454) false).map Grid.toRows)
private def box19941_22_gram405_left : Option (Grid 12) := box19941_22_gram405_leftRows.map Grid.ofRows
private theorem box19941_22_gram405_left_eq : splitChild? row19941Orientation.signs box19941_22_gram405_run0 0 0 4 11 (162401289652454) false = box19941_22_gram405_left := by decide +kernel

private def box19941_22_gram405_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram405_run0 0 0 4 11 (162401289652454) true).map Grid.toRows)
private def box19941_22_gram405_right : Option (Grid 12) := box19941_22_gram405_rightRows.map Grid.ofRows
private theorem box19941_22_gram405_right_eq : splitChild? row19941Orientation.signs box19941_22_gram405_run0 0 0 4 11 (162401289652454) true = box19941_22_gram405_right := by decide +kernel

private theorem box19941_22_gram406_run : box19941_22_gram405_left.bind (run row19941Orientation.signs 0 0x0) = box19941_22_gram405_left :=
  run_from_zero row19941Orientation.signs 0 box19941_22_gram405_left

private def box19941_22_gram406_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram405_left 0 0 3 11 (-52912870707845) false).map Grid.toRows)
private def box19941_22_gram406_left : Option (Grid 12) := box19941_22_gram406_leftRows.map Grid.ofRows
private theorem box19941_22_gram406_left_eq : splitChild? row19941Orientation.signs box19941_22_gram405_left 0 0 3 11 (-52912870707845) false = box19941_22_gram406_left := by decide +kernel

private def box19941_22_gram406_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram405_left 0 0 3 11 (-52912870707845) true).map Grid.toRows)
private def box19941_22_gram406_right : Option (Grid 12) := box19941_22_gram406_rightRows.map Grid.ofRows
private theorem box19941_22_gram406_right_eq : splitChild? row19941Orientation.signs box19941_22_gram405_left 0 0 3 11 (-52912870707845) true = box19941_22_gram406_right := by decide +kernel

private def box19941_22_gram407_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram406_left.bind (run row19941Orientation.signs 2 0xa2b5b253))).map Grid.toRows)
private def box19941_22_gram407_run0 : Option (Grid 12) := box19941_22_gram407_run0Rows.map Grid.ofRows
private theorem box19941_22_gram407_run0_eq : (box19941_22_gram406_left.bind (run row19941Orientation.signs 2 0xa2b5b253)) = box19941_22_gram407_run0 := by decide +kernel

private theorem box19941_22_gram407_run : box19941_22_gram406_left.bind (run row19941Orientation.signs 2 0xa2b5b253) = box19941_22_gram407_run0 :=
  box19941_22_gram407_run0_eq

private def box19941_22_gram407_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram407_run0 0 0 1 11 (139583736444561) false).map Grid.toRows)
private def box19941_22_gram407_left : Option (Grid 12) := box19941_22_gram407_leftRows.map Grid.ofRows
private theorem box19941_22_gram407_left_eq : splitChild? row19941Orientation.signs box19941_22_gram407_run0 0 0 1 11 (139583736444561) false = box19941_22_gram407_left := by decide +kernel

private def box19941_22_gram407_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram407_run0 0 0 1 11 (139583736444561) true).map Grid.toRows)
private def box19941_22_gram407_right : Option (Grid 12) := box19941_22_gram407_rightRows.map Grid.ofRows
private theorem box19941_22_gram407_right_eq : splitChild? row19941Orientation.signs box19941_22_gram407_run0 0 0 1 11 (139583736444561) true = box19941_22_gram407_right := by decide +kernel

private def box19941_22_gram408_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram407_left.bind (run row19941Orientation.signs 32 0x219792a672a67296a276a675a9749174a6b3a5b3a2b392b371937253b632753265326391b291729193719271973121306120321074ba21b993b8a3b7b6a7b974a674917492b39783b74174ba93b8b97487b3b74174bab74174baa5b1b74174baa1b4b731))).map Grid.toRows)
private def box19941_22_gram408_run0 : Option (Grid 12) := box19941_22_gram408_run0Rows.map Grid.ofRows
private theorem box19941_22_gram408_run0_eq : (box19941_22_gram407_left.bind (run row19941Orientation.signs 32 0x219792a672a67296a276a675a9749174a6b3a5b3a2b392b371937253b632753265326391b291729193719271973121306120321074ba21b993b8a3b7b6a7b974a674917492b39783b74174ba93b8b97487b3b74174bab74174baa5b1b74174baa1b4b731)) = box19941_22_gram408_run0 := by decide +kernel

private def box19941_22_gram408_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram408_run0.bind (run row19941Orientation.signs 18 0x219792a672a67296a276a675a9749174a6b3a5b3a2b392b371937253b632753265326391))).map Grid.toRows)
private def box19941_22_gram408_run32 : Option (Grid 12) := box19941_22_gram408_run32Rows.map Grid.ofRows
private theorem box19941_22_gram408_run32_eq : (box19941_22_gram408_run0.bind (run row19941Orientation.signs 18 0x219792a672a67296a276a675a9749174a6b3a5b3a2b392b371937253b632753265326391)) = box19941_22_gram408_run32 := by decide +kernel

private theorem box19941_22_gram408_run : box19941_22_gram407_left.bind (run row19941Orientation.signs 50 0x219792a672a67296a276a675a9749174a6b3a5b3a2b392b371937253b632753265326391b291729193719271973121306120321074ba21b993b8a3b7b6a7b974a674917492b39783b74174ba93b8b97487b3b74174bab74174baa5b1b74174baa1b4b731) = box19941_22_gram408_run32 :=
  run_from_eq row19941Orientation.signs 32 18 0x219792a672a67296a276a675a9749174a6b3a5b3a2b392b371937253b632753265326391b291729193719271973121306120321074ba21b993b8a3b7b6a7b974a674917492b39783b74174ba93b8b97487b3b74174bab74174baa5b1b74174baa1b4b731 box19941_22_gram408_run0_eq (box19941_22_gram408_run32_eq)

def box19941_22_gram408 : Tree 12 := .close 50 0x219792a672a67296a276a675a9749174a6b3a5b3a2b392b371937253b632753265326391b291729193719271973121306120321074ba21b993b8a3b7b6a7b974a674917492b39783b74174ba93b8b97487b3b74174bab74174baa5b1b74174baa1b4b731
private theorem box19941_22_gram408_checked : box19941_22_gram408.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram407_left = true :=
  Tree.checkToFrom_close_eq box19941_22_gram408_run (by decide +kernel)

private def box19941_22_gram409_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram407_right.bind (run row19941Orientation.signs 32 0xb165618486b365b3b6536532849184b0321064b963b8b6a76497219661849174a6b386b36152b632653292b184916391b9816481b081b67186718471b741973174ba93b8a3b7b6a764a78794b974a674917487b39783615265326381b74174ba93b89184b97461838471b741873184b074ba81b3b051b731))).map Grid.toRows)
private def box19941_22_gram409_run0 : Option (Grid 12) := box19941_22_gram409_run0Rows.map Grid.ofRows
private theorem box19941_22_gram409_run0_eq : (box19941_22_gram407_right.bind (run row19941Orientation.signs 32 0xb165618486b365b3b6536532849184b0321064b963b8b6a76497219661849174a6b386b36152b632653292b184916391b9816481b081b67186718471b741973174ba93b8a3b7b6a764a78794b974a674917487b39783615265326381b74174ba93b89184b97461838471b741873184b074ba81b3b051b731)) = box19941_22_gram409_run0 := by decide +kernel

private def box19941_22_gram409_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram409_run0.bind (run row19941Orientation.signs 28 0xb165618486b365b3b6536532849184b0321064b963b8b6a76497219661849174a6b386b36152b632653292b184916391b9816481b081b671))).map Grid.toRows)
private def box19941_22_gram409_run32 : Option (Grid 12) := box19941_22_gram409_run32Rows.map Grid.ofRows
private theorem box19941_22_gram409_run32_eq : (box19941_22_gram409_run0.bind (run row19941Orientation.signs 28 0xb165618486b365b3b6536532849184b0321064b963b8b6a76497219661849174a6b386b36152b632653292b184916391b9816481b081b671)) = box19941_22_gram409_run32 := by decide +kernel

private theorem box19941_22_gram409_run : box19941_22_gram407_right.bind (run row19941Orientation.signs 60 0xb165618486b365b3b6536532849184b0321064b963b8b6a76497219661849174a6b386b36152b632653292b184916391b9816481b081b67186718471b741973174ba93b8a3b7b6a764a78794b974a674917487b39783615265326381b74174ba93b89184b97461838471b741873184b074ba81b3b051b731) = box19941_22_gram409_run32 :=
  run_from_eq row19941Orientation.signs 32 28 0xb165618486b365b3b6536532849184b0321064b963b8b6a76497219661849174a6b386b36152b632653292b184916391b9816481b081b67186718471b741973174ba93b8a3b7b6a764a78794b974a674917487b39783615265326381b74174ba93b89184b97461838471b741873184b074ba81b3b051b731 box19941_22_gram409_run0_eq (box19941_22_gram409_run32_eq)

def box19941_22_gram409 : Tree 12 := .close 60 0xb165618486b365b3b6536532849184b0321064b963b8b6a76497219661849174a6b386b36152b632653292b184916391b9816481b081b67186718471b741973174ba93b8a3b7b6a764a78794b974a674917487b39783615265326381b74174ba93b89184b97461838471b741873184b074ba81b3b051b731
private theorem box19941_22_gram409_checked : box19941_22_gram409.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram407_right = true :=
  Tree.checkToFrom_close_eq box19941_22_gram409_run (by decide +kernel)

def box19941_22_gram407 : Tree 12 := .split 2 0xa2b5b253 1 11 (139583736444561) box19941_22_gram408 box19941_22_gram409
private theorem box19941_22_gram407_checked : box19941_22_gram407.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram406_left = true :=
  Tree.checkToFrom_split_eq box19941_22_gram407_run box19941_22_gram407_left_eq box19941_22_gram407_right_eq box19941_22_gram408_checked box19941_22_gram409_checked

private def box19941_22_gram410_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram406_right.bind (run row19941Orientation.signs 15 0xb031b360b160b6306130632063b260b26032b671b72132b0b683b083b253))).map Grid.toRows)
private def box19941_22_gram410_run0 : Option (Grid 12) := box19941_22_gram410_run0Rows.map Grid.ofRows
private theorem box19941_22_gram410_run0_eq : (box19941_22_gram406_right.bind (run row19941Orientation.signs 15 0xb031b360b160b6306130632063b260b26032b671b72132b0b683b083b253)) = box19941_22_gram410_run0 := by decide +kernel

private theorem box19941_22_gram410_run : box19941_22_gram406_right.bind (run row19941Orientation.signs 15 0xb031b360b160b6306130632063b260b26032b671b72132b0b683b083b253) = box19941_22_gram410_run0 :=
  box19941_22_gram410_run0_eq

def box19941_22_gram410 : Tree 12 := .close 15 0xb031b360b160b6306130632063b260b26032b671b72132b0b683b083b253
private theorem box19941_22_gram410_checked : box19941_22_gram410.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram406_right = true :=
  Tree.checkToFrom_close_eq box19941_22_gram410_run (by decide +kernel)

def box19941_22_gram406 : Tree 12 := .split 0 0x0 3 11 (-52912870707845) box19941_22_gram407 box19941_22_gram410
private theorem box19941_22_gram406_checked : box19941_22_gram406.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram405_left = true :=
  Tree.checkToFrom_split_eq box19941_22_gram406_run box19941_22_gram406_left_eq box19941_22_gram406_right_eq box19941_22_gram407_checked box19941_22_gram410_checked

private def box19941_22_gram411_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram405_right.bind (run row19941Orientation.signs 2 0xb98484b0))).map Grid.toRows)
private def box19941_22_gram411_run0 : Option (Grid 12) := box19941_22_gram411_run0Rows.map Grid.ofRows
private theorem box19941_22_gram411_run0_eq : (box19941_22_gram405_right.bind (run row19941Orientation.signs 2 0xb98484b0)) = box19941_22_gram411_run0 := by decide +kernel

private theorem box19941_22_gram411_run : box19941_22_gram405_right.bind (run row19941Orientation.signs 2 0xb98484b0) = box19941_22_gram411_run0 :=
  box19941_22_gram411_run0_eq

private def box19941_22_gram411_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram411_run0 0 0 3 11 (-52912870707845) false).map Grid.toRows)
private def box19941_22_gram411_left : Option (Grid 12) := box19941_22_gram411_leftRows.map Grid.ofRows
private theorem box19941_22_gram411_left_eq : splitChild? row19941Orientation.signs box19941_22_gram411_run0 0 0 3 11 (-52912870707845) false = box19941_22_gram411_left := by decide +kernel

private def box19941_22_gram411_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram411_run0 0 0 3 11 (-52912870707845) true).map Grid.toRows)
private def box19941_22_gram411_right : Option (Grid 12) := box19941_22_gram411_rightRows.map Grid.ofRows
private theorem box19941_22_gram411_right_eq : splitChild? row19941Orientation.signs box19941_22_gram411_run0 0 0 3 11 (-52912870707845) true = box19941_22_gram411_right := by decide +kernel

private def box19941_22_gram412_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram411_left.bind (run row19941Orientation.signs 5 0x84b0408174ba81b3b731))).map Grid.toRows)
private def box19941_22_gram412_run0 : Option (Grid 12) := box19941_22_gram412_run0Rows.map Grid.ofRows
private theorem box19941_22_gram412_run0_eq : (box19941_22_gram411_left.bind (run row19941Orientation.signs 5 0x84b0408174ba81b3b731)) = box19941_22_gram412_run0 := by decide +kernel

private theorem box19941_22_gram412_run : box19941_22_gram411_left.bind (run row19941Orientation.signs 5 0x84b0408174ba81b3b731) = box19941_22_gram412_run0 :=
  box19941_22_gram412_run0_eq

private def box19941_22_gram412_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram412_run0 0 0 4 11 (185218842860347) false).map Grid.toRows)
private def box19941_22_gram412_left : Option (Grid 12) := box19941_22_gram412_leftRows.map Grid.ofRows
private theorem box19941_22_gram412_left_eq : splitChild? row19941Orientation.signs box19941_22_gram412_run0 0 0 4 11 (185218842860347) false = box19941_22_gram412_left := by decide +kernel

private def box19941_22_gram412_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram412_run0 0 0 4 11 (185218842860347) true).map Grid.toRows)
private def box19941_22_gram412_right : Option (Grid 12) := box19941_22_gram412_rightRows.map Grid.ofRows
private theorem box19941_22_gram412_right_eq : splitChild? row19941Orientation.signs box19941_22_gram412_run0 0 0 4 11 (185218842860347) true = box19941_22_gram412_right := by decide +kernel

private def box19941_22_gram413_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram412_left.bind (run row19941Orientation.signs 10 0x719497849184874174bab7a4b74174bab7a4b741))).map Grid.toRows)
private def box19941_22_gram413_run0 : Option (Grid 12) := box19941_22_gram413_run0Rows.map Grid.ofRows
private theorem box19941_22_gram413_run0_eq : (box19941_22_gram412_left.bind (run row19941Orientation.signs 10 0x719497849184874174bab7a4b74174bab7a4b741)) = box19941_22_gram413_run0 := by decide +kernel

private theorem box19941_22_gram413_run : box19941_22_gram412_left.bind (run row19941Orientation.signs 10 0x719497849184874174bab7a4b74174bab7a4b741) = box19941_22_gram413_run0 :=
  box19941_22_gram413_run0_eq

def box19941_22_gram413 : Tree 12 := .close 10 0x719497849184874174bab7a4b74174bab7a4b741
private theorem box19941_22_gram413_checked : box19941_22_gram413.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram412_left = true :=
  Tree.checkToFrom_close_eq box19941_22_gram413_run (by decide +kernel)

private def box19941_22_gram414_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram412_right.bind (run row19941Orientation.signs 1 0xb084))).map Grid.toRows)
private def box19941_22_gram414_run0 : Option (Grid 12) := box19941_22_gram414_run0Rows.map Grid.ofRows
private theorem box19941_22_gram414_run0_eq : (box19941_22_gram412_right.bind (run row19941Orientation.signs 1 0xb084)) = box19941_22_gram414_run0 := by decide +kernel

private theorem box19941_22_gram414_run : box19941_22_gram412_right.bind (run row19941Orientation.signs 1 0xb084) = box19941_22_gram414_run0 :=
  box19941_22_gram414_run0_eq

def box19941_22_gram414 : Tree 12 := .close 1 0xb084
private theorem box19941_22_gram414_checked : box19941_22_gram414.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram412_right = true :=
  Tree.checkToFrom_close_eq box19941_22_gram414_run (by decide +kernel)

def box19941_22_gram412 : Tree 12 := .split 5 0x84b0408174ba81b3b731 4 11 (185218842860347) box19941_22_gram413 box19941_22_gram414
private theorem box19941_22_gram412_checked : box19941_22_gram412.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram411_left = true :=
  Tree.checkToFrom_split_eq box19941_22_gram412_run box19941_22_gram412_left_eq box19941_22_gram412_right_eq box19941_22_gram413_checked box19941_22_gram414_checked

private def box19941_22_gram415_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram411_right.bind (run row19941Orientation.signs 7 0xb362b652653263b993b8b683b253))).map Grid.toRows)
private def box19941_22_gram415_run0 : Option (Grid 12) := box19941_22_gram415_run0Rows.map Grid.ofRows
private theorem box19941_22_gram415_run0_eq : (box19941_22_gram411_right.bind (run row19941Orientation.signs 7 0xb362b652653263b993b8b683b253)) = box19941_22_gram415_run0 := by decide +kernel

private theorem box19941_22_gram415_run : box19941_22_gram411_right.bind (run row19941Orientation.signs 7 0xb362b652653263b993b8b683b253) = box19941_22_gram415_run0 :=
  box19941_22_gram415_run0_eq

def box19941_22_gram415 : Tree 12 := .close 7 0xb362b652653263b993b8b683b253
private theorem box19941_22_gram415_checked : box19941_22_gram415.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram411_right = true :=
  Tree.checkToFrom_close_eq box19941_22_gram415_run (by decide +kernel)

def box19941_22_gram411 : Tree 12 := .split 2 0xb98484b0 3 11 (-52912870707845) box19941_22_gram412 box19941_22_gram415
private theorem box19941_22_gram411_checked : box19941_22_gram411.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram405_right = true :=
  Tree.checkToFrom_split_eq box19941_22_gram411_run box19941_22_gram411_left_eq box19941_22_gram411_right_eq box19941_22_gram412_checked box19941_22_gram415_checked

def box19941_22_gram405 : Tree 12 := .split 1 0xb051 4 11 (162401289652454) box19941_22_gram406 box19941_22_gram411
private theorem box19941_22_gram405_checked : box19941_22_gram405.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram404_left = true :=
  Tree.checkToFrom_split_eq box19941_22_gram405_run box19941_22_gram405_left_eq box19941_22_gram405_right_eq box19941_22_gram406_checked box19941_22_gram411_checked

private def box19941_22_gram416_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram404_right.bind (run row19941Orientation.signs 15 0xb031b386b6326381b652615265326381618361526532638181b3b253b351))).map Grid.toRows)
private def box19941_22_gram416_run0 : Option (Grid 12) := box19941_22_gram416_run0Rows.map Grid.ofRows
private theorem box19941_22_gram416_run0_eq : (box19941_22_gram404_right.bind (run row19941Orientation.signs 15 0xb031b386b6326381b652615265326381618361526532638181b3b253b351)) = box19941_22_gram416_run0 := by decide +kernel

private theorem box19941_22_gram416_run : box19941_22_gram404_right.bind (run row19941Orientation.signs 15 0xb031b386b6326381b652615265326381618361526532638181b3b253b351) = box19941_22_gram416_run0 :=
  box19941_22_gram416_run0_eq

def box19941_22_gram416 : Tree 12 := .close 15 0xb031b386b6326381b652615265326381618361526532638181b3b253b351
private theorem box19941_22_gram416_checked : box19941_22_gram416.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram404_right = true :=
  Tree.checkToFrom_close_eq box19941_22_gram416_run (by decide +kernel)

def box19941_22_gram404 : Tree 12 := .split 1 0xb083 1 11 (162401289652454) box19941_22_gram405 box19941_22_gram416
private theorem box19941_22_gram404_checked : box19941_22_gram404.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram396_right = true :=
  Tree.checkToFrom_split_eq box19941_22_gram404_run box19941_22_gram404_left_eq box19941_22_gram404_right_eq box19941_22_gram405_checked box19941_22_gram416_checked

def box19941_22_gram396 : Tree 12 := .split 0 0x0 3 11 (-80329771010591) box19941_22_gram397 box19941_22_gram404
theorem box19941_22_gram396_checked : box19941_22_gram396.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram362_right = true :=
  Tree.checkToFrom_split_eq box19941_22_gram396_run box19941_22_gram396_left_eq box19941_22_gram396_right_eq box19941_22_gram397_checked box19941_22_gram404_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
