module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box21.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box21.Bounds

/-! # Gram checks for row 19941 on coherence interval 21

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box19941_21_gram376_run : box19941_21_gram342_right.bind (run row19941Orientation.signs 0 0x0) = box19941_21_gram342_right :=
  run_from_zero row19941Orientation.signs 0 box19941_21_gram342_right

private def box19941_21_gram376_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram342_right 0 0 3 11 (-80395408221482) false).map Grid.toRows)
private def box19941_21_gram376_left : Option (Grid 12) := box19941_21_gram376_leftRows.map Grid.ofRows
private theorem box19941_21_gram376_left_eq : splitChild? row19941Orientation.signs box19941_21_gram342_right 0 0 3 11 (-80395408221482) false = box19941_21_gram376_left := by decide +kernel

private def box19941_21_gram376_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram342_right 0 0 3 11 (-80395408221482) true).map Grid.toRows)
private def box19941_21_gram376_right : Option (Grid 12) := box19941_21_gram376_rightRows.map Grid.ofRows
private theorem box19941_21_gram376_right_eq : splitChild? row19941Orientation.signs box19941_21_gram342_right 0 0 3 11 (-80395408221482) true = box19941_21_gram376_right := by decide +kernel

private def box19941_21_gram377_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram376_left.bind (run row19941Orientation.signs 5 0xb73174ba81b3b153b731))).map Grid.toRows)
private def box19941_21_gram377_run0 : Option (Grid 12) := box19941_21_gram377_run0Rows.map Grid.ofRows
private theorem box19941_21_gram377_run0_eq : (box19941_21_gram376_left.bind (run row19941Orientation.signs 5 0xb73174ba81b3b153b731)) = box19941_21_gram377_run0 := by decide +kernel

private theorem box19941_21_gram377_run : box19941_21_gram376_left.bind (run row19941Orientation.signs 5 0xb73174ba81b3b153b731) = box19941_21_gram377_run0 :=
  box19941_21_gram377_run0_eq

private def box19941_21_gram377_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram377_run0 0 0 4 11 (162126409134170) false).map Grid.toRows)
private def box19941_21_gram377_left : Option (Grid 12) := box19941_21_gram377_leftRows.map Grid.ofRows
private theorem box19941_21_gram377_left_eq : splitChild? row19941Orientation.signs box19941_21_gram377_run0 0 0 4 11 (162126409134170) false = box19941_21_gram377_left := by decide +kernel

private def box19941_21_gram377_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram377_run0 0 0 4 11 (162126409134170) true).map Grid.toRows)
private def box19941_21_gram377_right : Option (Grid 12) := box19941_21_gram377_rightRows.map Grid.ofRows
private theorem box19941_21_gram377_right_eq : splitChild? row19941Orientation.signs box19941_21_gram377_run0 0 0 4 11 (162126409134170) true = box19941_21_gram377_right := by decide +kernel

private theorem box19941_21_gram378_run : box19941_21_gram377_left.bind (run row19941Orientation.signs 0 0x0) = box19941_21_gram377_left :=
  run_from_zero row19941Orientation.signs 0 box19941_21_gram377_left

private def box19941_21_gram378_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram377_left 0 0 1 11 (149205323384705) false).map Grid.toRows)
private def box19941_21_gram378_left : Option (Grid 12) := box19941_21_gram378_leftRows.map Grid.ofRows
private theorem box19941_21_gram378_left_eq : splitChild? row19941Orientation.signs box19941_21_gram377_left 0 0 1 11 (149205323384705) false = box19941_21_gram378_left := by decide +kernel

private def box19941_21_gram378_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram377_left 0 0 1 11 (149205323384705) true).map Grid.toRows)
private def box19941_21_gram378_right : Option (Grid 12) := box19941_21_gram378_rightRows.map Grid.ofRows
private theorem box19941_21_gram378_right_eq : splitChild? row19941Orientation.signs box19941_21_gram377_left 0 0 1 11 (149205323384705) true = box19941_21_gram378_right := by decide +kernel

private def box19941_21_gram379_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram378_left.bind (run row19941Orientation.signs 20 0x74ba64a78794b9748471b741874174bab74174bab74184b074bab74174ba43b1b251b051b731b031))).map Grid.toRows)
private def box19941_21_gram379_run0 : Option (Grid 12) := box19941_21_gram379_run0Rows.map Grid.ofRows
private theorem box19941_21_gram379_run0_eq : (box19941_21_gram378_left.bind (run row19941Orientation.signs 20 0x74ba64a78794b9748471b741874174bab74174bab74184b074bab74174ba43b1b251b051b731b031)) = box19941_21_gram379_run0 := by decide +kernel

private theorem box19941_21_gram379_run : box19941_21_gram378_left.bind (run row19941Orientation.signs 20 0x74ba64a78794b9748471b741874174bab74174bab74184b074bab74174ba43b1b251b051b731b031) = box19941_21_gram379_run0 :=
  box19941_21_gram379_run0_eq

private def box19941_21_gram379_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram379_run0 0 0 3 11 (-108093589025350) false).map Grid.toRows)
private def box19941_21_gram379_left : Option (Grid 12) := box19941_21_gram379_leftRows.map Grid.ofRows
private theorem box19941_21_gram379_left_eq : splitChild? row19941Orientation.signs box19941_21_gram379_run0 0 0 3 11 (-108093589025350) false = box19941_21_gram379_left := by decide +kernel

private def box19941_21_gram379_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram379_run0 0 0 3 11 (-108093589025350) true).map Grid.toRows)
private def box19941_21_gram379_right : Option (Grid 12) := box19941_21_gram379_rightRows.map Grid.ofRows
private theorem box19941_21_gram379_right_eq : splitChild? row19941Orientation.signs box19941_21_gram379_run0 0 0 3 11 (-108093589025350) true = box19941_21_gram379_right := by decide +kernel

private def box19941_21_gram380_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram379_left.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_21_gram380_run0 : Option (Grid 12) := box19941_21_gram380_run0Rows.map Grid.ofRows
private theorem box19941_21_gram380_run0_eq : (box19941_21_gram379_left.bind (run row19941Orientation.signs 1 0xb031)) = box19941_21_gram380_run0 := by decide +kernel

private theorem box19941_21_gram380_run : box19941_21_gram379_left.bind (run row19941Orientation.signs 1 0xb031) = box19941_21_gram380_run0 :=
  box19941_21_gram380_run0_eq

def box19941_21_gram380 : Tree 12 := .close 1 0xb031
private theorem box19941_21_gram380_checked : box19941_21_gram380.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram379_left = true :=
  Tree.checkToFrom_close_eq box19941_21_gram380_run (by decide +kernel)

private def box19941_21_gram381_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram379_right.bind (run row19941Orientation.signs 32 0x972172907190974072407230713021303210429621967094618491749074906261526052653286918491639160819761926192314031502184b064802130321021966184917480736152653292b1869184916391439193719731403184b064808794618491748073615265328691849163914391973184b0648086a787946194a6749174978380738471874184b087949184a8b3b073807370818471874184b093b8a3b781b3b253b031))).map Grid.toRows)
private def box19941_21_gram381_run0 : Option (Grid 12) := box19941_21_gram381_run0Rows.map Grid.ofRows
private theorem box19941_21_gram381_run0_eq : (box19941_21_gram379_right.bind (run row19941Orientation.signs 32 0x972172907190974072407230713021303210429621967094618491749074906261526052653286918491639160819761926192314031502184b064802130321021966184917480736152653292b1869184916391439193719731403184b064808794618491748073615265328691849163914391973184b0648086a787946194a6749174978380738471874184b087949184a8b3b073807370818471874184b093b8a3b781b3b253b031)) = box19941_21_gram381_run0 := by decide +kernel

private def box19941_21_gram381_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram381_run0.bind (run row19941Orientation.signs 32 0x972172907190974072407230713021303210429621967094618491749074906261526052653286918491639160819761926192314031502184b064802130321021966184917480736152653292b1869184916391439193719731403184b0648087946184917480736152))).map Grid.toRows)
private def box19941_21_gram381_run32 : Option (Grid 12) := box19941_21_gram381_run32Rows.map Grid.ofRows
private theorem box19941_21_gram381_run32_eq : (box19941_21_gram381_run0.bind (run row19941Orientation.signs 32 0x972172907190974072407230713021303210429621967094618491749074906261526052653286918491639160819761926192314031502184b064802130321021966184917480736152653292b1869184916391439193719731403184b0648087946184917480736152)) = box19941_21_gram381_run32 := by decide +kernel

private def box19941_21_gram381_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram381_run32.bind (run row19941Orientation.signs 21 0x972172907190974072407230713021303210429621967094618491749074906261526052653286918491))).map Grid.toRows)
private def box19941_21_gram381_run64 : Option (Grid 12) := box19941_21_gram381_run64Rows.map Grid.ofRows
private theorem box19941_21_gram381_run64_eq : (box19941_21_gram381_run32.bind (run row19941Orientation.signs 21 0x972172907190974072407230713021303210429621967094618491749074906261526052653286918491)) = box19941_21_gram381_run64 := by decide +kernel

private theorem box19941_21_gram381_run : box19941_21_gram379_right.bind (run row19941Orientation.signs 85 0x972172907190974072407230713021303210429621967094618491749074906261526052653286918491639160819761926192314031502184b064802130321021966184917480736152653292b1869184916391439193719731403184b064808794618491748073615265328691849163914391973184b0648086a787946194a6749174978380738471874184b087949184a8b3b073807370818471874184b093b8a3b781b3b253b031) = box19941_21_gram381_run64 :=
  run_from_eq row19941Orientation.signs 32 53 0x972172907190974072407230713021303210429621967094618491749074906261526052653286918491639160819761926192314031502184b064802130321021966184917480736152653292b1869184916391439193719731403184b064808794618491748073615265328691849163914391973184b0648086a787946194a6749174978380738471874184b087949184a8b3b073807370818471874184b093b8a3b781b3b253b031 box19941_21_gram381_run0_eq (run_from_eq row19941Orientation.signs 32 21 0x972172907190974072407230713021303210429621967094618491749074906261526052653286918491639160819761926192314031502184b064802130321021966184917480736152653292b1869184916391439193719731403184b0648087946184917480736152 box19941_21_gram381_run32_eq (box19941_21_gram381_run64_eq))

def box19941_21_gram381 : Tree 12 := .close 85 0x972172907190974072407230713021303210429621967094618491749074906261526052653286918491639160819761926192314031502184b064802130321021966184917480736152653292b1869184916391439193719731403184b064808794618491748073615265328691849163914391973184b0648086a787946194a6749174978380738471874184b087949184a8b3b073807370818471874184b093b8a3b781b3b253b031
private theorem box19941_21_gram381_checked : box19941_21_gram381.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram379_right = true :=
  Tree.checkToFrom_close_eq box19941_21_gram381_run (by decide +kernel)

def box19941_21_gram379 : Tree 12 := .split 20 0x74ba64a78794b9748471b741874174bab74174bab74184b074bab74174ba43b1b251b051b731b031 3 11 (-108093589025350) box19941_21_gram380 box19941_21_gram381
private theorem box19941_21_gram379_checked : box19941_21_gram379.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram378_left = true :=
  Tree.checkToFrom_split_eq box19941_21_gram379_run box19941_21_gram379_left_eq box19941_21_gram379_right_eq box19941_21_gram380_checked box19941_21_gram381_checked

private def box19941_21_gram382_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram378_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_21_gram382_run0 : Option (Grid 12) := box19941_21_gram382_run0Rows.map Grid.ofRows
private theorem box19941_21_gram382_run0_eq : (box19941_21_gram378_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_21_gram382_run0 := by decide +kernel

private theorem box19941_21_gram382_run : box19941_21_gram378_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_21_gram382_run0 :=
  box19941_21_gram382_run0_eq

def box19941_21_gram382 : Tree 12 := .close 1 0xb031
private theorem box19941_21_gram382_checked : box19941_21_gram382.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram378_right = true :=
  Tree.checkToFrom_close_eq box19941_21_gram382_run (by decide +kernel)

def box19941_21_gram378 : Tree 12 := .split 0 0x0 1 11 (149205323384705) box19941_21_gram379 box19941_21_gram382
private theorem box19941_21_gram378_checked : box19941_21_gram378.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram377_left = true :=
  Tree.checkToFrom_split_eq box19941_21_gram378_run box19941_21_gram378_left_eq box19941_21_gram378_right_eq box19941_21_gram379_checked box19941_21_gram382_checked

private def box19941_21_gram383_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram377_right.bind (run row19941Orientation.signs 8 0xb974b783874174ba84b974b9b7a4b974))).map Grid.toRows)
private def box19941_21_gram383_run0 : Option (Grid 12) := box19941_21_gram383_run0Rows.map Grid.ofRows
private theorem box19941_21_gram383_run0_eq : (box19941_21_gram377_right.bind (run row19941Orientation.signs 8 0xb974b783874174ba84b974b9b7a4b974)) = box19941_21_gram383_run0 := by decide +kernel

private theorem box19941_21_gram383_run : box19941_21_gram377_right.bind (run row19941Orientation.signs 8 0xb974b783874174ba84b974b9b7a4b974) = box19941_21_gram383_run0 :=
  box19941_21_gram383_run0_eq

def box19941_21_gram383 : Tree 12 := .close 8 0xb974b783874174ba84b974b9b7a4b974
private theorem box19941_21_gram383_checked : box19941_21_gram383.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram377_right = true :=
  Tree.checkToFrom_close_eq box19941_21_gram383_run (by decide +kernel)

def box19941_21_gram377 : Tree 12 := .split 5 0xb73174ba81b3b153b731 4 11 (162126409134170) box19941_21_gram378 box19941_21_gram383
private theorem box19941_21_gram377_checked : box19941_21_gram377.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram376_left = true :=
  Tree.checkToFrom_split_eq box19941_21_gram377_run box19941_21_gram377_left_eq box19941_21_gram377_right_eq box19941_21_gram378_checked box19941_21_gram383_checked

private def box19941_21_gram384_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram376_right.bind (run row19941Orientation.signs 2 0xb083b253))).map Grid.toRows)
private def box19941_21_gram384_run0 : Option (Grid 12) := box19941_21_gram384_run0Rows.map Grid.ofRows
private theorem box19941_21_gram384_run0_eq : (box19941_21_gram376_right.bind (run row19941Orientation.signs 2 0xb083b253)) = box19941_21_gram384_run0 := by decide +kernel

private theorem box19941_21_gram384_run : box19941_21_gram376_right.bind (run row19941Orientation.signs 2 0xb083b253) = box19941_21_gram384_run0 :=
  box19941_21_gram384_run0_eq

private def box19941_21_gram384_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram384_run0 0 0 1 11 (162126409134170) false).map Grid.toRows)
private def box19941_21_gram384_left : Option (Grid 12) := box19941_21_gram384_leftRows.map Grid.ofRows
private theorem box19941_21_gram384_left_eq : splitChild? row19941Orientation.signs box19941_21_gram384_run0 0 0 1 11 (162126409134170) false = box19941_21_gram384_left := by decide +kernel

private def box19941_21_gram384_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram384_run0 0 0 1 11 (162126409134170) true).map Grid.toRows)
private def box19941_21_gram384_right : Option (Grid 12) := box19941_21_gram384_rightRows.map Grid.ofRows
private theorem box19941_21_gram384_right_eq : splitChild? row19941Orientation.signs box19941_21_gram384_run0 0 0 1 11 (162126409134170) true = box19941_21_gram384_right := by decide +kernel

private def box19941_21_gram385_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram384_left.bind (run row19941Orientation.signs 4 0x708181b0b051b721))).map Grid.toRows)
private def box19941_21_gram385_run0 : Option (Grid 12) := box19941_21_gram385_run0Rows.map Grid.ofRows
private theorem box19941_21_gram385_run0_eq : (box19941_21_gram384_left.bind (run row19941Orientation.signs 4 0x708181b0b051b721)) = box19941_21_gram385_run0 := by decide +kernel

private theorem box19941_21_gram385_run : box19941_21_gram384_left.bind (run row19941Orientation.signs 4 0x708181b0b051b721) = box19941_21_gram385_run0 :=
  box19941_21_gram385_run0_eq

private def box19941_21_gram385_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram385_run0 0 0 4 11 (162126409134170) false).map Grid.toRows)
private def box19941_21_gram385_left : Option (Grid 12) := box19941_21_gram385_leftRows.map Grid.ofRows
private theorem box19941_21_gram385_left_eq : splitChild? row19941Orientation.signs box19941_21_gram385_run0 0 0 4 11 (162126409134170) false = box19941_21_gram385_left := by decide +kernel

private def box19941_21_gram385_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram385_run0 0 0 4 11 (162126409134170) true).map Grid.toRows)
private def box19941_21_gram385_right : Option (Grid 12) := box19941_21_gram385_rightRows.map Grid.ofRows
private theorem box19941_21_gram385_right_eq : splitChild? row19941Orientation.signs box19941_21_gram385_run0 0 0 4 11 (162126409134170) true = box19941_21_gram385_right := by decide +kernel

private theorem box19941_21_gram386_run : box19941_21_gram385_left.bind (run row19941Orientation.signs 0 0x0) = box19941_21_gram385_left :=
  run_from_zero row19941Orientation.signs 0 box19941_21_gram385_left

private def box19941_21_gram386_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram385_left 0 0 3 11 (-52673005206921) false).map Grid.toRows)
private def box19941_21_gram386_left : Option (Grid 12) := box19941_21_gram386_leftRows.map Grid.ofRows
private theorem box19941_21_gram386_left_eq : splitChild? row19941Orientation.signs box19941_21_gram385_left 0 0 3 11 (-52673005206921) false = box19941_21_gram386_left := by decide +kernel

private def box19941_21_gram386_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram385_left 0 0 3 11 (-52673005206921) true).map Grid.toRows)
private def box19941_21_gram386_right : Option (Grid 12) := box19941_21_gram386_rightRows.map Grid.ofRows
private theorem box19941_21_gram386_right_eq : splitChild? row19941Orientation.signs box19941_21_gram385_left 0 0 3 11 (-52673005206921) true = box19941_21_gram386_right := by decide +kernel

private def box19941_21_gram387_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram386_left.bind (run row19941Orientation.signs 2 0xa2b5b253))).map Grid.toRows)
private def box19941_21_gram387_run0 : Option (Grid 12) := box19941_21_gram387_run0Rows.map Grid.ofRows
private theorem box19941_21_gram387_run0_eq : (box19941_21_gram386_left.bind (run row19941Orientation.signs 2 0xa2b5b253)) = box19941_21_gram387_run0 := by decide +kernel

private theorem box19941_21_gram387_run : box19941_21_gram386_left.bind (run row19941Orientation.signs 2 0xa2b5b253) = box19941_21_gram387_run0 :=
  box19941_21_gram387_run0_eq

private def box19941_21_gram387_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram387_run0 0 0 1 11 (139263774643868) false).map Grid.toRows)
private def box19941_21_gram387_left : Option (Grid 12) := box19941_21_gram387_leftRows.map Grid.ofRows
private theorem box19941_21_gram387_left_eq : splitChild? row19941Orientation.signs box19941_21_gram387_run0 0 0 1 11 (139263774643868) false = box19941_21_gram387_left := by decide +kernel

private def box19941_21_gram387_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram387_run0 0 0 1 11 (139263774643868) true).map Grid.toRows)
private def box19941_21_gram387_right : Option (Grid 12) := box19941_21_gram387_rightRows.map Grid.ofRows
private theorem box19941_21_gram387_right_eq : splitChild? row19941Orientation.signs box19941_21_gram387_run0 0 0 1 11 (139263774643868) true = box19941_21_gram387_right := by decide +kernel

private def box19941_21_gram388_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram387_left.bind (run row19941Orientation.signs 32 0xa276a6b3a2b372535362b63265326391b2917291973121306120321021b993b8a3b7b6a7b974a674917492b39783b74174ba93b8b97487b3b74174bab74174bab74174bab731))).map Grid.toRows)
private def box19941_21_gram388_run0 : Option (Grid 12) := box19941_21_gram388_run0Rows.map Grid.ofRows
private theorem box19941_21_gram388_run0_eq : (box19941_21_gram387_left.bind (run row19941Orientation.signs 32 0xa276a6b3a2b372535362b63265326391b2917291973121306120321021b993b8a3b7b6a7b974a674917492b39783b74174ba93b8b97487b3b74174bab74174bab74174bab731)) = box19941_21_gram388_run0 := by decide +kernel

private def box19941_21_gram388_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram388_run0.bind (run row19941Orientation.signs 3 0xa276a6b3a2b3))).map Grid.toRows)
private def box19941_21_gram388_run32 : Option (Grid 12) := box19941_21_gram388_run32Rows.map Grid.ofRows
private theorem box19941_21_gram388_run32_eq : (box19941_21_gram388_run0.bind (run row19941Orientation.signs 3 0xa276a6b3a2b3)) = box19941_21_gram388_run32 := by decide +kernel

private theorem box19941_21_gram388_run : box19941_21_gram387_left.bind (run row19941Orientation.signs 35 0xa276a6b3a2b372535362b63265326391b2917291973121306120321021b993b8a3b7b6a7b974a674917492b39783b74174ba93b8b97487b3b74174bab74174bab74174bab731) = box19941_21_gram388_run32 :=
  run_from_eq row19941Orientation.signs 32 3 0xa276a6b3a2b372535362b63265326391b2917291973121306120321021b993b8a3b7b6a7b974a674917492b39783b74174ba93b8b97487b3b74174bab74174bab74174bab731 box19941_21_gram388_run0_eq (box19941_21_gram388_run32_eq)

def box19941_21_gram388 : Tree 12 := .close 35 0xa276a6b3a2b372535362b63265326391b2917291973121306120321021b993b8a3b7b6a7b974a674917492b39783b74174ba93b8b97487b3b74174bab74174bab74174bab731
private theorem box19941_21_gram388_checked : box19941_21_gram388.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram387_left = true :=
  Tree.checkToFrom_close_eq box19941_21_gram388_run (by decide +kernel)

private def box19941_21_gram389_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram387_right.bind (run row19941Orientation.signs 32 0xa276a675a6b3a2b3b263b632753265326391729192b0974072307130a3b7b6a7729670949174907492b3a65390b29062615265326391b981b08193719271b7419041973174ba93b8b9749174a5b39783b741874174ba93b8a3b79184b974a5b18471b74184b074baa1b481b3b081b051b73181b0))).map Grid.toRows)
private def box19941_21_gram389_run0 : Option (Grid 12) := box19941_21_gram389_run0Rows.map Grid.ofRows
private theorem box19941_21_gram389_run0_eq : (box19941_21_gram387_right.bind (run row19941Orientation.signs 32 0xa276a675a6b3a2b3b263b632753265326391729192b0974072307130a3b7b6a7729670949174907492b3a65390b29062615265326391b981b08193719271b7419041973174ba93b8b9749174a5b39783b741874174ba93b8a3b79184b974a5b18471b74184b074baa1b481b3b081b051b73181b0)) = box19941_21_gram389_run0 := by decide +kernel

private def box19941_21_gram389_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram389_run0.bind (run row19941Orientation.signs 26 0xa276a675a6b3a2b3b263b632753265326391729192b0974072307130a3b7b6a7729670949174907492b3a65390b2906261526532))).map Grid.toRows)
private def box19941_21_gram389_run32 : Option (Grid 12) := box19941_21_gram389_run32Rows.map Grid.ofRows
private theorem box19941_21_gram389_run32_eq : (box19941_21_gram389_run0.bind (run row19941Orientation.signs 26 0xa276a675a6b3a2b3b263b632753265326391729192b0974072307130a3b7b6a7729670949174907492b3a65390b2906261526532)) = box19941_21_gram389_run32 := by decide +kernel

private theorem box19941_21_gram389_run : box19941_21_gram387_right.bind (run row19941Orientation.signs 58 0xa276a675a6b3a2b3b263b632753265326391729192b0974072307130a3b7b6a7729670949174907492b3a65390b29062615265326391b981b08193719271b7419041973174ba93b8b9749174a5b39783b741874174ba93b8a3b79184b974a5b18471b74184b074baa1b481b3b081b051b73181b0) = box19941_21_gram389_run32 :=
  run_from_eq row19941Orientation.signs 32 26 0xa276a675a6b3a2b3b263b632753265326391729192b0974072307130a3b7b6a7729670949174907492b3a65390b29062615265326391b981b08193719271b7419041973174ba93b8b9749174a5b39783b741874174ba93b8a3b79184b974a5b18471b74184b074baa1b481b3b081b051b73181b0 box19941_21_gram389_run0_eq (box19941_21_gram389_run32_eq)

def box19941_21_gram389 : Tree 12 := .close 58 0xa276a675a6b3a2b3b263b632753265326391729192b0974072307130a3b7b6a7729670949174907492b3a65390b29062615265326391b981b08193719271b7419041973174ba93b8b9749174a5b39783b741874174ba93b8a3b79184b974a5b18471b74184b074baa1b481b3b081b051b73181b0
private theorem box19941_21_gram389_checked : box19941_21_gram389.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram387_right = true :=
  Tree.checkToFrom_close_eq box19941_21_gram389_run (by decide +kernel)

def box19941_21_gram387 : Tree 12 := .split 2 0xa2b5b253 1 11 (139263774643868) box19941_21_gram388 box19941_21_gram389
private theorem box19941_21_gram387_checked : box19941_21_gram387.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram386_left = true :=
  Tree.checkToFrom_split_eq box19941_21_gram387_run box19941_21_gram387_left_eq box19941_21_gram387_right_eq box19941_21_gram388_checked box19941_21_gram389_checked

private def box19941_21_gram390_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram386_right.bind (run row19941Orientation.signs 9 0x632063b260b2b67132b0b730b683b083b253))).map Grid.toRows)
private def box19941_21_gram390_run0 : Option (Grid 12) := box19941_21_gram390_run0Rows.map Grid.ofRows
private theorem box19941_21_gram390_run0_eq : (box19941_21_gram386_right.bind (run row19941Orientation.signs 9 0x632063b260b2b67132b0b730b683b083b253)) = box19941_21_gram390_run0 := by decide +kernel

private theorem box19941_21_gram390_run : box19941_21_gram386_right.bind (run row19941Orientation.signs 9 0x632063b260b2b67132b0b730b683b083b253) = box19941_21_gram390_run0 :=
  box19941_21_gram390_run0_eq

def box19941_21_gram390 : Tree 12 := .close 9 0x632063b260b2b67132b0b730b683b083b253
private theorem box19941_21_gram390_checked : box19941_21_gram390.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram386_right = true :=
  Tree.checkToFrom_close_eq box19941_21_gram390_run (by decide +kernel)

def box19941_21_gram386 : Tree 12 := .split 0 0x0 3 11 (-52673005206921) box19941_21_gram387 box19941_21_gram390
private theorem box19941_21_gram386_checked : box19941_21_gram386.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram385_left = true :=
  Tree.checkToFrom_split_eq box19941_21_gram386_run box19941_21_gram386_left_eq box19941_21_gram386_right_eq box19941_21_gram387_checked box19941_21_gram390_checked

private def box19941_21_gram391_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram385_right.bind (run row19941Orientation.signs 2 0xb98484b0))).map Grid.toRows)
private def box19941_21_gram391_run0 : Option (Grid 12) := box19941_21_gram391_run0Rows.map Grid.ofRows
private theorem box19941_21_gram391_run0_eq : (box19941_21_gram385_right.bind (run row19941Orientation.signs 2 0xb98484b0)) = box19941_21_gram391_run0 := by decide +kernel

private theorem box19941_21_gram391_run : box19941_21_gram385_right.bind (run row19941Orientation.signs 2 0xb98484b0) = box19941_21_gram391_run0 :=
  box19941_21_gram391_run0_eq

private def box19941_21_gram391_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram391_run0 0 0 3 11 (-52673005206921) false).map Grid.toRows)
private def box19941_21_gram391_left : Option (Grid 12) := box19941_21_gram391_leftRows.map Grid.ofRows
private theorem box19941_21_gram391_left_eq : splitChild? row19941Orientation.signs box19941_21_gram391_run0 0 0 3 11 (-52673005206921) false = box19941_21_gram391_left := by decide +kernel

private def box19941_21_gram391_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram391_run0 0 0 3 11 (-52673005206921) true).map Grid.toRows)
private def box19941_21_gram391_right : Option (Grid 12) := box19941_21_gram391_rightRows.map Grid.ofRows
private theorem box19941_21_gram391_right_eq : splitChild? row19941Orientation.signs box19941_21_gram391_run0 0 0 3 11 (-52673005206921) true = box19941_21_gram391_right := by decide +kernel

private def box19941_21_gram392_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram391_left.bind (run row19941Orientation.signs 5 0x84b0408174ba81b3b731))).map Grid.toRows)
private def box19941_21_gram392_run0 : Option (Grid 12) := box19941_21_gram392_run0Rows.map Grid.ofRows
private theorem box19941_21_gram392_run0_eq : (box19941_21_gram391_left.bind (run row19941Orientation.signs 5 0x84b0408174ba81b3b731)) = box19941_21_gram392_run0 := by decide +kernel

private theorem box19941_21_gram392_run : box19941_21_gram391_left.bind (run row19941Orientation.signs 5 0x84b0408174ba81b3b731) = box19941_21_gram392_run0 :=
  box19941_21_gram392_run0_eq

private def box19941_21_gram392_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram392_run0 0 0 4 11 (184989043624472) false).map Grid.toRows)
private def box19941_21_gram392_left : Option (Grid 12) := box19941_21_gram392_leftRows.map Grid.ofRows
private theorem box19941_21_gram392_left_eq : splitChild? row19941Orientation.signs box19941_21_gram392_run0 0 0 4 11 (184989043624472) false = box19941_21_gram392_left := by decide +kernel

private def box19941_21_gram392_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram392_run0 0 0 4 11 (184989043624472) true).map Grid.toRows)
private def box19941_21_gram392_right : Option (Grid 12) := box19941_21_gram392_rightRows.map Grid.ofRows
private theorem box19941_21_gram392_right_eq : splitChild? row19941Orientation.signs box19941_21_gram392_run0 0 0 4 11 (184989043624472) true = box19941_21_gram392_right := by decide +kernel

private def box19941_21_gram393_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram392_left.bind (run row19941Orientation.signs 11 0x71949784918481748471874174bab7a4b74174bab741))).map Grid.toRows)
private def box19941_21_gram393_run0 : Option (Grid 12) := box19941_21_gram393_run0Rows.map Grid.ofRows
private theorem box19941_21_gram393_run0_eq : (box19941_21_gram392_left.bind (run row19941Orientation.signs 11 0x71949784918481748471874174bab7a4b74174bab741)) = box19941_21_gram393_run0 := by decide +kernel

private theorem box19941_21_gram393_run : box19941_21_gram392_left.bind (run row19941Orientation.signs 11 0x71949784918481748471874174bab7a4b74174bab741) = box19941_21_gram393_run0 :=
  box19941_21_gram393_run0_eq

def box19941_21_gram393 : Tree 12 := .close 11 0x71949784918481748471874174bab7a4b74174bab741
private theorem box19941_21_gram393_checked : box19941_21_gram393.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram392_left = true :=
  Tree.checkToFrom_close_eq box19941_21_gram393_run (by decide +kernel)

private def box19941_21_gram394_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram392_right.bind (run row19941Orientation.signs 1 0xb084))).map Grid.toRows)
private def box19941_21_gram394_run0 : Option (Grid 12) := box19941_21_gram394_run0Rows.map Grid.ofRows
private theorem box19941_21_gram394_run0_eq : (box19941_21_gram392_right.bind (run row19941Orientation.signs 1 0xb084)) = box19941_21_gram394_run0 := by decide +kernel

private theorem box19941_21_gram394_run : box19941_21_gram392_right.bind (run row19941Orientation.signs 1 0xb084) = box19941_21_gram394_run0 :=
  box19941_21_gram394_run0_eq

def box19941_21_gram394 : Tree 12 := .close 1 0xb084
private theorem box19941_21_gram394_checked : box19941_21_gram394.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram392_right = true :=
  Tree.checkToFrom_close_eq box19941_21_gram394_run (by decide +kernel)

def box19941_21_gram392 : Tree 12 := .split 5 0x84b0408174ba81b3b731 4 11 (184989043624472) box19941_21_gram393 box19941_21_gram394
private theorem box19941_21_gram392_checked : box19941_21_gram392.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram391_left = true :=
  Tree.checkToFrom_split_eq box19941_21_gram392_run box19941_21_gram392_left_eq box19941_21_gram392_right_eq box19941_21_gram393_checked box19941_21_gram394_checked

private def box19941_21_gram395_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram391_right.bind (run row19941Orientation.signs 7 0xb362b652653263b993b8b683b253))).map Grid.toRows)
private def box19941_21_gram395_run0 : Option (Grid 12) := box19941_21_gram395_run0Rows.map Grid.ofRows
private theorem box19941_21_gram395_run0_eq : (box19941_21_gram391_right.bind (run row19941Orientation.signs 7 0xb362b652653263b993b8b683b253)) = box19941_21_gram395_run0 := by decide +kernel

private theorem box19941_21_gram395_run : box19941_21_gram391_right.bind (run row19941Orientation.signs 7 0xb362b652653263b993b8b683b253) = box19941_21_gram395_run0 :=
  box19941_21_gram395_run0_eq

def box19941_21_gram395 : Tree 12 := .close 7 0xb362b652653263b993b8b683b253
private theorem box19941_21_gram395_checked : box19941_21_gram395.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram391_right = true :=
  Tree.checkToFrom_close_eq box19941_21_gram395_run (by decide +kernel)

def box19941_21_gram391 : Tree 12 := .split 2 0xb98484b0 3 11 (-52673005206921) box19941_21_gram392 box19941_21_gram395
private theorem box19941_21_gram391_checked : box19941_21_gram391.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram385_right = true :=
  Tree.checkToFrom_split_eq box19941_21_gram391_run box19941_21_gram391_left_eq box19941_21_gram391_right_eq box19941_21_gram392_checked box19941_21_gram395_checked

def box19941_21_gram385 : Tree 12 := .split 4 0x708181b0b051b721 4 11 (162126409134170) box19941_21_gram386 box19941_21_gram391
private theorem box19941_21_gram385_checked : box19941_21_gram385.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram384_left = true :=
  Tree.checkToFrom_split_eq box19941_21_gram385_run box19941_21_gram385_left_eq box19941_21_gram385_right_eq box19941_21_gram386_checked box19941_21_gram391_checked

private def box19941_21_gram396_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram384_right.bind (run row19941Orientation.signs 18 0xb031b386b6326381b652615265326381615265326381618361526532638181b3b253b351))).map Grid.toRows)
private def box19941_21_gram396_run0 : Option (Grid 12) := box19941_21_gram396_run0Rows.map Grid.ofRows
private theorem box19941_21_gram396_run0_eq : (box19941_21_gram384_right.bind (run row19941Orientation.signs 18 0xb031b386b6326381b652615265326381615265326381618361526532638181b3b253b351)) = box19941_21_gram396_run0 := by decide +kernel

private theorem box19941_21_gram396_run : box19941_21_gram384_right.bind (run row19941Orientation.signs 18 0xb031b386b6326381b652615265326381615265326381618361526532638181b3b253b351) = box19941_21_gram396_run0 :=
  box19941_21_gram396_run0_eq

def box19941_21_gram396 : Tree 12 := .close 18 0xb031b386b6326381b652615265326381615265326381618361526532638181b3b253b351
private theorem box19941_21_gram396_checked : box19941_21_gram396.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram384_right = true :=
  Tree.checkToFrom_close_eq box19941_21_gram396_run (by decide +kernel)

def box19941_21_gram384 : Tree 12 := .split 2 0xb083b253 1 11 (162126409134170) box19941_21_gram385 box19941_21_gram396
private theorem box19941_21_gram384_checked : box19941_21_gram384.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram376_right = true :=
  Tree.checkToFrom_split_eq box19941_21_gram384_run box19941_21_gram384_left_eq box19941_21_gram384_right_eq box19941_21_gram385_checked box19941_21_gram396_checked

def box19941_21_gram376 : Tree 12 := .split 0 0x0 3 11 (-80395408221482) box19941_21_gram377 box19941_21_gram384
theorem box19941_21_gram376_checked : box19941_21_gram376.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram342_right = true :=
  Tree.checkToFrom_split_eq box19941_21_gram376_run box19941_21_gram376_left_eq box19941_21_gram376_right_eq box19941_21_gram377_checked box19941_21_gram384_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
