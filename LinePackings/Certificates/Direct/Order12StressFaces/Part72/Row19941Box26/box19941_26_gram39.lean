module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box26.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box26.Bounds

/-! # Gram checks for row 19941 on coherence interval 26

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box19941_26_gram39_run : box19941_26_gram38_left.bind (run row19941Orientation.signs 0 0x0) = box19941_26_gram38_left :=
  run_from_zero row19941Orientation.signs 0 box19941_26_gram38_left

private def box19941_26_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram38_left 0 0 3 11 (-129547090978454) false).map Grid.toRows)
private def box19941_26_gram39_left : Option (Grid 12) := box19941_26_gram39_leftRows.map Grid.ofRows
private theorem box19941_26_gram39_left_eq : splitChild? row19941Orientation.signs box19941_26_gram38_left 0 0 3 11 (-129547090978454) false = box19941_26_gram39_left := by decide +kernel

private def box19941_26_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram38_left 0 0 3 11 (-129547090978454) true).map Grid.toRows)
private def box19941_26_gram39_right : Option (Grid 12) := box19941_26_gram39_rightRows.map Grid.ofRows
private theorem box19941_26_gram39_right_eq : splitChild? row19941Orientation.signs box19941_26_gram38_left 0 0 3 11 (-129547090978454) true = box19941_26_gram39_right := by decide +kernel

private def box19941_26_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram39_left.bind (run row19941Orientation.signs 6 0xb0737083817393b887b3b731))).map Grid.toRows)
private def box19941_26_gram40_run0 : Option (Grid 12) := box19941_26_gram40_run0Rows.map Grid.ofRows
private theorem box19941_26_gram40_run0_eq : (box19941_26_gram39_left.bind (run row19941Orientation.signs 6 0xb0737083817393b887b3b731)) = box19941_26_gram40_run0 := by decide +kernel

private theorem box19941_26_gram40_run : box19941_26_gram39_left.bind (run row19941Orientation.signs 6 0xb0737083817393b887b3b731) = box19941_26_gram40_run0 :=
  box19941_26_gram40_run0_eq

private def box19941_26_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram40_run0 0 0 1 11 (39000603088564) false).map Grid.toRows)
private def box19941_26_gram40_left : Option (Grid 12) := box19941_26_gram40_leftRows.map Grid.ofRows
private theorem box19941_26_gram40_left_eq : splitChild? row19941Orientation.signs box19941_26_gram40_run0 0 0 1 11 (39000603088564) false = box19941_26_gram40_left := by decide +kernel

private def box19941_26_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram40_run0 0 0 1 11 (39000603088564) true).map Grid.toRows)
private def box19941_26_gram40_right : Option (Grid 12) := box19941_26_gram40_rightRows.map Grid.ofRows
private theorem box19941_26_gram40_right_eq : splitChild? row19941Orientation.signs box19941_26_gram40_run0 0 0 1 11 (39000603088564) true = box19941_26_gram40_right := by decide +kernel

private def box19941_26_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram40_left.bind (run row19941Orientation.signs 9 0x6571803143b061b081b3b65240b1b671b031))).map Grid.toRows)
private def box19941_26_gram41_run0 : Option (Grid 12) := box19941_26_gram41_run0Rows.map Grid.ofRows
private theorem box19941_26_gram41_run0_eq : (box19941_26_gram40_left.bind (run row19941Orientation.signs 9 0x6571803143b061b081b3b65240b1b671b031)) = box19941_26_gram41_run0 := by decide +kernel

private theorem box19941_26_gram41_run : box19941_26_gram40_left.bind (run row19941Orientation.signs 9 0x6571803143b061b081b3b65240b1b671b031) = box19941_26_gram41_run0 :=
  box19941_26_gram41_run0_eq

private def box19941_26_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram41_run0 0 0 4 11 (39000603088564) false).map Grid.toRows)
private def box19941_26_gram41_left : Option (Grid 12) := box19941_26_gram41_leftRows.map Grid.ofRows
private theorem box19941_26_gram41_left_eq : splitChild? row19941Orientation.signs box19941_26_gram41_run0 0 0 4 11 (39000603088564) false = box19941_26_gram41_left := by decide +kernel

private def box19941_26_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram41_run0 0 0 4 11 (39000603088564) true).map Grid.toRows)
private def box19941_26_gram41_right : Option (Grid 12) := box19941_26_gram41_rightRows.map Grid.ofRows
private theorem box19941_26_gram41_right_eq : splitChild? row19941Orientation.signs box19941_26_gram41_run0 0 0 4 11 (39000603088564) true = box19941_26_gram41_right := by decide +kernel

private def box19941_26_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram41_left.bind (run row19941Orientation.signs 29 0x904390626052503193b86094b943924390439062605242b15341903193b850b49184b943924354ba93b8a5b44253b94354b143b140b184b064b0))).map Grid.toRows)
private def box19941_26_gram42_run0 : Option (Grid 12) := box19941_26_gram42_run0Rows.map Grid.ofRows
private theorem box19941_26_gram42_run0_eq : (box19941_26_gram41_left.bind (run row19941Orientation.signs 29 0x904390626052503193b86094b943924390439062605242b15341903193b850b49184b943924354ba93b8a5b44253b94354b143b140b184b064b0)) = box19941_26_gram42_run0 := by decide +kernel

private theorem box19941_26_gram42_run : box19941_26_gram41_left.bind (run row19941Orientation.signs 29 0x904390626052503193b86094b943924390439062605242b15341903193b850b49184b943924354ba93b8a5b44253b94354b143b140b184b064b0) = box19941_26_gram42_run0 :=
  box19941_26_gram42_run0_eq

def box19941_26_gram42 : Tree 12 := .close 29 0x904390626052503193b86094b943924390439062605242b15341903193b850b49184b943924354ba93b8a5b44253b94354b143b140b184b064b0
private theorem box19941_26_gram42_checked : box19941_26_gram42.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram41_left = true :=
  Tree.checkToFrom_close_eq box19941_26_gram42_run (by decide +kernel)

private def box19941_26_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram41_right.bind (run row19941Orientation.signs 29 0x439093b89062b94060949243904390626032324093b89083b943924342b1b25193b8b94393b84253b943605250b4938484b354b143b184b064b0))).map Grid.toRows)
private def box19941_26_gram43_run0 : Option (Grid 12) := box19941_26_gram43_run0Rows.map Grid.ofRows
private theorem box19941_26_gram43_run0_eq : (box19941_26_gram41_right.bind (run row19941Orientation.signs 29 0x439093b89062b94060949243904390626032324093b89083b943924342b1b25193b8b94393b84253b943605250b4938484b354b143b184b064b0)) = box19941_26_gram43_run0 := by decide +kernel

private theorem box19941_26_gram43_run : box19941_26_gram41_right.bind (run row19941Orientation.signs 29 0x439093b89062b94060949243904390626032324093b89083b943924342b1b25193b8b94393b84253b943605250b4938484b354b143b184b064b0) = box19941_26_gram43_run0 :=
  box19941_26_gram43_run0_eq

def box19941_26_gram43 : Tree 12 := .close 29 0x439093b89062b94060949243904390626032324093b89083b943924342b1b25193b8b94393b84253b943605250b4938484b354b143b184b064b0
private theorem box19941_26_gram43_checked : box19941_26_gram43.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram41_right = true :=
  Tree.checkToFrom_close_eq box19941_26_gram43_run (by decide +kernel)

def box19941_26_gram41 : Tree 12 := .split 9 0x6571803143b061b081b3b65240b1b671b031 4 11 (39000603088564) box19941_26_gram42 box19941_26_gram43
private theorem box19941_26_gram41_checked : box19941_26_gram41.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram40_left = true :=
  Tree.checkToFrom_split_eq box19941_26_gram41_run box19941_26_gram41_left_eq box19941_26_gram41_right_eq box19941_26_gram42_checked box19941_26_gram43_checked

private def box19941_26_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram40_right.bind (run row19941Orientation.signs 22 0xb6715341803161b081b36052653263b143b1657181b061b0431050b4b65254b170b140b1b671b251b731b031))).map Grid.toRows)
private def box19941_26_gram44_run0 : Option (Grid 12) := box19941_26_gram44_run0Rows.map Grid.ofRows
private theorem box19941_26_gram44_run0_eq : (box19941_26_gram40_right.bind (run row19941Orientation.signs 22 0xb6715341803161b081b36052653263b143b1657181b061b0431050b4b65254b170b140b1b671b251b731b031)) = box19941_26_gram44_run0 := by decide +kernel

private theorem box19941_26_gram44_run : box19941_26_gram40_right.bind (run row19941Orientation.signs 22 0xb6715341803161b081b36052653263b143b1657181b061b0431050b4b65254b170b140b1b671b251b731b031) = box19941_26_gram44_run0 :=
  box19941_26_gram44_run0_eq

private def box19941_26_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram44_run0 0 0 4 11 (39000603088564) false).map Grid.toRows)
private def box19941_26_gram44_left : Option (Grid 12) := box19941_26_gram44_leftRows.map Grid.ofRows
private theorem box19941_26_gram44_left_eq : splitChild? row19941Orientation.signs box19941_26_gram44_run0 0 0 4 11 (39000603088564) false = box19941_26_gram44_left := by decide +kernel

private def box19941_26_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram44_run0 0 0 4 11 (39000603088564) true).map Grid.toRows)
private def box19941_26_gram44_right : Option (Grid 12) := box19941_26_gram44_rightRows.map Grid.ofRows
private theorem box19941_26_gram44_right_eq : splitChild? row19941Orientation.signs box19941_26_gram44_run0 0 0 4 11 (39000603088564) true = box19941_26_gram44_right := by decide +kernel

private def box19941_26_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram44_left.bind (run row19941Orientation.signs 32 0x9043936290626052653260b1b68043606350321093b821b5b26561b460b48694b054924350626052653264b142b160b1635161b0b680b94093b8907642b5b26561b460b48694b964976464b0b680869490846052653250b163515341904184b064b061b0743074ba50b4918454b143b140b184b0))).map Grid.toRows)
private def box19941_26_gram45_run0 : Option (Grid 12) := box19941_26_gram45_run0Rows.map Grid.ofRows
private theorem box19941_26_gram45_run0_eq : (box19941_26_gram44_left.bind (run row19941Orientation.signs 32 0x9043936290626052653260b1b68043606350321093b821b5b26561b460b48694b054924350626052653264b142b160b1635161b0b680b94093b8907642b5b26561b460b48694b964976464b0b680869490846052653250b163515341904184b064b061b0743074ba50b4918454b143b140b184b0)) = box19941_26_gram45_run0 := by decide +kernel

private def box19941_26_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram45_run0.bind (run row19941Orientation.signs 26 0x9043936290626052653260b1b68043606350321093b821b5b26561b460b48694b054924350626052653264b142b160b1635161b0))).map Grid.toRows)
private def box19941_26_gram45_run32 : Option (Grid 12) := box19941_26_gram45_run32Rows.map Grid.ofRows
private theorem box19941_26_gram45_run32_eq : (box19941_26_gram45_run0.bind (run row19941Orientation.signs 26 0x9043936290626052653260b1b68043606350321093b821b5b26561b460b48694b054924350626052653264b142b160b1635161b0)) = box19941_26_gram45_run32 := by decide +kernel

private theorem box19941_26_gram45_run : box19941_26_gram44_left.bind (run row19941Orientation.signs 58 0x9043936290626052653260b1b68043606350321093b821b5b26561b460b48694b054924350626052653264b142b160b1635161b0b680b94093b8907642b5b26561b460b48694b964976464b0b680869490846052653250b163515341904184b064b061b0743074ba50b4918454b143b140b184b0) = box19941_26_gram45_run32 :=
  run_from_eq row19941Orientation.signs 32 26 0x9043936290626052653260b1b68043606350321093b821b5b26561b460b48694b054924350626052653264b142b160b1635161b0b680b94093b8907642b5b26561b460b48694b964976464b0b680869490846052653250b163515341904184b064b061b0743074ba50b4918454b143b140b184b0 box19941_26_gram45_run0_eq (box19941_26_gram45_run32_eq)

def box19941_26_gram45 : Tree 12 := .close 58 0x9043936290626052653260b1b68043606350321093b821b5b26561b460b48694b054924350626052653264b142b160b1635161b0b680b94093b8907642b5b26561b460b48694b964976464b0b680869490846052653250b163515341904184b064b061b0743074ba50b4918454b143b140b184b0
private theorem box19941_26_gram45_checked : box19941_26_gram45.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram44_left = true :=
  Tree.checkToFrom_close_eq box19941_26_gram45_run (by decide +kernel)

private def box19941_26_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram44_right.bind (run row19941Orientation.signs 32 0x9063605390439362906250626052653260b1536163b061b0b6805360b640321093b821b5b26561b48694b964b05492435062b6526052653264b142b160b140b1b251b05161b0b68063502130321093b842b521b5b26561b48694b96450626052653264b160b1635161b0b68061b48694b652605265326351b25164b061b0b680213032102153b6526052653250b1b6716351b251534161b02130321050b48694215354b143b184b064b0))).map Grid.toRows)
private def box19941_26_gram46_run0 : Option (Grid 12) := box19941_26_gram46_run0Rows.map Grid.ofRows
private theorem box19941_26_gram46_run0_eq : (box19941_26_gram44_right.bind (run row19941Orientation.signs 32 0x9063605390439362906250626052653260b1536163b061b0b6805360b640321093b821b5b26561b48694b964b05492435062b6526052653264b142b160b140b1b251b05161b0b68063502130321093b842b521b5b26561b48694b96450626052653264b160b1635161b0b68061b48694b652605265326351b25164b061b0b680213032102153b6526052653250b1b6716351b251534161b02130321050b48694215354b143b184b064b0)) = box19941_26_gram46_run0 := by decide +kernel

private def box19941_26_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram46_run0.bind (run row19941Orientation.signs 32 0x9063605390439362906250626052653260b1536163b061b0b6805360b640321093b821b5b26561b48694b964b05492435062b6526052653264b142b160b140b1b251b05161b0b68063502130321093b842b521b5b26561b48694b96450626052653264b160b1635161b0))).map Grid.toRows)
private def box19941_26_gram46_run32 : Option (Grid 12) := box19941_26_gram46_run32Rows.map Grid.ofRows
private theorem box19941_26_gram46_run32_eq : (box19941_26_gram46_run0.bind (run row19941Orientation.signs 32 0x9063605390439362906250626052653260b1536163b061b0b6805360b640321093b821b5b26561b48694b964b05492435062b6526052653264b142b160b140b1b251b05161b0b68063502130321093b842b521b5b26561b48694b96450626052653264b160b1635161b0)) = box19941_26_gram46_run32 := by decide +kernel

private def box19941_26_gram46_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram46_run32.bind (run row19941Orientation.signs 21 0x9063605390439362906250626052653260b1536163b061b0b6805360b640321093b821b5b26561b48694))).map Grid.toRows)
private def box19941_26_gram46_run64 : Option (Grid 12) := box19941_26_gram46_run64Rows.map Grid.ofRows
private theorem box19941_26_gram46_run64_eq : (box19941_26_gram46_run32.bind (run row19941Orientation.signs 21 0x9063605390439362906250626052653260b1536163b061b0b6805360b640321093b821b5b26561b48694)) = box19941_26_gram46_run64 := by decide +kernel

private theorem box19941_26_gram46_run : box19941_26_gram44_right.bind (run row19941Orientation.signs 85 0x9063605390439362906250626052653260b1536163b061b0b6805360b640321093b821b5b26561b48694b964b05492435062b6526052653264b142b160b140b1b251b05161b0b68063502130321093b842b521b5b26561b48694b96450626052653264b160b1635161b0b68061b48694b652605265326351b25164b061b0b680213032102153b6526052653250b1b6716351b251534161b02130321050b48694215354b143b184b064b0) = box19941_26_gram46_run64 :=
  run_from_eq row19941Orientation.signs 32 53 0x9063605390439362906250626052653260b1536163b061b0b6805360b640321093b821b5b26561b48694b964b05492435062b6526052653264b142b160b140b1b251b05161b0b68063502130321093b842b521b5b26561b48694b96450626052653264b160b1635161b0b68061b48694b652605265326351b25164b061b0b680213032102153b6526052653250b1b6716351b251534161b02130321050b48694215354b143b184b064b0 box19941_26_gram46_run0_eq (run_from_eq row19941Orientation.signs 32 21 0x9063605390439362906250626052653260b1536163b061b0b6805360b640321093b821b5b26561b48694b964b05492435062b6526052653264b142b160b140b1b251b05161b0b68063502130321093b842b521b5b26561b48694b96450626052653264b160b1635161b0 box19941_26_gram46_run32_eq (box19941_26_gram46_run64_eq))

def box19941_26_gram46 : Tree 12 := .close 85 0x9063605390439362906250626052653260b1536163b061b0b6805360b640321093b821b5b26561b48694b964b05492435062b6526052653264b142b160b140b1b251b05161b0b68063502130321093b842b521b5b26561b48694b96450626052653264b160b1635161b0b68061b48694b652605265326351b25164b061b0b680213032102153b6526052653250b1b6716351b251534161b02130321050b48694215354b143b184b064b0
private theorem box19941_26_gram46_checked : box19941_26_gram46.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram44_right = true :=
  Tree.checkToFrom_close_eq box19941_26_gram46_run (by decide +kernel)

def box19941_26_gram44 : Tree 12 := .split 22 0xb6715341803161b081b36052653263b143b1657181b061b0431050b4b65254b170b140b1b671b251b731b031 4 11 (39000603088564) box19941_26_gram45 box19941_26_gram46
private theorem box19941_26_gram44_checked : box19941_26_gram44.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram40_right = true :=
  Tree.checkToFrom_split_eq box19941_26_gram44_run box19941_26_gram44_left_eq box19941_26_gram44_right_eq box19941_26_gram45_checked box19941_26_gram46_checked

def box19941_26_gram40 : Tree 12 := .split 6 0xb0737083817393b887b3b731 1 11 (39000603088564) box19941_26_gram41 box19941_26_gram44
private theorem box19941_26_gram40_checked : box19941_26_gram40.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram39_left = true :=
  Tree.checkToFrom_split_eq box19941_26_gram40_run box19941_26_gram40_left_eq box19941_26_gram40_right_eq box19941_26_gram41_checked box19941_26_gram44_checked

private def box19941_26_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram39_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_26_gram47_run0 : Option (Grid 12) := box19941_26_gram47_run0Rows.map Grid.ofRows
private theorem box19941_26_gram47_run0_eq : (box19941_26_gram39_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_26_gram47_run0 := by decide +kernel

private theorem box19941_26_gram47_run : box19941_26_gram39_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_26_gram47_run0 :=
  box19941_26_gram47_run0_eq

private def box19941_26_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram47_run0 0 0 1 11 (39000603088564) false).map Grid.toRows)
private def box19941_26_gram47_left : Option (Grid 12) := box19941_26_gram47_leftRows.map Grid.ofRows
private theorem box19941_26_gram47_left_eq : splitChild? row19941Orientation.signs box19941_26_gram47_run0 0 0 1 11 (39000603088564) false = box19941_26_gram47_left := by decide +kernel

private def box19941_26_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram47_run0 0 0 1 11 (39000603088564) true).map Grid.toRows)
private def box19941_26_gram47_right : Option (Grid 12) := box19941_26_gram47_rightRows.map Grid.ofRows
private theorem box19941_26_gram47_right_eq : splitChild? row19941Orientation.signs box19941_26_gram47_run0 0 0 1 11 (39000603088564) true = box19941_26_gram47_right := by decide +kernel

private def box19941_26_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram47_left.bind (run row19941Orientation.signs 22 0xb65242b1b67161b0b21021536052b6716571534161b050b481b34253b65254b143b140b1b671b251b731b031))).map Grid.toRows)
private def box19941_26_gram48_run0 : Option (Grid 12) := box19941_26_gram48_run0Rows.map Grid.ofRows
private theorem box19941_26_gram48_run0_eq : (box19941_26_gram47_left.bind (run row19941Orientation.signs 22 0xb65242b1b67161b0b21021536052b6716571534161b050b481b34253b65254b143b140b1b671b251b731b031)) = box19941_26_gram48_run0 := by decide +kernel

private theorem box19941_26_gram48_run : box19941_26_gram47_left.bind (run row19941Orientation.signs 22 0xb65242b1b67161b0b21021536052b6716571534161b050b481b34253b65254b143b140b1b671b251b731b031) = box19941_26_gram48_run0 :=
  box19941_26_gram48_run0_eq

private def box19941_26_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram48_run0 0 0 4 11 (39000603088564) false).map Grid.toRows)
private def box19941_26_gram48_left : Option (Grid 12) := box19941_26_gram48_leftRows.map Grid.ofRows
private theorem box19941_26_gram48_left_eq : splitChild? row19941Orientation.signs box19941_26_gram48_run0 0 0 4 11 (39000603088564) false = box19941_26_gram48_left := by decide +kernel

private def box19941_26_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram48_run0 0 0 4 11 (39000603088564) true).map Grid.toRows)
private def box19941_26_gram48_right : Option (Grid 12) := box19941_26_gram48_rightRows.map Grid.ofRows
private theorem box19941_26_gram48_right_eq : splitChild? row19941Orientation.signs box19941_26_gram48_run0 0 0 4 11 (39000603088564) true = box19941_26_gram48_right := by decide +kernel

private def box19941_26_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram48_left.bind (run row19941Orientation.signs 25 0x9043906293b86094b943924390439062605265325341903193b850b4b94392439384918484b354b163b143b142b140b164b0))).map Grid.toRows)
private def box19941_26_gram49_run0 : Option (Grid 12) := box19941_26_gram49_run0Rows.map Grid.ofRows
private theorem box19941_26_gram49_run0_eq : (box19941_26_gram48_left.bind (run row19941Orientation.signs 25 0x9043906293b86094b943924390439062605265325341903193b850b4b94392439384918484b354b163b143b142b140b164b0)) = box19941_26_gram49_run0 := by decide +kernel

private theorem box19941_26_gram49_run : box19941_26_gram48_left.bind (run row19941Orientation.signs 25 0x9043906293b86094b943924390439062605265325341903193b850b4b94392439384918484b354b163b143b142b140b164b0) = box19941_26_gram49_run0 :=
  box19941_26_gram49_run0_eq

def box19941_26_gram49 : Tree 12 := .close 25 0x9043906293b86094b943924390439062605265325341903193b850b4b94392439384918484b354b163b143b142b140b164b0
private theorem box19941_26_gram49_checked : box19941_26_gram49.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram48_left = true :=
  Tree.checkToFrom_close_eq box19941_26_gram49_run (by decide +kernel)

private def box19941_26_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram48_right.bind (run row19941Orientation.signs 32 0x90439062439093b86094b9439243906293b86094b9439243904390626032903164b0321093b82153b9439243605265325341324050b49384918484b3425354b163b143b161b03210))).map Grid.toRows)
private def box19941_26_gram50_run0 : Option (Grid 12) := box19941_26_gram50_run0Rows.map Grid.ofRows
private theorem box19941_26_gram50_run0_eq : (box19941_26_gram48_right.bind (run row19941Orientation.signs 32 0x90439062439093b86094b9439243906293b86094b9439243904390626032903164b0321093b82153b9439243605265325341324050b49384918484b3425354b163b143b161b03210)) = box19941_26_gram50_run0 := by decide +kernel

private def box19941_26_gram50_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram50_run0.bind (run row19941Orientation.signs 4 0x90439062439093b8))).map Grid.toRows)
private def box19941_26_gram50_run32 : Option (Grid 12) := box19941_26_gram50_run32Rows.map Grid.ofRows
private theorem box19941_26_gram50_run32_eq : (box19941_26_gram50_run0.bind (run row19941Orientation.signs 4 0x90439062439093b8)) = box19941_26_gram50_run32 := by decide +kernel

private theorem box19941_26_gram50_run : box19941_26_gram48_right.bind (run row19941Orientation.signs 36 0x90439062439093b86094b9439243906293b86094b9439243904390626032903164b0321093b82153b9439243605265325341324050b49384918484b3425354b163b143b161b03210) = box19941_26_gram50_run32 :=
  run_from_eq row19941Orientation.signs 32 4 0x90439062439093b86094b9439243906293b86094b9439243904390626032903164b0321093b82153b9439243605265325341324050b49384918484b3425354b163b143b161b03210 box19941_26_gram50_run0_eq (box19941_26_gram50_run32_eq)

def box19941_26_gram50 : Tree 12 := .close 36 0x90439062439093b86094b9439243906293b86094b9439243904390626032903164b0321093b82153b9439243605265325341324050b49384918484b3425354b163b143b161b03210
private theorem box19941_26_gram50_checked : box19941_26_gram50.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram48_right = true :=
  Tree.checkToFrom_close_eq box19941_26_gram50_run (by decide +kernel)

def box19941_26_gram48 : Tree 12 := .split 22 0xb65242b1b67161b0b21021536052b6716571534161b050b481b34253b65254b143b140b1b671b251b731b031 4 11 (39000603088564) box19941_26_gram49 box19941_26_gram50
private theorem box19941_26_gram48_checked : box19941_26_gram48.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram47_left = true :=
  Tree.checkToFrom_split_eq box19941_26_gram48_run box19941_26_gram48_left_eq box19941_26_gram48_right_eq box19941_26_gram49_checked box19941_26_gram50_checked

private def box19941_26_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram47_right.bind (run row19941Orientation.signs 32 0x409890b6b9869076869497646052653274b163b160b1b7619041b63186b064b061b0b64091846153b652605265326032b671635184b064b061b07430b210321021536052653250b1b6714351803161b06520531050b481b3b65254b170b140b1b671b051b731b03181b0))).map Grid.toRows)
private def box19941_26_gram51_run0 : Option (Grid 12) := box19941_26_gram51_run0Rows.map Grid.ofRows
private theorem box19941_26_gram51_run0_eq : (box19941_26_gram47_right.bind (run row19941Orientation.signs 32 0x409890b6b9869076869497646052653274b163b160b1b7619041b63186b064b061b0b64091846153b652605265326032b671635184b064b061b07430b210321021536052653250b1b6714351803161b06520531050b481b3b65254b170b140b1b671b051b731b03181b0)) = box19941_26_gram51_run0 := by decide +kernel

private def box19941_26_gram51_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram51_run0.bind (run row19941Orientation.signs 21 0x409890b6b9869076869497646052653274b163b160b1b7619041b63186b064b061b0b64091846153b652))).map Grid.toRows)
private def box19941_26_gram51_run32 : Option (Grid 12) := box19941_26_gram51_run32Rows.map Grid.ofRows
private theorem box19941_26_gram51_run32_eq : (box19941_26_gram51_run0.bind (run row19941Orientation.signs 21 0x409890b6b9869076869497646052653274b163b160b1b7619041b63186b064b061b0b64091846153b652)) = box19941_26_gram51_run32 := by decide +kernel

private theorem box19941_26_gram51_run : box19941_26_gram47_right.bind (run row19941Orientation.signs 53 0x409890b6b9869076869497646052653274b163b160b1b7619041b63186b064b061b0b64091846153b652605265326032b671635184b064b061b07430b210321021536052653250b1b6714351803161b06520531050b481b3b65254b170b140b1b671b051b731b03181b0) = box19941_26_gram51_run32 :=
  run_from_eq row19941Orientation.signs 32 21 0x409890b6b9869076869497646052653274b163b160b1b7619041b63186b064b061b0b64091846153b652605265326032b671635184b064b061b07430b210321021536052653250b1b6714351803161b06520531050b481b3b65254b170b140b1b671b051b731b03181b0 box19941_26_gram51_run0_eq (box19941_26_gram51_run32_eq)

def box19941_26_gram51 : Tree 12 := .close 53 0x409890b6b9869076869497646052653274b163b160b1b7619041b63186b064b061b0b64091846153b652605265326032b671635184b064b061b07430b210321021536052653250b1b6714351803161b06520531050b481b3b65254b170b140b1b671b051b731b03181b0
private theorem box19941_26_gram51_checked : box19941_26_gram51.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram47_right = true :=
  Tree.checkToFrom_close_eq box19941_26_gram51_run (by decide +kernel)

def box19941_26_gram47 : Tree 12 := .split 1 0xb031 1 11 (39000603088564) box19941_26_gram48 box19941_26_gram51
private theorem box19941_26_gram47_checked : box19941_26_gram47.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram39_right = true :=
  Tree.checkToFrom_split_eq box19941_26_gram47_run box19941_26_gram47_left_eq box19941_26_gram47_right_eq box19941_26_gram48_checked box19941_26_gram51_checked

def box19941_26_gram39 : Tree 12 := .split 0 0x0 3 11 (-129547090978454) box19941_26_gram40 box19941_26_gram47
theorem box19941_26_gram39_checked : box19941_26_gram39.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram38_left = true :=
  Tree.checkToFrom_split_eq box19941_26_gram39_run box19941_26_gram39_left_eq box19941_26_gram39_right_eq box19941_26_gram40_checked box19941_26_gram47_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
