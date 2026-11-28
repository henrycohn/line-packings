module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12184Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12184Box08.Bounds

/-! # Gram checks for row 12184 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12184_8_gram44_run : box12184_8_gram28_right.bind (run row12184Orientation.signs 0 0x0) = box12184_8_gram28_right :=
  run_from_zero row12184Orientation.signs 0 box12184_8_gram28_right

private def box12184_8_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_8_gram28_right 0 0 0 7 (161879190041688) false).map Grid.toRows)
private def box12184_8_gram44_left : Option (Grid 12) := box12184_8_gram44_leftRows.map Grid.ofRows
private theorem box12184_8_gram44_left_eq : splitChild? row12184Orientation.signs box12184_8_gram28_right 0 0 0 7 (161879190041688) false = box12184_8_gram44_left := by decide +kernel

private def box12184_8_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_8_gram28_right 0 0 0 7 (161879190041688) true).map Grid.toRows)
private def box12184_8_gram44_right : Option (Grid 12) := box12184_8_gram44_rightRows.map Grid.ofRows
private theorem box12184_8_gram44_right_eq : splitChild? row12184Orientation.signs box12184_8_gram28_right 0 0 0 7 (161879190041688) true = box12184_8_gram44_right := by decide +kernel

private theorem box12184_8_gram45_run : box12184_8_gram44_left.bind (run row12184Orientation.signs 0 0x0) = box12184_8_gram44_left :=
  run_from_zero row12184Orientation.signs 0 box12184_8_gram44_left

private def box12184_8_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_8_gram44_left 0 0 0 5 (184002584813056) false).map Grid.toRows)
private def box12184_8_gram45_left : Option (Grid 12) := box12184_8_gram45_leftRows.map Grid.ofRows
private theorem box12184_8_gram45_left_eq : splitChild? row12184Orientation.signs box12184_8_gram44_left 0 0 0 5 (184002584813056) false = box12184_8_gram45_left := by decide +kernel

private def box12184_8_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_8_gram44_left 0 0 0 5 (184002584813056) true).map Grid.toRows)
private def box12184_8_gram45_right : Option (Grid 12) := box12184_8_gram45_rightRows.map Grid.ofRows
private theorem box12184_8_gram45_right_eq : splitChild? row12184Orientation.signs box12184_8_gram44_left 0 0 0 5 (184002584813056) true = box12184_8_gram45_right := by decide +kernel

private def box12184_8_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_8_gram45_left.bind (run row12184Orientation.signs 1 0xa052))).map Grid.toRows)
private def box12184_8_gram46_run0 : Option (Grid 12) := box12184_8_gram46_run0Rows.map Grid.ofRows
private theorem box12184_8_gram46_run0_eq : (box12184_8_gram45_left.bind (run row12184Orientation.signs 1 0xa052)) = box12184_8_gram46_run0 := by decide +kernel

private theorem box12184_8_gram46_run : box12184_8_gram45_left.bind (run row12184Orientation.signs 1 0xa052) = box12184_8_gram46_run0 :=
  box12184_8_gram46_run0_eq

private def box12184_8_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_8_gram46_run0 0 0 0 7 (139356356495551) false).map Grid.toRows)
private def box12184_8_gram46_left : Option (Grid 12) := box12184_8_gram46_leftRows.map Grid.ofRows
private theorem box12184_8_gram46_left_eq : splitChild? row12184Orientation.signs box12184_8_gram46_run0 0 0 0 7 (139356356495551) false = box12184_8_gram46_left := by decide +kernel

private def box12184_8_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_8_gram46_run0 0 0 0 7 (139356356495551) true).map Grid.toRows)
private def box12184_8_gram46_right : Option (Grid 12) := box12184_8_gram46_rightRows.map Grid.ofRows
private theorem box12184_8_gram46_right_eq : splitChild? row12184Orientation.signs box12184_8_gram46_run0 0 0 0 7 (139356356495551) true = box12184_8_gram46_right := by decide +kernel

private def box12184_8_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_8_gram46_left.bind (run row12184Orientation.signs 4 0x5120b0a5a0757130))).map Grid.toRows)
private def box12184_8_gram47_run0 : Option (Grid 12) := box12184_8_gram47_run0Rows.map Grid.ofRows
private theorem box12184_8_gram47_run0_eq : (box12184_8_gram46_left.bind (run row12184Orientation.signs 4 0x5120b0a5a0757130)) = box12184_8_gram47_run0 := by decide +kernel

private theorem box12184_8_gram47_run : box12184_8_gram46_left.bind (run row12184Orientation.signs 4 0x5120b0a5a0757130) = box12184_8_gram47_run0 :=
  box12184_8_gram47_run0_eq

private def box12184_8_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_8_gram47_run0 0 0 0 5 (172447474069130) false).map Grid.toRows)
private def box12184_8_gram47_left : Option (Grid 12) := box12184_8_gram47_leftRows.map Grid.ofRows
private theorem box12184_8_gram47_left_eq : splitChild? row12184Orientation.signs box12184_8_gram47_run0 0 0 0 5 (172447474069130) false = box12184_8_gram47_left := by decide +kernel

private def box12184_8_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_8_gram47_run0 0 0 0 5 (172447474069130) true).map Grid.toRows)
private def box12184_8_gram47_right : Option (Grid 12) := box12184_8_gram47_rightRows.map Grid.ofRows
private theorem box12184_8_gram47_right_eq : splitChild? row12184Orientation.signs box12184_8_gram47_run0 0 0 0 5 (172447474069130) true = box12184_8_gram47_right := by decide +kernel

private def box12184_8_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_8_gram47_left.bind (run row12184Orientation.signs 29 0xb064605240b1657165206498849661b486b084b064b060b4b1838073605240b1b375b175b1838173b07387b0b3a5a3756175b075537051705310))).map Grid.toRows)
private def box12184_8_gram48_run0 : Option (Grid 12) := box12184_8_gram48_run0Rows.map Grid.ofRows
private theorem box12184_8_gram48_run0_eq : (box12184_8_gram47_left.bind (run row12184Orientation.signs 29 0xb064605240b1657165206498849661b486b084b064b060b4b1838073605240b1b375b175b1838173b07387b0b3a5a3756175b075537051705310)) = box12184_8_gram48_run0 := by decide +kernel

private theorem box12184_8_gram48_run : box12184_8_gram47_left.bind (run row12184Orientation.signs 29 0xb064605240b1657165206498849661b486b084b064b060b4b1838073605240b1b375b175b1838173b07387b0b3a5a3756175b075537051705310) = box12184_8_gram48_run0 :=
  box12184_8_gram48_run0_eq

def box12184_8_gram48 : Tree 12 := .close 29 0xb064605240b1657165206498849661b486b084b064b060b4b1838073605240b1b375b175b1838173b07387b0b3a5a3756175b075537051705310
private theorem box12184_8_gram48_checked : box12184_8_gram48.checkToFrom row12184Orientation.signs (fun _ => false) box12184_8_gram47_left = true :=
  Tree.checkToFrom_close_eq box12184_8_gram48_run (by decide +kernel)

private def box12184_8_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_8_gram47_right.bind (run row12184Orientation.signs 32 0xa432426143212150512042103210649840b684962176a27560b461a486946052b671726184b0617021706520649840b68496a67561b4869460717261a6b086b084b064b0649840b6849661b48694605286b084b064b021706520649840b6849660526071726186b084b064b061702170652086b940b6b98660526071652086b9b98661b4605265326071726186b064b042a06370617086b9b986637561b460b461a46052653240b1a6b086b064b0637086b9a1b7b98660b4b18340b140a1b3756375b175b183a1838173b07380736052653287b086b032a0b3706370a25053b7b3a5b075a075607561526052537051702170725051205310))).map Grid.toRows)
private def box12184_8_gram49_run0 : Option (Grid 12) := box12184_8_gram49_run0Rows.map Grid.ofRows
private theorem box12184_8_gram49_run0_eq : (box12184_8_gram47_right.bind (run row12184Orientation.signs 32 0xa432426143212150512042103210649840b684962176a27560b461a486946052b671726184b0617021706520649840b68496a67561b4869460717261a6b086b084b064b0649840b6849661b48694605286b084b064b021706520649840b6849660526071726186b084b064b061702170652086b940b6b98660526071652086b9b98661b4605265326071726186b064b042a06370617086b9b986637561b460b461a46052653240b1a6b086b064b0637086b9a1b7b98660b4b18340b140a1b3756375b175b183a1838173b07380736052653287b086b032a0b3706370a25053b7b3a5b075a075607561526052537051702170725051205310)) = box12184_8_gram49_run0 := by decide +kernel

private def box12184_8_gram49_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_8_gram49_run0.bind (run row12184Orientation.signs 32 0xa432426143212150512042103210649840b684962176a27560b461a486946052b671726184b0617021706520649840b68496a67561b4869460717261a6b086b084b064b0649840b6849661b48694605286b084b064b021706520649840b6849660526071726186b084b064b061702170652086b940b6b98660526071652086b9b98661b4605265326071726186b064b042a06370617086b9b986637561b460b461a46052653240b1a6b086b064b0637086b9a1b7b98660b4))).map Grid.toRows)
private def box12184_8_gram49_run32 : Option (Grid 12) := box12184_8_gram49_run32Rows.map Grid.ofRows
private theorem box12184_8_gram49_run32_eq : (box12184_8_gram49_run0.bind (run row12184Orientation.signs 32 0xa432426143212150512042103210649840b684962176a27560b461a486946052b671726184b0617021706520649840b68496a67561b4869460717261a6b086b084b064b0649840b6849661b48694605286b084b064b021706520649840b6849660526071726186b084b064b061702170652086b940b6b98660526071652086b9b98661b4605265326071726186b064b042a06370617086b9b986637561b460b461a46052653240b1a6b086b064b0637086b9a1b7b98660b4)) = box12184_8_gram49_run32 := by decide +kernel

private def box12184_8_gram49_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_8_gram49_run32.bind (run row12184Orientation.signs 32 0xa432426143212150512042103210649840b684962176a27560b461a486946052b671726184b0617021706520649840b68496a67561b4869460717261a6b086b084b064b0649840b6849661b48694605286b084b064b021706520649840b6849660526071726186b084b064b061702170652086b940b6b986))).map Grid.toRows)
private def box12184_8_gram49_run64 : Option (Grid 12) := box12184_8_gram49_run64Rows.map Grid.ofRows
private theorem box12184_8_gram49_run64_eq : (box12184_8_gram49_run32.bind (run row12184Orientation.signs 32 0xa432426143212150512042103210649840b684962176a27560b461a486946052b671726184b0617021706520649840b68496a67561b4869460717261a6b086b084b064b0649840b6849661b48694605286b084b064b021706520649840b6849660526071726186b084b064b061702170652086b940b6b986)) = box12184_8_gram49_run64 := by decide +kernel

private def box12184_8_gram49_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_8_gram49_run64.bind (run row12184Orientation.signs 28 0xa432426143212150512042103210649840b684962176a27560b461a486946052b671726184b0617021706520649840b68496a67561b48694))).map Grid.toRows)
private def box12184_8_gram49_run96 : Option (Grid 12) := box12184_8_gram49_run96Rows.map Grid.ofRows
private theorem box12184_8_gram49_run96_eq : (box12184_8_gram49_run64.bind (run row12184Orientation.signs 28 0xa432426143212150512042103210649840b684962176a27560b461a486946052b671726184b0617021706520649840b68496a67561b48694)) = box12184_8_gram49_run96 := by decide +kernel

private theorem box12184_8_gram49_run : box12184_8_gram47_right.bind (run row12184Orientation.signs 124 0xa432426143212150512042103210649840b684962176a27560b461a486946052b671726184b0617021706520649840b68496a67561b4869460717261a6b086b084b064b0649840b6849661b48694605286b084b064b021706520649840b6849660526071726186b084b064b061702170652086b940b6b98660526071652086b9b98661b4605265326071726186b064b042a06370617086b9b986637561b460b461a46052653240b1a6b086b064b0637086b9a1b7b98660b4b18340b140a1b3756375b175b183a1838173b07380736052653287b086b032a0b3706370a25053b7b3a5b075a075607561526052537051702170725051205310) = box12184_8_gram49_run96 :=
  run_from_eq row12184Orientation.signs 32 92 0xa432426143212150512042103210649840b684962176a27560b461a486946052b671726184b0617021706520649840b68496a67561b4869460717261a6b086b084b064b0649840b6849661b48694605286b084b064b021706520649840b6849660526071726186b084b064b061702170652086b940b6b98660526071652086b9b98661b4605265326071726186b064b042a06370617086b9b986637561b460b461a46052653240b1a6b086b064b0637086b9a1b7b98660b4b18340b140a1b3756375b175b183a1838173b07380736052653287b086b032a0b3706370a25053b7b3a5b075a075607561526052537051702170725051205310 box12184_8_gram49_run0_eq (run_from_eq row12184Orientation.signs 32 60 0xa432426143212150512042103210649840b684962176a27560b461a486946052b671726184b0617021706520649840b68496a67561b4869460717261a6b086b084b064b0649840b6849661b48694605286b084b064b021706520649840b6849660526071726186b084b064b061702170652086b940b6b98660526071652086b9b98661b4605265326071726186b064b042a06370617086b9b986637561b460b461a46052653240b1a6b086b064b0637086b9a1b7b98660b4 box12184_8_gram49_run32_eq (run_from_eq row12184Orientation.signs 32 28 0xa432426143212150512042103210649840b684962176a27560b461a486946052b671726184b0617021706520649840b68496a67561b4869460717261a6b086b084b064b0649840b6849661b48694605286b084b064b021706520649840b6849660526071726186b084b064b061702170652086b940b6b986 box12184_8_gram49_run64_eq (box12184_8_gram49_run96_eq)))

def box12184_8_gram49 : Tree 12 := .close 124 0xa432426143212150512042103210649840b684962176a27560b461a486946052b671726184b0617021706520649840b68496a67561b4869460717261a6b086b084b064b0649840b6849661b48694605286b084b064b021706520649840b6849660526071726186b084b064b061702170652086b940b6b98660526071652086b9b98661b4605265326071726186b064b042a06370617086b9b986637561b460b461a46052653240b1a6b086b064b0637086b9a1b7b98660b4b18340b140a1b3756375b175b183a1838173b07380736052653287b086b032a0b3706370a25053b7b3a5b075a075607561526052537051702170725051205310
private theorem box12184_8_gram49_checked : box12184_8_gram49.checkToFrom row12184Orientation.signs (fun _ => false) box12184_8_gram47_right = true :=
  Tree.checkToFrom_close_eq box12184_8_gram49_run (by decide +kernel)

def box12184_8_gram47 : Tree 12 := .split 4 0x5120b0a5a0757130 0 5 (172447474069130) box12184_8_gram48 box12184_8_gram49
private theorem box12184_8_gram47_checked : box12184_8_gram47.checkToFrom row12184Orientation.signs (fun _ => false) box12184_8_gram46_left = true :=
  Tree.checkToFrom_split_eq box12184_8_gram47_run box12184_8_gram47_left_eq box12184_8_gram47_right_eq box12184_8_gram48_checked box12184_8_gram49_checked

private def box12184_8_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_8_gram46_right.bind (run row12184Orientation.signs 7 0x6370b2a5a250a075607551707130))).map Grid.toRows)
private def box12184_8_gram50_run0 : Option (Grid 12) := box12184_8_gram50_run0Rows.map Grid.ofRows
private theorem box12184_8_gram50_run0_eq : (box12184_8_gram46_right.bind (run row12184Orientation.signs 7 0x6370b2a5a250a075607551707130)) = box12184_8_gram50_run0 := by decide +kernel

private theorem box12184_8_gram50_run : box12184_8_gram46_right.bind (run row12184Orientation.signs 7 0x6370b2a5a250a075607551707130) = box12184_8_gram50_run0 :=
  box12184_8_gram50_run0_eq

private def box12184_8_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_8_gram50_run0 0 0 0 5 (172447474069130) false).map Grid.toRows)
private def box12184_8_gram50_left : Option (Grid 12) := box12184_8_gram50_leftRows.map Grid.ofRows
private theorem box12184_8_gram50_left_eq : splitChild? row12184Orientation.signs box12184_8_gram50_run0 0 0 0 5 (172447474069130) false = box12184_8_gram50_left := by decide +kernel

private def box12184_8_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_8_gram50_run0 0 0 0 5 (172447474069130) true).map Grid.toRows)
private def box12184_8_gram50_right : Option (Grid 12) := box12184_8_gram50_rightRows.map Grid.ofRows
private theorem box12184_8_gram50_right_eq : splitChild? row12184Orientation.signs box12184_8_gram50_run0 0 0 0 5 (172447474069130) true = box12184_8_gram50_right := by decide +kernel

private def box12184_8_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_8_gram50_left.bind (run row12184Orientation.signs 32 0x64988496869486b084b064b06498b6a740b68496a6756052653240b186b084b064b086b9b6a740b6b986a6756375b18381736052653240b140a187b086b0b170a130b6a7a6756375b07587b3b173b0736532a6b032a0b0a5b3756375a075b073a253b3a26052653232a05370a2505310))).map Grid.toRows)
private def box12184_8_gram51_run0 : Option (Grid 12) := box12184_8_gram51_run0Rows.map Grid.ofRows
private theorem box12184_8_gram51_run0_eq : (box12184_8_gram50_left.bind (run row12184Orientation.signs 32 0x64988496869486b084b064b06498b6a740b68496a6756052653240b186b084b064b086b9b6a740b6b986a6756375b18381736052653240b140a187b086b0b170a130b6a7a6756375b07587b3b173b0736532a6b032a0b0a5b3756375a075b073a253b3a26052653232a05370a2505310)) = box12184_8_gram51_run0 := by decide +kernel

private def box12184_8_gram51_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_8_gram51_run0.bind (run row12184Orientation.signs 24 0x64988496869486b084b064b06498b6a740b68496a6756052653240b186b084b064b086b9b6a740b6b986a6756375b183))).map Grid.toRows)
private def box12184_8_gram51_run32 : Option (Grid 12) := box12184_8_gram51_run32Rows.map Grid.ofRows
private theorem box12184_8_gram51_run32_eq : (box12184_8_gram51_run0.bind (run row12184Orientation.signs 24 0x64988496869486b084b064b06498b6a740b68496a6756052653240b186b084b064b086b9b6a740b6b986a6756375b183)) = box12184_8_gram51_run32 := by decide +kernel

private theorem box12184_8_gram51_run : box12184_8_gram50_left.bind (run row12184Orientation.signs 56 0x64988496869486b084b064b06498b6a740b68496a6756052653240b186b084b064b086b9b6a740b6b986a6756375b18381736052653240b140a187b086b0b170a130b6a7a6756375b07587b3b173b0736532a6b032a0b0a5b3756375a075b073a253b3a26052653232a05370a2505310) = box12184_8_gram51_run32 :=
  run_from_eq row12184Orientation.signs 32 24 0x64988496869486b084b064b06498b6a740b68496a6756052653240b186b084b064b086b9b6a740b6b986a6756375b18381736052653240b140a187b086b0b170a130b6a7a6756375b07587b3b173b0736532a6b032a0b0a5b3756375a075b073a253b3a26052653232a05370a2505310 box12184_8_gram51_run0_eq (box12184_8_gram51_run32_eq)

def box12184_8_gram51 : Tree 12 := .close 56 0x64988496869486b084b064b06498b6a740b68496a6756052653240b186b084b064b086b9b6a740b6b986a6756375b18381736052653240b140a187b086b0b170a130b6a7a6756375b07587b3b173b0736532a6b032a0b0a5b3756375a075b073a253b3a26052653232a05370a2505310
private theorem box12184_8_gram51_checked : box12184_8_gram51.checkToFrom row12184Orientation.signs (fun _ => false) box12184_8_gram50_left = true :=
  Tree.checkToFrom_close_eq box12184_8_gram51_run (by decide +kernel)

private def box12184_8_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_8_gram50_right.bind (run row12184Orientation.signs 32 0xa094a0414031a9b043a0b980a130431090b640b690b490a4605265324031b980a980637043106498b6a790b640b6849686b064b084a0b98086b9649840b68496b0a5a6759062a0526052653240a19041a8b086b064b084a053a032a0b980a250a13086b9a3b7b6a792b690b640b6b986b0a5a675b37591a49062a0526052653240a1a8b086b064b063705360a250a130a3b753b7b6a792b6b0a5b675a675b3756375b3a2a052605265324031a6b053a0b2a032a06370a250b075a0756075a0526052653232a0a2505310))).map Grid.toRows)
private def box12184_8_gram52_run0 : Option (Grid 12) := box12184_8_gram52_run0Rows.map Grid.ofRows
private theorem box12184_8_gram52_run0_eq : (box12184_8_gram50_right.bind (run row12184Orientation.signs 32 0xa094a0414031a9b043a0b980a130431090b640b690b490a4605265324031b980a980637043106498b6a790b640b6849686b064b084a0b98086b9649840b68496b0a5a6759062a0526052653240a19041a8b086b064b084a053a032a0b980a250a13086b9a3b7b6a792b690b640b6b986b0a5a675b37591a49062a0526052653240a1a8b086b064b063705360a250a130a3b753b7b6a792b6b0a5b675a675b3756375b3a2a052605265324031a6b053a0b2a032a06370a250b075a0756075a0526052653232a0a2505310)) = box12184_8_gram52_run0 := by decide +kernel

private def box12184_8_gram52_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_8_gram52_run0.bind (run row12184Orientation.signs 32 0xa094a0414031a9b043a0b980a130431090b640b690b490a4605265324031b980a980637043106498b6a790b640b6849686b064b084a0b98086b9649840b68496b0a5a6759062a0526052653240a19041a8b086b064b084a053a032a0b980a250a13086b9a3b7b6a792b690b640b6b986b0a5a675b37591a49062a0526052653240a1a8b086b064b06370))).map Grid.toRows)
private def box12184_8_gram52_run32 : Option (Grid 12) := box12184_8_gram52_run32Rows.map Grid.ofRows
private theorem box12184_8_gram52_run32_eq : (box12184_8_gram52_run0.bind (run row12184Orientation.signs 32 0xa094a0414031a9b043a0b980a130431090b640b690b490a4605265324031b980a980637043106498b6a790b640b6849686b064b084a0b98086b9649840b68496b0a5a6759062a0526052653240a19041a8b086b064b084a053a032a0b980a250a13086b9a3b7b6a792b690b640b6b986b0a5a675b37591a49062a0526052653240a1a8b086b064b06370)) = box12184_8_gram52_run32 := by decide +kernel

private def box12184_8_gram52_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_8_gram52_run32.bind (run row12184Orientation.signs 32 0xa094a0414031a9b043a0b980a130431090b640b690b490a4605265324031b980a980637043106498b6a790b640b6849686b064b084a0b98086b9649840b68496b0a5a6759062a0526052))).map Grid.toRows)
private def box12184_8_gram52_run64 : Option (Grid 12) := box12184_8_gram52_run64Rows.map Grid.ofRows
private theorem box12184_8_gram52_run64_eq : (box12184_8_gram52_run32.bind (run row12184Orientation.signs 32 0xa094a0414031a9b043a0b980a130431090b640b690b490a4605265324031b980a980637043106498b6a790b640b6849686b064b084a0b98086b9649840b68496b0a5a6759062a0526052)) = box12184_8_gram52_run64 := by decide +kernel

private def box12184_8_gram52_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_8_gram52_run64.bind (run row12184Orientation.signs 5 0xa094a0414031a9b043a0))).map Grid.toRows)
private def box12184_8_gram52_run96 : Option (Grid 12) := box12184_8_gram52_run96Rows.map Grid.ofRows
private theorem box12184_8_gram52_run96_eq : (box12184_8_gram52_run64.bind (run row12184Orientation.signs 5 0xa094a0414031a9b043a0)) = box12184_8_gram52_run96 := by decide +kernel

private theorem box12184_8_gram52_run : box12184_8_gram50_right.bind (run row12184Orientation.signs 101 0xa094a0414031a9b043a0b980a130431090b640b690b490a4605265324031b980a980637043106498b6a790b640b6849686b064b084a0b98086b9649840b68496b0a5a6759062a0526052653240a19041a8b086b064b084a053a032a0b980a250a13086b9a3b7b6a792b690b640b6b986b0a5a675b37591a49062a0526052653240a1a8b086b064b063705360a250a130a3b753b7b6a792b6b0a5b675a675b3756375b3a2a052605265324031a6b053a0b2a032a06370a250b075a0756075a0526052653232a0a2505310) = box12184_8_gram52_run96 :=
  run_from_eq row12184Orientation.signs 32 69 0xa094a0414031a9b043a0b980a130431090b640b690b490a4605265324031b980a980637043106498b6a790b640b6849686b064b084a0b98086b9649840b68496b0a5a6759062a0526052653240a19041a8b086b064b084a053a032a0b980a250a13086b9a3b7b6a792b690b640b6b986b0a5a675b37591a49062a0526052653240a1a8b086b064b063705360a250a130a3b753b7b6a792b6b0a5b675a675b3756375b3a2a052605265324031a6b053a0b2a032a06370a250b075a0756075a0526052653232a0a2505310 box12184_8_gram52_run0_eq (run_from_eq row12184Orientation.signs 32 37 0xa094a0414031a9b043a0b980a130431090b640b690b490a4605265324031b980a980637043106498b6a790b640b6849686b064b084a0b98086b9649840b68496b0a5a6759062a0526052653240a19041a8b086b064b084a053a032a0b980a250a13086b9a3b7b6a792b690b640b6b986b0a5a675b37591a49062a0526052653240a1a8b086b064b06370 box12184_8_gram52_run32_eq (run_from_eq row12184Orientation.signs 32 5 0xa094a0414031a9b043a0b980a130431090b640b690b490a4605265324031b980a980637043106498b6a790b640b6849686b064b084a0b98086b9649840b68496b0a5a6759062a0526052 box12184_8_gram52_run64_eq (box12184_8_gram52_run96_eq)))

def box12184_8_gram52 : Tree 12 := .close 101 0xa094a0414031a9b043a0b980a130431090b640b690b490a4605265324031b980a980637043106498b6a790b640b6849686b064b084a0b98086b9649840b68496b0a5a6759062a0526052653240a19041a8b086b064b084a053a032a0b980a250a13086b9a3b7b6a792b690b640b6b986b0a5a675b37591a49062a0526052653240a1a8b086b064b063705360a250a130a3b753b7b6a792b6b0a5b675a675b3756375b3a2a052605265324031a6b053a0b2a032a06370a250b075a0756075a0526052653232a0a2505310
private theorem box12184_8_gram52_checked : box12184_8_gram52.checkToFrom row12184Orientation.signs (fun _ => false) box12184_8_gram50_right = true :=
  Tree.checkToFrom_close_eq box12184_8_gram52_run (by decide +kernel)

def box12184_8_gram50 : Tree 12 := .split 7 0x6370b2a5a250a075607551707130 0 5 (172447474069130) box12184_8_gram51 box12184_8_gram52
private theorem box12184_8_gram50_checked : box12184_8_gram50.checkToFrom row12184Orientation.signs (fun _ => false) box12184_8_gram46_right = true :=
  Tree.checkToFrom_split_eq box12184_8_gram50_run box12184_8_gram50_left_eq box12184_8_gram50_right_eq box12184_8_gram51_checked box12184_8_gram52_checked

def box12184_8_gram46 : Tree 12 := .split 1 0xa052 0 7 (139356356495551) box12184_8_gram47 box12184_8_gram50
private theorem box12184_8_gram46_checked : box12184_8_gram46.checkToFrom row12184Orientation.signs (fun _ => false) box12184_8_gram45_left = true :=
  Tree.checkToFrom_split_eq box12184_8_gram46_run box12184_8_gram46_left_eq box12184_8_gram46_right_eq box12184_8_gram47_checked box12184_8_gram50_checked

private def box12184_8_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_8_gram45_right.bind (run row12184Orientation.signs 9 0xa052605265206120a0756075605221505120))).map Grid.toRows)
private def box12184_8_gram53_run0 : Option (Grid 12) := box12184_8_gram53_run0Rows.map Grid.ofRows
private theorem box12184_8_gram53_run0_eq : (box12184_8_gram45_right.bind (run row12184Orientation.signs 9 0xa052605265206120a0756075605221505120)) = box12184_8_gram53_run0 := by decide +kernel

private theorem box12184_8_gram53_run : box12184_8_gram45_right.bind (run row12184Orientation.signs 9 0xa052605265206120a0756075605221505120) = box12184_8_gram53_run0 :=
  box12184_8_gram53_run0_eq

private def box12184_8_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_8_gram53_run0 0 0 0 7 (139356356495551) false).map Grid.toRows)
private def box12184_8_gram53_left : Option (Grid 12) := box12184_8_gram53_leftRows.map Grid.ofRows
private theorem box12184_8_gram53_left_eq : splitChild? row12184Orientation.signs box12184_8_gram53_run0 0 0 0 7 (139356356495551) false = box12184_8_gram53_left := by decide +kernel

private def box12184_8_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_8_gram53_run0 0 0 0 7 (139356356495551) true).map Grid.toRows)
private def box12184_8_gram53_right : Option (Grid 12) := box12184_8_gram53_rightRows.map Grid.ofRows
private theorem box12184_8_gram53_right_eq : splitChild? row12184Orientation.signs box12184_8_gram53_run0 0 0 0 7 (139356356495551) true = box12184_8_gram53_right := by decide +kernel

private def box12184_8_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_8_gram53_left.bind (run row12184Orientation.signs 4 0xa0524371a2507130))).map Grid.toRows)
private def box12184_8_gram54_run0 : Option (Grid 12) := box12184_8_gram54_run0Rows.map Grid.ofRows
private theorem box12184_8_gram54_run0_eq : (box12184_8_gram53_left.bind (run row12184Orientation.signs 4 0xa0524371a2507130)) = box12184_8_gram54_run0 := by decide +kernel

private theorem box12184_8_gram54_run : box12184_8_gram53_left.bind (run row12184Orientation.signs 4 0xa0524371a2507130) = box12184_8_gram54_run0 :=
  box12184_8_gram54_run0_eq

private def box12184_8_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_8_gram54_run0 0 0 0 5 (195557695556982) false).map Grid.toRows)
private def box12184_8_gram54_left : Option (Grid 12) := box12184_8_gram54_leftRows.map Grid.ofRows
private theorem box12184_8_gram54_left_eq : splitChild? row12184Orientation.signs box12184_8_gram54_run0 0 0 0 5 (195557695556982) false = box12184_8_gram54_left := by decide +kernel

private def box12184_8_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_8_gram54_run0 0 0 0 5 (195557695556982) true).map Grid.toRows)
private def box12184_8_gram54_right : Option (Grid 12) := box12184_8_gram54_rightRows.map Grid.ofRows
private theorem box12184_8_gram54_right_eq : splitChild? row12184Orientation.signs box12184_8_gram54_run0 0 0 0 5 (195557695556982) true = box12184_8_gram54_right := by decide +kernel

private def box12184_8_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_8_gram54_left.bind (run row12184Orientation.signs 22 0xb1a2b1808170a250403187b0a6b0b2a56375b075a052a250a130b0a5a075a05260522170a250725065205310))).map Grid.toRows)
private def box12184_8_gram55_run0 : Option (Grid 12) := box12184_8_gram55_run0Rows.map Grid.ofRows
private theorem box12184_8_gram55_run0_eq : (box12184_8_gram54_left.bind (run row12184Orientation.signs 22 0xb1a2b1808170a250403187b0a6b0b2a56375b075a052a250a130b0a5a075a05260522170a250725065205310)) = box12184_8_gram55_run0 := by decide +kernel

private theorem box12184_8_gram55_run : box12184_8_gram54_left.bind (run row12184Orientation.signs 22 0xb1a2b1808170a250403187b0a6b0b2a56375b075a052a250a130b0a5a075a05260522170a250725065205310) = box12184_8_gram55_run0 :=
  box12184_8_gram55_run0_eq

private def box12184_8_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_8_gram55_run0 0 0 0 7 (128094939722483) false).map Grid.toRows)
private def box12184_8_gram55_left : Option (Grid 12) := box12184_8_gram55_leftRows.map Grid.ofRows
private theorem box12184_8_gram55_left_eq : splitChild? row12184Orientation.signs box12184_8_gram55_run0 0 0 0 7 (128094939722483) false = box12184_8_gram55_left := by decide +kernel

private def box12184_8_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_8_gram55_run0 0 0 0 7 (128094939722483) true).map Grid.toRows)
private def box12184_8_gram55_right : Option (Grid 12) := box12184_8_gram55_rightRows.map Grid.ofRows
private theorem box12184_8_gram55_right_eq : splitChild? row12184Orientation.signs box12184_8_gram55_run0 0 0 0 7 (128094939722483) true = box12184_8_gram55_right := by decide +kernel

private def box12184_8_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_8_gram55_left.bind (run row12184Orientation.signs 28 0x217661a464b06498849640a186b084b064b0a1b7b6a740b6a675b175b07580736052653240b187b0637053703270b1705170217072507130))).map Grid.toRows)
private def box12184_8_gram56_run0 : Option (Grid 12) := box12184_8_gram56_run0Rows.map Grid.ofRows
private theorem box12184_8_gram56_run0_eq : (box12184_8_gram55_left.bind (run row12184Orientation.signs 28 0x217661a464b06498849640a186b084b064b0a1b7b6a740b6a675b175b07580736052653240b187b0637053703270b1705170217072507130)) = box12184_8_gram56_run0 := by decide +kernel

private theorem box12184_8_gram56_run : box12184_8_gram55_left.bind (run row12184Orientation.signs 28 0x217661a464b06498849640a186b084b064b0a1b7b6a740b6a675b175b07580736052653240b187b0637053703270b1705170217072507130) = box12184_8_gram56_run0 :=
  box12184_8_gram56_run0_eq

def box12184_8_gram56 : Tree 12 := .close 28 0x217661a464b06498849640a186b084b064b0a1b7b6a740b6a675b175b07580736052653240b187b0637053703270b1705170217072507130
private theorem box12184_8_gram56_checked : box12184_8_gram56.checkToFrom row12184Orientation.signs (fun _ => false) box12184_8_gram55_left = true :=
  Tree.checkToFrom_close_eq box12184_8_gram56_run (by decide +kernel)

private def box12184_8_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_8_gram55_right.bind (run row12184Orientation.signs 31 0xb6406498b6a740b68496a6756052653240b186b084b064b06370b1705310b6a740b6a6756375b07560756052653240b1637053703270b170517072507130))).map Grid.toRows)
private def box12184_8_gram57_run0 : Option (Grid 12) := box12184_8_gram57_run0Rows.map Grid.ofRows
private theorem box12184_8_gram57_run0_eq : (box12184_8_gram55_right.bind (run row12184Orientation.signs 31 0xb6406498b6a740b68496a6756052653240b186b084b064b06370b1705310b6a740b6a6756375b07560756052653240b1637053703270b170517072507130)) = box12184_8_gram57_run0 := by decide +kernel

private theorem box12184_8_gram57_run : box12184_8_gram55_right.bind (run row12184Orientation.signs 31 0xb6406498b6a740b68496a6756052653240b186b084b064b06370b1705310b6a740b6a6756375b07560756052653240b1637053703270b170517072507130) = box12184_8_gram57_run0 :=
  box12184_8_gram57_run0_eq

def box12184_8_gram57 : Tree 12 := .close 31 0xb6406498b6a740b68496a6756052653240b186b084b064b06370b1705310b6a740b6a6756375b07560756052653240b1637053703270b170517072507130
private theorem box12184_8_gram57_checked : box12184_8_gram57.checkToFrom row12184Orientation.signs (fun _ => false) box12184_8_gram55_right = true :=
  Tree.checkToFrom_close_eq box12184_8_gram57_run (by decide +kernel)

def box12184_8_gram55 : Tree 12 := .split 22 0xb1a2b1808170a250403187b0a6b0b2a56375b075a052a250a130b0a5a075a05260522170a250725065205310 0 7 (128094939722483) box12184_8_gram56 box12184_8_gram57
private theorem box12184_8_gram55_checked : box12184_8_gram55.checkToFrom row12184Orientation.signs (fun _ => false) box12184_8_gram54_left = true :=
  Tree.checkToFrom_split_eq box12184_8_gram55_run box12184_8_gram55_left_eq box12184_8_gram55_right_eq box12184_8_gram56_checked box12184_8_gram57_checked

private def box12184_8_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_8_gram54_right.bind (run row12184Orientation.signs 32 0x21baa1b7b196b2a5a27591a4a142726191b021a0b980a980617072baa1b742b690b6a2b5b2a5b17561a490a4b142a1424031a8b064b051a0b9802170a130431072ba42b6b986a2b5b2a5b0a5b1a29062a0526052403186b064b0b2a042a065204310421086b9b6a792b690b640b6b986a2b5b2a5b0a5a675a0526052403164b0b2a065204310b6a740b6b176a2b5b2a5b0a5b675a675a05260524031a6b064b0b2a061702170a250a1306520b0a5b075a0756075a052605265705170a250))).map Grid.toRows)
private def box12184_8_gram58_run0 : Option (Grid 12) := box12184_8_gram58_run0Rows.map Grid.ofRows
private theorem box12184_8_gram58_run0_eq : (box12184_8_gram54_right.bind (run row12184Orientation.signs 32 0x21baa1b7b196b2a5a27591a4a142726191b021a0b980a980617072baa1b742b690b6a2b5b2a5b17561a490a4b142a1424031a8b064b051a0b9802170a130431072ba42b6b986a2b5b2a5b0a5b1a29062a0526052403186b064b0b2a042a065204310421086b9b6a792b690b640b6b986a2b5b2a5b0a5a675a0526052403164b0b2a065204310b6a740b6b176a2b5b2a5b0a5b675a675a05260524031a6b064b0b2a061702170a250a1306520b0a5b075a0756075a052605265705170a250)) = box12184_8_gram58_run0 := by decide +kernel

private def box12184_8_gram58_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_8_gram58_run0.bind (run row12184Orientation.signs 32 0x21baa1b7b196b2a5a27591a4a142726191b021a0b980a980617072baa1b742b690b6a2b5b2a5b17561a490a4b142a1424031a8b064b051a0b9802170a130431072ba42b6b986a2b5b2a5b0a5b1a29062a0526052403186b064b0b2a042a065204310421086b9b6a792b690b640b6b986a2b5b2a5b0a5a675a05260524031))).map Grid.toRows)
private def box12184_8_gram58_run32 : Option (Grid 12) := box12184_8_gram58_run32Rows.map Grid.ofRows
private theorem box12184_8_gram58_run32_eq : (box12184_8_gram58_run0.bind (run row12184Orientation.signs 32 0x21baa1b7b196b2a5a27591a4a142726191b021a0b980a980617072baa1b742b690b6a2b5b2a5b17561a490a4b142a1424031a8b064b051a0b9802170a130431072ba42b6b986a2b5b2a5b0a5b1a29062a0526052403186b064b0b2a042a065204310421086b9b6a792b690b640b6b986a2b5b2a5b0a5a675a05260524031)) = box12184_8_gram58_run32 := by decide +kernel

private def box12184_8_gram58_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_8_gram58_run32.bind (run row12184Orientation.signs 31 0x21baa1b7b196b2a5a27591a4a142726191b021a0b980a980617072baa1b742b690b6a2b5b2a5b17561a490a4b142a1424031a8b064b051a0b9802170a130))).map Grid.toRows)
private def box12184_8_gram58_run64 : Option (Grid 12) := box12184_8_gram58_run64Rows.map Grid.ofRows
private theorem box12184_8_gram58_run64_eq : (box12184_8_gram58_run32.bind (run row12184Orientation.signs 31 0x21baa1b7b196b2a5a27591a4a142726191b021a0b980a980617072baa1b742b690b6a2b5b2a5b17561a490a4b142a1424031a8b064b051a0b9802170a130)) = box12184_8_gram58_run64 := by decide +kernel

private theorem box12184_8_gram58_run : box12184_8_gram54_right.bind (run row12184Orientation.signs 95 0x21baa1b7b196b2a5a27591a4a142726191b021a0b980a980617072baa1b742b690b6a2b5b2a5b17561a490a4b142a1424031a8b064b051a0b9802170a130431072ba42b6b986a2b5b2a5b0a5b1a29062a0526052403186b064b0b2a042a065204310421086b9b6a792b690b640b6b986a2b5b2a5b0a5a675a0526052403164b0b2a065204310b6a740b6b176a2b5b2a5b0a5b675a675a05260524031a6b064b0b2a061702170a250a1306520b0a5b075a0756075a052605265705170a250) = box12184_8_gram58_run64 :=
  run_from_eq row12184Orientation.signs 32 63 0x21baa1b7b196b2a5a27591a4a142726191b021a0b980a980617072baa1b742b690b6a2b5b2a5b17561a490a4b142a1424031a8b064b051a0b9802170a130431072ba42b6b986a2b5b2a5b0a5b1a29062a0526052403186b064b0b2a042a065204310421086b9b6a792b690b640b6b986a2b5b2a5b0a5a675a0526052403164b0b2a065204310b6a740b6b176a2b5b2a5b0a5b675a675a05260524031a6b064b0b2a061702170a250a1306520b0a5b075a0756075a052605265705170a250 box12184_8_gram58_run0_eq (run_from_eq row12184Orientation.signs 32 31 0x21baa1b7b196b2a5a27591a4a142726191b021a0b980a980617072baa1b742b690b6a2b5b2a5b17561a490a4b142a1424031a8b064b051a0b9802170a130431072ba42b6b986a2b5b2a5b0a5b1a29062a0526052403186b064b0b2a042a065204310421086b9b6a792b690b640b6b986a2b5b2a5b0a5a675a05260524031 box12184_8_gram58_run32_eq (box12184_8_gram58_run64_eq))

def box12184_8_gram58 : Tree 12 := .close 95 0x21baa1b7b196b2a5a27591a4a142726191b021a0b980a980617072baa1b742b690b6a2b5b2a5b17561a490a4b142a1424031a8b064b051a0b9802170a130431072ba42b6b986a2b5b2a5b0a5b1a29062a0526052403186b064b0b2a042a065204310421086b9b6a792b690b640b6b986a2b5b2a5b0a5a675a0526052403164b0b2a065204310b6a740b6b176a2b5b2a5b0a5b675a675a05260524031a6b064b0b2a061702170a250a1306520b0a5b075a0756075a052605265705170a250
private theorem box12184_8_gram58_checked : box12184_8_gram58.checkToFrom row12184Orientation.signs (fun _ => false) box12184_8_gram54_right = true :=
  Tree.checkToFrom_close_eq box12184_8_gram58_run (by decide +kernel)

def box12184_8_gram54 : Tree 12 := .split 4 0xa0524371a2507130 0 5 (195557695556982) box12184_8_gram55 box12184_8_gram58
private theorem box12184_8_gram54_checked : box12184_8_gram54.checkToFrom row12184Orientation.signs (fun _ => false) box12184_8_gram53_left = true :=
  Tree.checkToFrom_split_eq box12184_8_gram54_run box12184_8_gram54_left_eq box12184_8_gram54_right_eq box12184_8_gram55_checked box12184_8_gram58_checked

private def box12184_8_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_8_gram53_right.bind (run row12184Orientation.signs 32 0xa07550a2a041a250a13040b6b0a5a07550a2a052605264b06520b6a7a2b5b2a5b0a5a675a07550a2605240a1a6b0b2a0a250a1306520b075a0756075a05260526570a250))).map Grid.toRows)
private def box12184_8_gram59_run0 : Option (Grid 12) := box12184_8_gram59_run0Rows.map Grid.ofRows
private theorem box12184_8_gram59_run0_eq : (box12184_8_gram53_right.bind (run row12184Orientation.signs 32 0xa07550a2a041a250a13040b6b0a5a07550a2a052605264b06520b6a7a2b5b2a5b0a5a675a07550a2605240a1a6b0b2a0a250a1306520b075a0756075a05260526570a250)) = box12184_8_gram59_run0 := by decide +kernel

private def box12184_8_gram59_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_8_gram59_run0.bind (run row12184Orientation.signs 2 0xa07550a2))).map Grid.toRows)
private def box12184_8_gram59_run32 : Option (Grid 12) := box12184_8_gram59_run32Rows.map Grid.ofRows
private theorem box12184_8_gram59_run32_eq : (box12184_8_gram59_run0.bind (run row12184Orientation.signs 2 0xa07550a2)) = box12184_8_gram59_run32 := by decide +kernel

private theorem box12184_8_gram59_run : box12184_8_gram53_right.bind (run row12184Orientation.signs 34 0xa07550a2a041a250a13040b6b0a5a07550a2a052605264b06520b6a7a2b5b2a5b0a5a675a07550a2605240a1a6b0b2a0a250a1306520b075a0756075a05260526570a250) = box12184_8_gram59_run32 :=
  run_from_eq row12184Orientation.signs 32 2 0xa07550a2a041a250a13040b6b0a5a07550a2a052605264b06520b6a7a2b5b2a5b0a5a675a07550a2605240a1a6b0b2a0a250a1306520b075a0756075a05260526570a250 box12184_8_gram59_run0_eq (box12184_8_gram59_run32_eq)

def box12184_8_gram59 : Tree 12 := .close 34 0xa07550a2a041a250a13040b6b0a5a07550a2a052605264b06520b6a7a2b5b2a5b0a5a675a07550a2605240a1a6b0b2a0a250a1306520b075a0756075a05260526570a250
private theorem box12184_8_gram59_checked : box12184_8_gram59.checkToFrom row12184Orientation.signs (fun _ => false) box12184_8_gram53_right = true :=
  Tree.checkToFrom_close_eq box12184_8_gram59_run (by decide +kernel)

def box12184_8_gram53 : Tree 12 := .split 9 0xa052605265206120a0756075605221505120 0 7 (139356356495551) box12184_8_gram54 box12184_8_gram59
private theorem box12184_8_gram53_checked : box12184_8_gram53.checkToFrom row12184Orientation.signs (fun _ => false) box12184_8_gram45_right = true :=
  Tree.checkToFrom_split_eq box12184_8_gram53_run box12184_8_gram53_left_eq box12184_8_gram53_right_eq box12184_8_gram54_checked box12184_8_gram59_checked

def box12184_8_gram45 : Tree 12 := .split 0 0x0 0 5 (184002584813056) box12184_8_gram46 box12184_8_gram53
private theorem box12184_8_gram45_checked : box12184_8_gram45.checkToFrom row12184Orientation.signs (fun _ => false) box12184_8_gram44_left = true :=
  Tree.checkToFrom_split_eq box12184_8_gram45_run box12184_8_gram45_left_eq box12184_8_gram45_right_eq box12184_8_gram46_checked box12184_8_gram53_checked

private def box12184_8_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_8_gram44_right.bind (run row12184Orientation.signs 32 0x109881b791b671b690b6b1968196b0968096b17687b591a461a490a48694403186b064b087a085a084a043a0b1a0b980a9806498b6a785b690b640b68496b0a5a675a07580a350a2a052605265324031a8b086b064b084a043a032a0b98063705360a250a13071306130431070ba86b9a3b7b6a790b640b6b986b0a5a675b3756375a07580a350a29062a052605240a186b064b063705360a250a130652070ba86b953b7b6a792b6b986b0a5a6756375a07580a3b3a250a2a052605240a186b0b2a032a06370a250a130652086b9b6a7b986b076b0a5a675a07550a2a052605286b0a2506520b6a7a675a07550a2a0526052a6b0a2506520b0a7b0a5a0755062a052605265206075))).map Grid.toRows)
private def box12184_8_gram60_run0 : Option (Grid 12) := box12184_8_gram60_run0Rows.map Grid.ofRows
private theorem box12184_8_gram60_run0_eq : (box12184_8_gram44_right.bind (run row12184Orientation.signs 32 0x109881b791b671b690b6b1968196b0968096b17687b591a461a490a48694403186b064b087a085a084a043a0b1a0b980a9806498b6a785b690b640b68496b0a5a675a07580a350a2a052605265324031a8b086b064b084a043a032a0b98063705360a250a13071306130431070ba86b9a3b7b6a790b640b6b986b0a5a675b3756375a07580a350a29062a052605240a186b064b063705360a250a130652070ba86b953b7b6a792b6b986b0a5a6756375a07580a3b3a250a2a052605240a186b0b2a032a06370a250a130652086b9b6a7b986b076b0a5a675a07550a2a052605286b0a2506520b6a7a675a07550a2a0526052a6b0a2506520b0a7b0a5a0755062a052605265206075)) = box12184_8_gram60_run0 := by decide +kernel

private def box12184_8_gram60_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_8_gram60_run0.bind (run row12184Orientation.signs 32 0x109881b791b671b690b6b1968196b0968096b17687b591a461a490a48694403186b064b087a085a084a043a0b1a0b980a9806498b6a785b690b640b68496b0a5a675a07580a350a2a052605265324031a8b086b064b084a043a032a0b98063705360a250a13071306130431070ba86b9a3b7b6a790b640b6b986b0a5a675b3756375a07580a350a29062a052605240a186b064b063705360a250a130652070ba86b953b7b6a792b6b986b0a5a6756375a07580a3b3a250a2a052605240a186b0b2a032a06370a250))).map Grid.toRows)
private def box12184_8_gram60_run32 : Option (Grid 12) := box12184_8_gram60_run32Rows.map Grid.ofRows
private theorem box12184_8_gram60_run32_eq : (box12184_8_gram60_run0.bind (run row12184Orientation.signs 32 0x109881b791b671b690b6b1968196b0968096b17687b591a461a490a48694403186b064b087a085a084a043a0b1a0b980a9806498b6a785b690b640b68496b0a5a675a07580a350a2a052605265324031a8b086b064b084a043a032a0b98063705360a250a13071306130431070ba86b9a3b7b6a790b640b6b986b0a5a675b3756375a07580a350a29062a052605240a186b064b063705360a250a130652070ba86b953b7b6a792b6b986b0a5a6756375a07580a3b3a250a2a052605240a186b0b2a032a06370a250)) = box12184_8_gram60_run32 := by decide +kernel

private def box12184_8_gram60_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_8_gram60_run32.bind (run row12184Orientation.signs 32 0x109881b791b671b690b6b1968196b0968096b17687b591a461a490a48694403186b064b087a085a084a043a0b1a0b980a9806498b6a785b690b640b68496b0a5a675a07580a350a2a052605265324031a8b086b064b084a043a032a0b98063705360a250a13071306130431070ba86b9a3b7b6a790b640b6b986b0a5a675b3756375a07580a350a2))).map Grid.toRows)
private def box12184_8_gram60_run64 : Option (Grid 12) := box12184_8_gram60_run64Rows.map Grid.ofRows
private theorem box12184_8_gram60_run64_eq : (box12184_8_gram60_run32.bind (run row12184Orientation.signs 32 0x109881b791b671b690b6b1968196b0968096b17687b591a461a490a48694403186b064b087a085a084a043a0b1a0b980a9806498b6a785b690b640b68496b0a5a675a07580a350a2a052605265324031a8b086b064b084a043a032a0b98063705360a250a13071306130431070ba86b9a3b7b6a790b640b6b986b0a5a675b3756375a07580a350a2)) = box12184_8_gram60_run64 := by decide +kernel

private def box12184_8_gram60_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_8_gram60_run64.bind (run row12184Orientation.signs 32 0x109881b791b671b690b6b1968196b0968096b17687b591a461a490a48694403186b064b087a085a084a043a0b1a0b980a9806498b6a785b690b640b68496b0a5a675a07580a350a2))).map Grid.toRows)
private def box12184_8_gram60_run96 : Option (Grid 12) := box12184_8_gram60_run96Rows.map Grid.ofRows
private theorem box12184_8_gram60_run96_eq : (box12184_8_gram60_run64.bind (run row12184Orientation.signs 32 0x109881b791b671b690b6b1968196b0968096b17687b591a461a490a48694403186b064b087a085a084a043a0b1a0b980a9806498b6a785b690b640b68496b0a5a675a07580a350a2)) = box12184_8_gram60_run96 := by decide +kernel

private def box12184_8_gram60_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_8_gram60_run96.bind (run row12184Orientation.signs 4 0x109881b791b671b6))).map Grid.toRows)
private def box12184_8_gram60_run128 : Option (Grid 12) := box12184_8_gram60_run128Rows.map Grid.ofRows
private theorem box12184_8_gram60_run128_eq : (box12184_8_gram60_run96.bind (run row12184Orientation.signs 4 0x109881b791b671b6)) = box12184_8_gram60_run128 := by decide +kernel

private theorem box12184_8_gram60_run : box12184_8_gram44_right.bind (run row12184Orientation.signs 132 0x109881b791b671b690b6b1968196b0968096b17687b591a461a490a48694403186b064b087a085a084a043a0b1a0b980a9806498b6a785b690b640b68496b0a5a675a07580a350a2a052605265324031a8b086b064b084a043a032a0b98063705360a250a13071306130431070ba86b9a3b7b6a790b640b6b986b0a5a675b3756375a07580a350a29062a052605240a186b064b063705360a250a130652070ba86b953b7b6a792b6b986b0a5a6756375a07580a3b3a250a2a052605240a186b0b2a032a06370a250a130652086b9b6a7b986b076b0a5a675a07550a2a052605286b0a2506520b6a7a675a07550a2a0526052a6b0a2506520b0a7b0a5a0755062a052605265206075) = box12184_8_gram60_run128 :=
  run_from_eq row12184Orientation.signs 32 100 0x109881b791b671b690b6b1968196b0968096b17687b591a461a490a48694403186b064b087a085a084a043a0b1a0b980a9806498b6a785b690b640b68496b0a5a675a07580a350a2a052605265324031a8b086b064b084a043a032a0b98063705360a250a13071306130431070ba86b9a3b7b6a790b640b6b986b0a5a675b3756375a07580a350a29062a052605240a186b064b063705360a250a130652070ba86b953b7b6a792b6b986b0a5a6756375a07580a3b3a250a2a052605240a186b0b2a032a06370a250a130652086b9b6a7b986b076b0a5a675a07550a2a052605286b0a2506520b6a7a675a07550a2a0526052a6b0a2506520b0a7b0a5a0755062a052605265206075 box12184_8_gram60_run0_eq (run_from_eq row12184Orientation.signs 32 68 0x109881b791b671b690b6b1968196b0968096b17687b591a461a490a48694403186b064b087a085a084a043a0b1a0b980a9806498b6a785b690b640b68496b0a5a675a07580a350a2a052605265324031a8b086b064b084a043a032a0b98063705360a250a13071306130431070ba86b9a3b7b6a790b640b6b986b0a5a675b3756375a07580a350a29062a052605240a186b064b063705360a250a130652070ba86b953b7b6a792b6b986b0a5a6756375a07580a3b3a250a2a052605240a186b0b2a032a06370a250 box12184_8_gram60_run32_eq (run_from_eq row12184Orientation.signs 32 36 0x109881b791b671b690b6b1968196b0968096b17687b591a461a490a48694403186b064b087a085a084a043a0b1a0b980a9806498b6a785b690b640b68496b0a5a675a07580a350a2a052605265324031a8b086b064b084a043a032a0b98063705360a250a13071306130431070ba86b9a3b7b6a790b640b6b986b0a5a675b3756375a07580a350a2 box12184_8_gram60_run64_eq (run_from_eq row12184Orientation.signs 32 4 0x109881b791b671b690b6b1968196b0968096b17687b591a461a490a48694403186b064b087a085a084a043a0b1a0b980a9806498b6a785b690b640b68496b0a5a675a07580a350a2 box12184_8_gram60_run96_eq (box12184_8_gram60_run128_eq))))

def box12184_8_gram60 : Tree 12 := .close 132 0x109881b791b671b690b6b1968196b0968096b17687b591a461a490a48694403186b064b087a085a084a043a0b1a0b980a9806498b6a785b690b640b68496b0a5a675a07580a350a2a052605265324031a8b086b064b084a043a032a0b98063705360a250a13071306130431070ba86b9a3b7b6a790b640b6b986b0a5a675b3756375a07580a350a29062a052605240a186b064b063705360a250a130652070ba86b953b7b6a792b6b986b0a5a6756375a07580a3b3a250a2a052605240a186b0b2a032a06370a250a130652086b9b6a7b986b076b0a5a675a07550a2a052605286b0a2506520b6a7a675a07550a2a0526052a6b0a2506520b0a7b0a5a0755062a052605265206075
private theorem box12184_8_gram60_checked : box12184_8_gram60.checkToFrom row12184Orientation.signs (fun _ => false) box12184_8_gram44_right = true :=
  Tree.checkToFrom_close_eq box12184_8_gram60_run (by decide +kernel)

def box12184_8_gram44 : Tree 12 := .split 0 0x0 0 7 (161879190041688) box12184_8_gram45 box12184_8_gram60
theorem box12184_8_gram44_checked : box12184_8_gram44.checkToFrom row12184Orientation.signs (fun _ => false) box12184_8_gram28_right = true :=
  Tree.checkToFrom_split_eq box12184_8_gram44_run box12184_8_gram44_left_eq box12184_8_gram44_right_eq box12184_8_gram45_checked box12184_8_gram60_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
