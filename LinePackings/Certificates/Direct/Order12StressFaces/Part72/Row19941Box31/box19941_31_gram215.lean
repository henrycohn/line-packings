module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box31.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box31.Bounds

/-! # Gram checks for row 19941 on coherence interval 31

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box19941_31_gram215_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram214_left.bind (run row19941Orientation.signs 1 0x4251))).map Grid.toRows)
private def box19941_31_gram215_run0 : Option (Grid 12) := box19941_31_gram215_run0Rows.map Grid.ofRows
private theorem box19941_31_gram215_run0_eq : (box19941_31_gram214_left.bind (run row19941Orientation.signs 1 0x4251)) = box19941_31_gram215_run0 := by decide +kernel

private theorem box19941_31_gram215_run : box19941_31_gram214_left.bind (run row19941Orientation.signs 1 0x4251) = box19941_31_gram215_run0 :=
  box19941_31_gram215_run0_eq

private def box19941_31_gram215_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram215_run0 0 0 1 11 (52835198318171) false).map Grid.toRows)
private def box19941_31_gram215_left : Option (Grid 12) := box19941_31_gram215_leftRows.map Grid.ofRows
private theorem box19941_31_gram215_left_eq : splitChild? row19941Orientation.signs box19941_31_gram215_run0 0 0 1 11 (52835198318171) false = box19941_31_gram215_left := by decide +kernel

private def box19941_31_gram215_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram215_run0 0 0 1 11 (52835198318171) true).map Grid.toRows)
private def box19941_31_gram215_right : Option (Grid 12) := box19941_31_gram215_rightRows.map Grid.ofRows
private theorem box19941_31_gram215_right_eq : splitChild? row19941Orientation.signs box19941_31_gram215_run0 0 0 1 11 (52835198318171) true = box19941_31_gram215_right := by decide +kernel

private def box19941_31_gram216_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram215_left.bind (run row19941Orientation.signs 1 0xb051))).map Grid.toRows)
private def box19941_31_gram216_run0 : Option (Grid 12) := box19941_31_gram216_run0Rows.map Grid.ofRows
private theorem box19941_31_gram216_run0_eq : (box19941_31_gram215_left.bind (run row19941Orientation.signs 1 0xb051)) = box19941_31_gram216_run0 := by decide +kernel

private theorem box19941_31_gram216_run : box19941_31_gram215_left.bind (run row19941Orientation.signs 1 0xb051) = box19941_31_gram216_run0 :=
  box19941_31_gram216_run0_eq

private def box19941_31_gram216_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram216_run0 0 0 3 11 (-97653386698534) false).map Grid.toRows)
private def box19941_31_gram216_left : Option (Grid 12) := box19941_31_gram216_leftRows.map Grid.ofRows
private theorem box19941_31_gram216_left_eq : splitChild? row19941Orientation.signs box19941_31_gram216_run0 0 0 3 11 (-97653386698534) false = box19941_31_gram216_left := by decide +kernel

private def box19941_31_gram216_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram216_run0 0 0 3 11 (-97653386698534) true).map Grid.toRows)
private def box19941_31_gram216_right : Option (Grid 12) := box19941_31_gram216_rightRows.map Grid.ofRows
private theorem box19941_31_gram216_right_eq : splitChild? row19941Orientation.signs box19941_31_gram216_run0 0 0 3 11 (-97653386698534) true = box19941_31_gram216_right := by decide +kernel

private theorem box19941_31_gram217_run : box19941_31_gram216_left.bind (run row19941Orientation.signs 0 0x0) = box19941_31_gram216_left :=
  run_from_zero row19941Orientation.signs 0 box19941_31_gram216_left

private def box19941_31_gram217_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram216_left 0 0 4 11 (52835198318171) false).map Grid.toRows)
private def box19941_31_gram217_left : Option (Grid 12) := box19941_31_gram217_leftRows.map Grid.ofRows
private theorem box19941_31_gram217_left_eq : splitChild? row19941Orientation.signs box19941_31_gram216_left 0 0 4 11 (52835198318171) false = box19941_31_gram217_left := by decide +kernel

private def box19941_31_gram217_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram216_left 0 0 4 11 (52835198318171) true).map Grid.toRows)
private def box19941_31_gram217_right : Option (Grid 12) := box19941_31_gram217_rightRows.map Grid.ofRows
private theorem box19941_31_gram217_right_eq : splitChild? row19941Orientation.signs box19941_31_gram216_left 0 0 4 11 (52835198318171) true = box19941_31_gram217_right := by decide +kernel

private theorem box19941_31_gram218_run : box19941_31_gram217_left.bind (run row19941Orientation.signs 0 0x0) = box19941_31_gram217_left :=
  run_from_zero row19941Orientation.signs 0 box19941_31_gram217_left

private def box19941_31_gram218_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram217_left 0 0 1 11 (41630651223080) false).map Grid.toRows)
private def box19941_31_gram218_left : Option (Grid 12) := box19941_31_gram218_leftRows.map Grid.ofRows
private theorem box19941_31_gram218_left_eq : splitChild? row19941Orientation.signs box19941_31_gram217_left 0 0 1 11 (41630651223080) false = box19941_31_gram218_left := by decide +kernel

private def box19941_31_gram218_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram217_left 0 0 1 11 (41630651223080) true).map Grid.toRows)
private def box19941_31_gram218_right : Option (Grid 12) := box19941_31_gram218_rightRows.map Grid.ofRows
private theorem box19941_31_gram218_right_eq : splitChild? row19941Orientation.signs box19941_31_gram217_left 0 0 1 11 (41630651223080) true = box19941_31_gram218_right := by decide +kernel

private def box19941_31_gram219_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram218_left.bind (run row19941Orientation.signs 8 0xb7a165716120a1b4605254b150b1b031))).map Grid.toRows)
private def box19941_31_gram219_run0 : Option (Grid 12) := box19941_31_gram219_run0Rows.map Grid.ofRows
private theorem box19941_31_gram219_run0_eq : (box19941_31_gram218_left.bind (run row19941Orientation.signs 8 0xb7a165716120a1b4605254b150b1b031)) = box19941_31_gram219_run0 := by decide +kernel

private theorem box19941_31_gram219_run : box19941_31_gram218_left.bind (run row19941Orientation.signs 8 0xb7a165716120a1b4605254b150b1b031) = box19941_31_gram219_run0 :=
  box19941_31_gram219_run0_eq

private def box19941_31_gram219_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram219_run0 0 0 3 11 (-108857933793625) false).map Grid.toRows)
private def box19941_31_gram219_left : Option (Grid 12) := box19941_31_gram219_leftRows.map Grid.ofRows
private theorem box19941_31_gram219_left_eq : splitChild? row19941Orientation.signs box19941_31_gram219_run0 0 0 3 11 (-108857933793625) false = box19941_31_gram219_left := by decide +kernel

private def box19941_31_gram219_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram219_run0 0 0 3 11 (-108857933793625) true).map Grid.toRows)
private def box19941_31_gram219_right : Option (Grid 12) := box19941_31_gram219_rightRows.map Grid.ofRows
private theorem box19941_31_gram219_right_eq : splitChild? row19941Orientation.signs box19941_31_gram219_run0 0 0 3 11 (-108857933793625) true = box19941_31_gram219_right := by decide +kernel

private def box19941_31_gram220_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram219_left.bind (run row19941Orientation.signs 15 0x2153b67161b032102153b65260525341b21050b481b343b140b1b671b031))).map Grid.toRows)
private def box19941_31_gram220_run0 : Option (Grid 12) := box19941_31_gram220_run0Rows.map Grid.ofRows
private theorem box19941_31_gram220_run0_eq : (box19941_31_gram219_left.bind (run row19941Orientation.signs 15 0x2153b67161b032102153b65260525341b21050b481b343b140b1b671b031)) = box19941_31_gram220_run0 := by decide +kernel

private theorem box19941_31_gram220_run : box19941_31_gram219_left.bind (run row19941Orientation.signs 15 0x2153b67161b032102153b65260525341b21050b481b343b140b1b671b031) = box19941_31_gram220_run0 :=
  box19941_31_gram220_run0_eq

private def box19941_31_gram220_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram220_run0 0 0 4 11 (41630651223080) false).map Grid.toRows)
private def box19941_31_gram220_left : Option (Grid 12) := box19941_31_gram220_leftRows.map Grid.ofRows
private theorem box19941_31_gram220_left_eq : splitChild? row19941Orientation.signs box19941_31_gram220_run0 0 0 4 11 (41630651223080) false = box19941_31_gram220_left := by decide +kernel

private def box19941_31_gram220_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram220_run0 0 0 4 11 (41630651223080) true).map Grid.toRows)
private def box19941_31_gram220_right : Option (Grid 12) := box19941_31_gram220_rightRows.map Grid.ofRows
private theorem box19941_31_gram220_right_eq : splitChild? row19941Orientation.signs box19941_31_gram220_run0 0 0 4 11 (41630651223080) true = box19941_31_gram220_right := by decide +kernel

private def box19941_31_gram221_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram220_left.bind (run row19941Orientation.signs 32 0x9043906293b86094b94392439043906260526532603263519031503164b061b0321093b82153b943924360526532534154ba50b49384918484b34253603254b163b143b140b1))).map Grid.toRows)
private def box19941_31_gram221_run0 : Option (Grid 12) := box19941_31_gram221_run0Rows.map Grid.ofRows
private theorem box19941_31_gram221_run0_eq : (box19941_31_gram220_left.bind (run row19941Orientation.signs 32 0x9043906293b86094b94392439043906260526532603263519031503164b061b0321093b82153b943924360526532534154ba50b49384918484b34253603254b163b143b140b1)) = box19941_31_gram221_run0 := by decide +kernel

private def box19941_31_gram221_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram221_run0.bind (run row19941Orientation.signs 3 0x9043906293b8))).map Grid.toRows)
private def box19941_31_gram221_run32 : Option (Grid 12) := box19941_31_gram221_run32Rows.map Grid.ofRows
private theorem box19941_31_gram221_run32_eq : (box19941_31_gram221_run0.bind (run row19941Orientation.signs 3 0x9043906293b8)) = box19941_31_gram221_run32 := by decide +kernel

private theorem box19941_31_gram221_run : box19941_31_gram220_left.bind (run row19941Orientation.signs 35 0x9043906293b86094b94392439043906260526532603263519031503164b061b0321093b82153b943924360526532534154ba50b49384918484b34253603254b163b143b140b1) = box19941_31_gram221_run32 :=
  run_from_eq row19941Orientation.signs 32 3 0x9043906293b86094b94392439043906260526532603263519031503164b061b0321093b82153b943924360526532534154ba50b49384918484b34253603254b163b143b140b1 box19941_31_gram221_run0_eq (box19941_31_gram221_run32_eq)

def box19941_31_gram221 : Tree 12 := .close 35 0x9043906293b86094b94392439043906260526532603263519031503164b061b0321093b82153b943924360526532534154ba50b49384918484b34253603254b163b143b140b1
private theorem box19941_31_gram221_checked : box19941_31_gram221.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram220_left = true :=
  Tree.checkToFrom_close_eq box19941_31_gram221_run (by decide +kernel)

private def box19941_31_gram222_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram220_right.bind (run row19941Orientation.signs 32 0x1093915395625362906265326351534161b0b6906390439092609340321093b860942153b9439043906264b0321093b860942153b94392439043906264b093b8b9439243603242b1b671903161b02130321093b842532153b9436052653263b1b7a15341543161b03210a1b450b49384918484b3b652603254b143b140b1b67161b02130b2103210))).map Grid.toRows)
private def box19941_31_gram222_run0 : Option (Grid 12) := box19941_31_gram222_run0Rows.map Grid.ofRows
private theorem box19941_31_gram222_run0_eq : (box19941_31_gram220_right.bind (run row19941Orientation.signs 32 0x1093915395625362906265326351534161b0b6906390439092609340321093b860942153b9439043906264b0321093b860942153b94392439043906264b093b8b9439243603242b1b671903161b02130321093b842532153b9436052653263b1b7a15341543161b03210a1b450b49384918484b3b652603254b143b140b1b67161b02130b2103210)) = box19941_31_gram222_run0 := by decide +kernel

private def box19941_31_gram222_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram222_run0.bind (run row19941Orientation.signs 32 0x1093915395625362906265326351534161b0b6906390439092609340321093b860942153b9439043906264b0321093b860942153b94392439043906264b093b8b9439243603242b1))).map Grid.toRows)
private def box19941_31_gram222_run32 : Option (Grid 12) := box19941_31_gram222_run32Rows.map Grid.ofRows
private theorem box19941_31_gram222_run32_eq : (box19941_31_gram222_run0.bind (run row19941Orientation.signs 32 0x1093915395625362906265326351534161b0b6906390439092609340321093b860942153b9439043906264b0321093b860942153b94392439043906264b093b8b9439243603242b1)) = box19941_31_gram222_run32 := by decide +kernel

private def box19941_31_gram222_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram222_run32.bind (run row19941Orientation.signs 4 0x1093915395625362))).map Grid.toRows)
private def box19941_31_gram222_run64 : Option (Grid 12) := box19941_31_gram222_run64Rows.map Grid.ofRows
private theorem box19941_31_gram222_run64_eq : (box19941_31_gram222_run32.bind (run row19941Orientation.signs 4 0x1093915395625362)) = box19941_31_gram222_run64 := by decide +kernel

private theorem box19941_31_gram222_run : box19941_31_gram220_right.bind (run row19941Orientation.signs 68 0x1093915395625362906265326351534161b0b6906390439092609340321093b860942153b9439043906264b0321093b860942153b94392439043906264b093b8b9439243603242b1b671903161b02130321093b842532153b9436052653263b1b7a15341543161b03210a1b450b49384918484b3b652603254b143b140b1b67161b02130b2103210) = box19941_31_gram222_run64 :=
  run_from_eq row19941Orientation.signs 32 36 0x1093915395625362906265326351534161b0b6906390439092609340321093b860942153b9439043906264b0321093b860942153b94392439043906264b093b8b9439243603242b1b671903161b02130321093b842532153b9436052653263b1b7a15341543161b03210a1b450b49384918484b3b652603254b143b140b1b67161b02130b2103210 box19941_31_gram222_run0_eq (run_from_eq row19941Orientation.signs 32 4 0x1093915395625362906265326351534161b0b6906390439092609340321093b860942153b9439043906264b0321093b860942153b94392439043906264b093b8b9439243603242b1 box19941_31_gram222_run32_eq (box19941_31_gram222_run64_eq))

def box19941_31_gram222 : Tree 12 := .close 68 0x1093915395625362906265326351534161b0b6906390439092609340321093b860942153b9439043906264b0321093b860942153b94392439043906264b093b8b9439243603242b1b671903161b02130321093b842532153b9436052653263b1b7a15341543161b03210a1b450b49384918484b3b652603254b143b140b1b67161b02130b2103210
private theorem box19941_31_gram222_checked : box19941_31_gram222.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram220_right = true :=
  Tree.checkToFrom_close_eq box19941_31_gram222_run (by decide +kernel)

def box19941_31_gram220 : Tree 12 := .split 15 0x2153b67161b032102153b65260525341b21050b481b343b140b1b671b031 4 11 (41630651223080) box19941_31_gram221 box19941_31_gram222
private theorem box19941_31_gram220_checked : box19941_31_gram220.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram219_left = true :=
  Tree.checkToFrom_split_eq box19941_31_gram220_run box19941_31_gram220_left_eq box19941_31_gram220_right_eq box19941_31_gram221_checked box19941_31_gram222_checked

private def box19941_31_gram223_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram219_right.bind (run row19941Orientation.signs 15 0x312032b521535362653232102153534121b0b253b05243b1b0316320b210))).map Grid.toRows)
private def box19941_31_gram223_run0 : Option (Grid 12) := box19941_31_gram223_run0Rows.map Grid.ofRows
private theorem box19941_31_gram223_run0_eq : (box19941_31_gram219_right.bind (run row19941Orientation.signs 15 0x312032b521535362653232102153534121b0b253b05243b1b0316320b210)) = box19941_31_gram223_run0 := by decide +kernel

private theorem box19941_31_gram223_run : box19941_31_gram219_right.bind (run row19941Orientation.signs 15 0x312032b521535362653232102153534121b0b253b05243b1b0316320b210) = box19941_31_gram223_run0 :=
  box19941_31_gram223_run0_eq

def box19941_31_gram223 : Tree 12 := .close 15 0x312032b521535362653232102153534121b0b253b05243b1b0316320b210
private theorem box19941_31_gram223_checked : box19941_31_gram223.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram219_right = true :=
  Tree.checkToFrom_close_eq box19941_31_gram223_run (by decide +kernel)

def box19941_31_gram219 : Tree 12 := .split 8 0xb7a165716120a1b4605254b150b1b031 3 11 (-108857933793625) box19941_31_gram220 box19941_31_gram223
private theorem box19941_31_gram219_checked : box19941_31_gram219.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram218_left = true :=
  Tree.checkToFrom_split_eq box19941_31_gram219_run box19941_31_gram219_left_eq box19941_31_gram219_right_eq box19941_31_gram220_checked box19941_31_gram223_checked

private def box19941_31_gram224_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram218_right.bind (run row19941Orientation.signs 32 0x634063203210649843b5869484b3b4532153536260526532603286b084b064b0b640632032102153605265326032b671803161b02150632053103210b7a481b32153b6526052653250b1b67143515341b73181b074306520b3104310b21050b454b143b170b140b1b051b031))).map Grid.toRows)
private def box19941_31_gram224_run0 : Option (Grid 12) := box19941_31_gram224_run0Rows.map Grid.ofRows
private theorem box19941_31_gram224_run0_eq : (box19941_31_gram218_right.bind (run row19941Orientation.signs 32 0x634063203210649843b5869484b3b4532153536260526532603286b084b064b0b640632032102153605265326032b671803161b02150632053103210b7a481b32153b6526052653250b1b67143515341b73181b074306520b3104310b21050b454b143b170b140b1b051b031)) = box19941_31_gram224_run0 := by decide +kernel

private def box19941_31_gram224_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram224_run0.bind (run row19941Orientation.signs 22 0x634063203210649843b5869484b3b4532153536260526532603286b084b064b0b64063203210215360526532))).map Grid.toRows)
private def box19941_31_gram224_run32 : Option (Grid 12) := box19941_31_gram224_run32Rows.map Grid.ofRows
private theorem box19941_31_gram224_run32_eq : (box19941_31_gram224_run0.bind (run row19941Orientation.signs 22 0x634063203210649843b5869484b3b4532153536260526532603286b084b064b0b64063203210215360526532)) = box19941_31_gram224_run32 := by decide +kernel

private theorem box19941_31_gram224_run : box19941_31_gram218_right.bind (run row19941Orientation.signs 54 0x634063203210649843b5869484b3b4532153536260526532603286b084b064b0b640632032102153605265326032b671803161b02150632053103210b7a481b32153b6526052653250b1b67143515341b73181b074306520b3104310b21050b454b143b170b140b1b051b031) = box19941_31_gram224_run32 :=
  run_from_eq row19941Orientation.signs 32 22 0x634063203210649843b5869484b3b4532153536260526532603286b084b064b0b640632032102153605265326032b671803161b02150632053103210b7a481b32153b6526052653250b1b67143515341b73181b074306520b3104310b21050b454b143b170b140b1b051b031 box19941_31_gram224_run0_eq (box19941_31_gram224_run32_eq)

def box19941_31_gram224 : Tree 12 := .close 54 0x634063203210649843b5869484b3b4532153536260526532603286b084b064b0b640632032102153605265326032b671803161b02150632053103210b7a481b32153b6526052653250b1b67143515341b73181b074306520b3104310b21050b454b143b170b140b1b051b031
private theorem box19941_31_gram224_checked : box19941_31_gram224.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram218_right = true :=
  Tree.checkToFrom_close_eq box19941_31_gram224_run (by decide +kernel)

def box19941_31_gram218 : Tree 12 := .split 0 0x0 1 11 (41630651223080) box19941_31_gram219 box19941_31_gram224
private theorem box19941_31_gram218_checked : box19941_31_gram218.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram217_left = true :=
  Tree.checkToFrom_split_eq box19941_31_gram218_run box19941_31_gram218_left_eq box19941_31_gram218_right_eq box19941_31_gram219_checked box19941_31_gram224_checked

private def box19941_31_gram225_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram217_right.bind (run row19941Orientation.signs 4 0x43baa3b1a051a1b4))).map Grid.toRows)
private def box19941_31_gram225_run0 : Option (Grid 12) := box19941_31_gram225_run0Rows.map Grid.ofRows
private theorem box19941_31_gram225_run0_eq : (box19941_31_gram217_right.bind (run row19941Orientation.signs 4 0x43baa3b1a051a1b4)) = box19941_31_gram225_run0 := by decide +kernel

private theorem box19941_31_gram225_run : box19941_31_gram217_right.bind (run row19941Orientation.signs 4 0x43baa3b1a051a1b4) = box19941_31_gram225_run0 :=
  box19941_31_gram225_run0_eq

private def box19941_31_gram225_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram225_run0 0 0 1 11 (41630651223080) false).map Grid.toRows)
private def box19941_31_gram225_left : Option (Grid 12) := box19941_31_gram225_leftRows.map Grid.ofRows
private theorem box19941_31_gram225_left_eq : splitChild? row19941Orientation.signs box19941_31_gram225_run0 0 0 1 11 (41630651223080) false = box19941_31_gram225_left := by decide +kernel

private def box19941_31_gram225_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram225_run0 0 0 1 11 (41630651223080) true).map Grid.toRows)
private def box19941_31_gram225_right : Option (Grid 12) := box19941_31_gram225_rightRows.map Grid.ofRows
private theorem box19941_31_gram225_right_eq : splitChild? row19941Orientation.signs box19941_31_gram225_run0 0 0 1 11 (41630651223080) true = box19941_31_gram225_right := by decide +kernel

private def box19941_31_gram226_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram225_left.bind (run row19941Orientation.signs 10 0xb052b2108143b052605254b143b150b1b251b031))).map Grid.toRows)
private def box19941_31_gram226_run0 : Option (Grid 12) := box19941_31_gram226_run0Rows.map Grid.ofRows
private theorem box19941_31_gram226_run0_eq : (box19941_31_gram225_left.bind (run row19941Orientation.signs 10 0xb052b2108143b052605254b143b150b1b251b031)) = box19941_31_gram226_run0 := by decide +kernel

private theorem box19941_31_gram226_run : box19941_31_gram225_left.bind (run row19941Orientation.signs 10 0xb052b2108143b052605254b143b150b1b251b031) = box19941_31_gram226_run0 :=
  box19941_31_gram226_run0_eq

private def box19941_31_gram226_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram226_run0 0 0 3 11 (-108857933793625) false).map Grid.toRows)
private def box19941_31_gram226_left : Option (Grid 12) := box19941_31_gram226_leftRows.map Grid.ofRows
private theorem box19941_31_gram226_left_eq : splitChild? row19941Orientation.signs box19941_31_gram226_run0 0 0 3 11 (-108857933793625) false = box19941_31_gram226_left := by decide +kernel

private def box19941_31_gram226_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram226_run0 0 0 3 11 (-108857933793625) true).map Grid.toRows)
private def box19941_31_gram226_right : Option (Grid 12) := box19941_31_gram226_rightRows.map Grid.ofRows
private theorem box19941_31_gram226_right_eq : splitChild? row19941Orientation.signs box19941_31_gram226_run0 0 0 3 11 (-108857933793625) true = box19941_31_gram226_right := by decide +kernel

private def box19941_31_gram227_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram226_left.bind (run row19941Orientation.signs 15 0x657161b063203210b67161b0b652803121b0b21081b34253b671b731b031))).map Grid.toRows)
private def box19941_31_gram227_run0 : Option (Grid 12) := box19941_31_gram227_run0Rows.map Grid.ofRows
private theorem box19941_31_gram227_run0_eq : (box19941_31_gram226_left.bind (run row19941Orientation.signs 15 0x657161b063203210b67161b0b652803121b0b21081b34253b671b731b031)) = box19941_31_gram227_run0 := by decide +kernel

private theorem box19941_31_gram227_run : box19941_31_gram226_left.bind (run row19941Orientation.signs 15 0x657161b063203210b67161b0b652803121b0b21081b34253b671b731b031) = box19941_31_gram227_run0 :=
  box19941_31_gram227_run0_eq

private def box19941_31_gram227_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram227_run0 0 0 4 11 (64039745413261) false).map Grid.toRows)
private def box19941_31_gram227_left : Option (Grid 12) := box19941_31_gram227_leftRows.map Grid.ofRows
private theorem box19941_31_gram227_left_eq : splitChild? row19941Orientation.signs box19941_31_gram227_run0 0 0 4 11 (64039745413261) false = box19941_31_gram227_left := by decide +kernel

private def box19941_31_gram227_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram227_run0 0 0 4 11 (64039745413261) true).map Grid.toRows)
private def box19941_31_gram227_right : Option (Grid 12) := box19941_31_gram227_rightRows.map Grid.ofRows
private theorem box19941_31_gram227_right_eq : splitChild? row19941Orientation.signs box19941_31_gram227_run0 0 0 4 11 (64039745413261) true = box19941_31_gram227_right := by decide +kernel

private def box19941_31_gram228_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram227_left.bind (run row19941Orientation.signs 32 0x53626532321063942153536293b863946490b940643093b863a7609490439062a690b940a9406430632093b86094b9439043906264b093b86094b94390439062b67164b061b093b8b94392436032b67161b0324093b8b94393b890834253b943603293b8b94393b8b94360526532a3b1b7a153413240a1b4a0b450b4938484b3425354b143b142b140b1))).map Grid.toRows)
private def box19941_31_gram228_run0 : Option (Grid 12) := box19941_31_gram228_run0Rows.map Grid.ofRows
private theorem box19941_31_gram228_run0_eq : (box19941_31_gram227_left.bind (run row19941Orientation.signs 32 0x53626532321063942153536293b863946490b940643093b863a7609490439062a690b940a9406430632093b86094b9439043906264b093b86094b94390439062b67164b061b093b8b94392436032b67161b0324093b8b94393b890834253b943603293b8b94393b8b94360526532a3b1b7a153413240a1b4a0b450b4938484b3425354b143b142b140b1)) = box19941_31_gram228_run0 := by decide +kernel

private def box19941_31_gram228_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram228_run0.bind (run row19941Orientation.signs 32 0x53626532321063942153536293b863946490b940643093b863a7609490439062a690b940a9406430632093b86094b9439043906264b093b86094b94390439062b67164b061b093b8b943))).map Grid.toRows)
private def box19941_31_gram228_run32 : Option (Grid 12) := box19941_31_gram228_run32Rows.map Grid.ofRows
private theorem box19941_31_gram228_run32_eq : (box19941_31_gram228_run0.bind (run row19941Orientation.signs 32 0x53626532321063942153536293b863946490b940643093b863a7609490439062a690b940a9406430632093b86094b9439043906264b093b86094b94390439062b67164b061b093b8b943)) = box19941_31_gram228_run32 := by decide +kernel

private def box19941_31_gram228_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram228_run32.bind (run row19941Orientation.signs 5 0x53626532321063942153))).map Grid.toRows)
private def box19941_31_gram228_run64 : Option (Grid 12) := box19941_31_gram228_run64Rows.map Grid.ofRows
private theorem box19941_31_gram228_run64_eq : (box19941_31_gram228_run32.bind (run row19941Orientation.signs 5 0x53626532321063942153)) = box19941_31_gram228_run64 := by decide +kernel

private theorem box19941_31_gram228_run : box19941_31_gram227_left.bind (run row19941Orientation.signs 69 0x53626532321063942153536293b863946490b940643093b863a7609490439062a690b940a9406430632093b86094b9439043906264b093b86094b94390439062b67164b061b093b8b94392436032b67161b0324093b8b94393b890834253b943603293b8b94393b8b94360526532a3b1b7a153413240a1b4a0b450b4938484b3425354b143b142b140b1) = box19941_31_gram228_run64 :=
  run_from_eq row19941Orientation.signs 32 37 0x53626532321063942153536293b863946490b940643093b863a7609490439062a690b940a9406430632093b86094b9439043906264b093b86094b94390439062b67164b061b093b8b94392436032b67161b0324093b8b94393b890834253b943603293b8b94393b8b94360526532a3b1b7a153413240a1b4a0b450b4938484b3425354b143b142b140b1 box19941_31_gram228_run0_eq (run_from_eq row19941Orientation.signs 32 5 0x53626532321063942153536293b863946490b940643093b863a7609490439062a690b940a9406430632093b86094b9439043906264b093b86094b94390439062b67164b061b093b8b943 box19941_31_gram228_run32_eq (box19941_31_gram228_run64_eq))

def box19941_31_gram228 : Tree 12 := .close 69 0x53626532321063942153536293b863946490b940643093b863a7609490439062a690b940a9406430632093b86094b9439043906264b093b86094b94390439062b67164b061b093b8b94392436032b67161b0324093b8b94393b890834253b943603293b8b94393b8b94360526532a3b1b7a153413240a1b4a0b450b4938484b3425354b143b142b140b1
private theorem box19941_31_gram228_checked : box19941_31_gram228.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram227_left = true :=
  Tree.checkToFrom_close_eq box19941_31_gram228_run (by decide +kernel)

private def box19941_31_gram229_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram227_right.bind (run row19941Orientation.signs 7 0x324042533240425354b143b140b1))).map Grid.toRows)
private def box19941_31_gram229_run0 : Option (Grid 12) := box19941_31_gram229_run0Rows.map Grid.ofRows
private theorem box19941_31_gram229_run0_eq : (box19941_31_gram227_right.bind (run row19941Orientation.signs 7 0x324042533240425354b143b140b1)) = box19941_31_gram229_run0 := by decide +kernel

private theorem box19941_31_gram229_run : box19941_31_gram227_right.bind (run row19941Orientation.signs 7 0x324042533240425354b143b140b1) = box19941_31_gram229_run0 :=
  box19941_31_gram229_run0_eq

private def box19941_31_gram229_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram229_run0 0 0 4 11 (69642018960806) false).map Grid.toRows)
private def box19941_31_gram229_left : Option (Grid 12) := box19941_31_gram229_leftRows.map Grid.ofRows
private theorem box19941_31_gram229_left_eq : splitChild? row19941Orientation.signs box19941_31_gram229_run0 0 0 4 11 (69642018960806) false = box19941_31_gram229_left := by decide +kernel

private def box19941_31_gram229_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram229_run0 0 0 4 11 (69642018960806) true).map Grid.toRows)
private def box19941_31_gram229_right : Option (Grid 12) := box19941_31_gram229_rightRows.map Grid.ofRows
private theorem box19941_31_gram229_right_eq : splitChild? row19941Orientation.signs box19941_31_gram229_run0 0 0 4 11 (69642018960806) true = box19941_31_gram229_right := by decide +kernel

private def box19941_31_gram230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram229_left.bind (run row19941Orientation.signs 32 0xb690b980b94060b9904380439062b652b052b6a14051503161b0a6908490b980b940a940934093b86094b253b9439243904353629062b05240b1321093b86094b2532153b9439243904353629062b052603242b12130321093b89083b253425361532153b9439243536242b13240643021306320b21093b842532153b9435362605265326032b941534150413240a1b4a0b450b49384918484b34253914354b143b142b140b1))).map Grid.toRows)
private def box19941_31_gram230_run0 : Option (Grid 12) := box19941_31_gram230_run0Rows.map Grid.ofRows
private theorem box19941_31_gram230_run0_eq : (box19941_31_gram229_left.bind (run row19941Orientation.signs 32 0xb690b980b94060b9904380439062b652b052b6a14051503161b0a6908490b980b940a940934093b86094b253b9439243904353629062b05240b1321093b86094b2532153b9439243904353629062b052603242b12130321093b89083b253425361532153b9439243536242b13240643021306320b21093b842532153b9435362605265326032b941534150413240a1b4a0b450b49384918484b34253914354b143b142b140b1)) = box19941_31_gram230_run0 := by decide +kernel

private def box19941_31_gram230_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram230_run0.bind (run row19941Orientation.signs 32 0xb690b980b94060b9904380439062b652b052b6a14051503161b0a6908490b980b940a940934093b86094b253b9439243904353629062b05240b1321093b86094b2532153b9439243904353629062b052603242b12130321093b89083b253425361532153b943))).map Grid.toRows)
private def box19941_31_gram230_run32 : Option (Grid 12) := box19941_31_gram230_run32Rows.map Grid.ofRows
private theorem box19941_31_gram230_run32_eq : (box19941_31_gram230_run0.bind (run row19941Orientation.signs 32 0xb690b980b94060b9904380439062b652b052b6a14051503161b0a6908490b980b940a940934093b86094b253b9439243904353629062b05240b1321093b86094b2532153b9439243904353629062b052603242b12130321093b89083b253425361532153b943)) = box19941_31_gram230_run32 := by decide +kernel

private def box19941_31_gram230_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram230_run32.bind (run row19941Orientation.signs 19 0xb690b980b94060b9904380439062b652b052b6a14051503161b0a6908490b980b940a9409340))).map Grid.toRows)
private def box19941_31_gram230_run64 : Option (Grid 12) := box19941_31_gram230_run64Rows.map Grid.ofRows
private theorem box19941_31_gram230_run64_eq : (box19941_31_gram230_run32.bind (run row19941Orientation.signs 19 0xb690b980b94060b9904380439062b652b052b6a14051503161b0a6908490b980b940a9409340)) = box19941_31_gram230_run64 := by decide +kernel

private theorem box19941_31_gram230_run : box19941_31_gram229_left.bind (run row19941Orientation.signs 83 0xb690b980b94060b9904380439062b652b052b6a14051503161b0a6908490b980b940a940934093b86094b253b9439243904353629062b05240b1321093b86094b2532153b9439243904353629062b052603242b12130321093b89083b253425361532153b9439243536242b13240643021306320b21093b842532153b9435362605265326032b941534150413240a1b4a0b450b49384918484b34253914354b143b142b140b1) = box19941_31_gram230_run64 :=
  run_from_eq row19941Orientation.signs 32 51 0xb690b980b94060b9904380439062b652b052b6a14051503161b0a6908490b980b940a940934093b86094b253b9439243904353629062b05240b1321093b86094b2532153b9439243904353629062b052603242b12130321093b89083b253425361532153b9439243536242b13240643021306320b21093b842532153b9435362605265326032b941534150413240a1b4a0b450b49384918484b34253914354b143b142b140b1 box19941_31_gram230_run0_eq (run_from_eq row19941Orientation.signs 32 19 0xb690b980b94060b9904380439062b652b052b6a14051503161b0a6908490b980b940a940934093b86094b253b9439243904353629062b05240b1321093b86094b2532153b9439243904353629062b052603242b12130321093b89083b253425361532153b943 box19941_31_gram230_run32_eq (box19941_31_gram230_run64_eq))

def box19941_31_gram230 : Tree 12 := .close 83 0xb690b980b94060b9904380439062b652b052b6a14051503161b0a6908490b980b940a940934093b86094b253b9439243904353629062b05240b1321093b86094b2532153b9439243904353629062b052603242b12130321093b89083b253425361532153b9439243536242b13240643021306320b21093b842532153b9435362605265326032b941534150413240a1b4a0b450b49384918484b34253914354b143b142b140b1
private theorem box19941_31_gram230_checked : box19941_31_gram230.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram229_left = true :=
  Tree.checkToFrom_close_eq box19941_31_gram230_run (by decide +kernel)

private def box19941_31_gram231_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram229_right.bind (run row19941Orientation.signs 32 0xb25353625341321043b5215353622130321021535362213032102153536232402130321042532153536240b154313240213042535362b052543150313240b210425321535362324042535362653253413240425354b143b140b1))).map Grid.toRows)
private def box19941_31_gram231_run0 : Option (Grid 12) := box19941_31_gram231_run0Rows.map Grid.ofRows
private theorem box19941_31_gram231_run0_eq : (box19941_31_gram229_right.bind (run row19941Orientation.signs 32 0xb25353625341321043b5215353622130321021535362213032102153536232402130321042532153536240b154313240213042535362b052543150313240b210425321535362324042535362653253413240425354b143b140b1)) = box19941_31_gram231_run0 := by decide +kernel

private def box19941_31_gram231_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram231_run0.bind (run row19941Orientation.signs 13 0xb25353625341321043b521535362213032102153536221303210))).map Grid.toRows)
private def box19941_31_gram231_run32 : Option (Grid 12) := box19941_31_gram231_run32Rows.map Grid.ofRows
private theorem box19941_31_gram231_run32_eq : (box19941_31_gram231_run0.bind (run row19941Orientation.signs 13 0xb25353625341321043b521535362213032102153536221303210)) = box19941_31_gram231_run32 := by decide +kernel

private theorem box19941_31_gram231_run : box19941_31_gram229_right.bind (run row19941Orientation.signs 45 0xb25353625341321043b5215353622130321021535362213032102153536232402130321042532153536240b154313240213042535362b052543150313240b210425321535362324042535362653253413240425354b143b140b1) = box19941_31_gram231_run32 :=
  run_from_eq row19941Orientation.signs 32 13 0xb25353625341321043b5215353622130321021535362213032102153536232402130321042532153536240b154313240213042535362b052543150313240b210425321535362324042535362653253413240425354b143b140b1 box19941_31_gram231_run0_eq (box19941_31_gram231_run32_eq)

def box19941_31_gram231 : Tree 12 := .close 45 0xb25353625341321043b5215353622130321021535362213032102153536232402130321042532153536240b154313240213042535362b052543150313240b210425321535362324042535362653253413240425354b143b140b1
private theorem box19941_31_gram231_checked : box19941_31_gram231.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram229_right = true :=
  Tree.checkToFrom_close_eq box19941_31_gram231_run (by decide +kernel)

def box19941_31_gram229 : Tree 12 := .split 7 0x324042533240425354b143b140b1 4 11 (69642018960806) box19941_31_gram230 box19941_31_gram231
private theorem box19941_31_gram229_checked : box19941_31_gram229.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram227_right = true :=
  Tree.checkToFrom_split_eq box19941_31_gram229_run box19941_31_gram229_left_eq box19941_31_gram229_right_eq box19941_31_gram230_checked box19941_31_gram231_checked

def box19941_31_gram227 : Tree 12 := .split 15 0x657161b063203210b67161b0b652803121b0b21081b34253b671b731b031 4 11 (64039745413261) box19941_31_gram228 box19941_31_gram229
private theorem box19941_31_gram227_checked : box19941_31_gram227.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram226_left = true :=
  Tree.checkToFrom_split_eq box19941_31_gram227_run box19941_31_gram227_left_eq box19941_31_gram227_right_eq box19941_31_gram228_checked box19941_31_gram229_checked

private def box19941_31_gram232_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram226_right.bind (run row19941Orientation.signs 18 0x32512130321032b5215353626532532121b0632032102153b052325121b0b25353b1b031))).map Grid.toRows)
private def box19941_31_gram232_run0 : Option (Grid 12) := box19941_31_gram232_run0Rows.map Grid.ofRows
private theorem box19941_31_gram232_run0_eq : (box19941_31_gram226_right.bind (run row19941Orientation.signs 18 0x32512130321032b5215353626532532121b0632032102153b052325121b0b25353b1b031)) = box19941_31_gram232_run0 := by decide +kernel

private theorem box19941_31_gram232_run : box19941_31_gram226_right.bind (run row19941Orientation.signs 18 0x32512130321032b5215353626532532121b0632032102153b052325121b0b25353b1b031) = box19941_31_gram232_run0 :=
  box19941_31_gram232_run0_eq

def box19941_31_gram232 : Tree 12 := .close 18 0x32512130321032b5215353626532532121b0632032102153b052325121b0b25353b1b031
private theorem box19941_31_gram232_checked : box19941_31_gram232.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram226_right = true :=
  Tree.checkToFrom_close_eq box19941_31_gram232_run (by decide +kernel)

def box19941_31_gram226 : Tree 12 := .split 10 0xb052b2108143b052605254b143b150b1b251b031 3 11 (-108857933793625) box19941_31_gram227 box19941_31_gram232
private theorem box19941_31_gram226_checked : box19941_31_gram226.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram225_left = true :=
  Tree.checkToFrom_split_eq box19941_31_gram226_run box19941_31_gram226_left_eq box19941_31_gram226_right_eq box19941_31_gram227_checked box19941_31_gram232_checked

private def box19941_31_gram233_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram225_right.bind (run row19941Orientation.signs 17 0x543143b55362321021532150652053103210215350b1534150b454b143b1b051b031))).map Grid.toRows)
private def box19941_31_gram233_run0 : Option (Grid 12) := box19941_31_gram233_run0Rows.map Grid.ofRows
private theorem box19941_31_gram233_run0_eq : (box19941_31_gram225_right.bind (run row19941Orientation.signs 17 0x543143b55362321021532150652053103210215350b1534150b454b143b1b051b031)) = box19941_31_gram233_run0 := by decide +kernel

private theorem box19941_31_gram233_run : box19941_31_gram225_right.bind (run row19941Orientation.signs 17 0x543143b55362321021532150652053103210215350b1534150b454b143b1b051b031) = box19941_31_gram233_run0 :=
  box19941_31_gram233_run0_eq

def box19941_31_gram233 : Tree 12 := .close 17 0x543143b55362321021532150652053103210215350b1534150b454b143b1b051b031
private theorem box19941_31_gram233_checked : box19941_31_gram233.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram225_right = true :=
  Tree.checkToFrom_close_eq box19941_31_gram233_run (by decide +kernel)

def box19941_31_gram225 : Tree 12 := .split 4 0x43baa3b1a051a1b4 1 11 (41630651223080) box19941_31_gram226 box19941_31_gram233
private theorem box19941_31_gram225_checked : box19941_31_gram225.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram217_right = true :=
  Tree.checkToFrom_split_eq box19941_31_gram225_run box19941_31_gram225_left_eq box19941_31_gram225_right_eq box19941_31_gram226_checked box19941_31_gram233_checked

def box19941_31_gram217 : Tree 12 := .split 0 0x0 4 11 (52835198318171) box19941_31_gram218 box19941_31_gram225
private theorem box19941_31_gram217_checked : box19941_31_gram217.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram216_left = true :=
  Tree.checkToFrom_split_eq box19941_31_gram217_run box19941_31_gram217_left_eq box19941_31_gram217_right_eq box19941_31_gram218_checked box19941_31_gram225_checked

private def box19941_31_gram234_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram216_right.bind (run row19941Orientation.signs 6 0xb3523251213032b5b253b231))).map Grid.toRows)
private def box19941_31_gram234_run0 : Option (Grid 12) := box19941_31_gram234_run0Rows.map Grid.ofRows
private theorem box19941_31_gram234_run0_eq : (box19941_31_gram216_right.bind (run row19941Orientation.signs 6 0xb3523251213032b5b253b231)) = box19941_31_gram234_run0 := by decide +kernel

private theorem box19941_31_gram234_run : box19941_31_gram216_right.bind (run row19941Orientation.signs 6 0xb3523251213032b5b253b231) = box19941_31_gram234_run0 :=
  box19941_31_gram234_run0_eq

def box19941_31_gram234 : Tree 12 := .close 6 0xb3523251213032b5b253b231
private theorem box19941_31_gram234_checked : box19941_31_gram234.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram216_right = true :=
  Tree.checkToFrom_close_eq box19941_31_gram234_run (by decide +kernel)

def box19941_31_gram216 : Tree 12 := .split 1 0xb051 3 11 (-97653386698534) box19941_31_gram217 box19941_31_gram234
private theorem box19941_31_gram216_checked : box19941_31_gram216.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram215_left = true :=
  Tree.checkToFrom_split_eq box19941_31_gram216_run box19941_31_gram216_left_eq box19941_31_gram216_right_eq box19941_31_gram217_checked box19941_31_gram234_checked

private theorem box19941_31_gram235_run : box19941_31_gram215_right.bind (run row19941Orientation.signs 0 0x0) = box19941_31_gram215_right :=
  run_from_zero row19941Orientation.signs 0 box19941_31_gram215_right

private def box19941_31_gram235_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram215_right 0 0 3 11 (-97653386698534) false).map Grid.toRows)
private def box19941_31_gram235_left : Option (Grid 12) := box19941_31_gram235_leftRows.map Grid.ofRows
private theorem box19941_31_gram235_left_eq : splitChild? row19941Orientation.signs box19941_31_gram215_right 0 0 3 11 (-97653386698534) false = box19941_31_gram235_left := by decide +kernel

private def box19941_31_gram235_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram215_right 0 0 3 11 (-97653386698534) true).map Grid.toRows)
private def box19941_31_gram235_right : Option (Grid 12) := box19941_31_gram235_rightRows.map Grid.ofRows
private theorem box19941_31_gram235_right_eq : splitChild? row19941Orientation.signs box19941_31_gram215_right 0 0 3 11 (-97653386698534) true = box19941_31_gram235_right := by decide +kernel

private theorem box19941_31_gram236_run : box19941_31_gram235_left.bind (run row19941Orientation.signs 0 0x0) = box19941_31_gram235_left :=
  run_from_zero row19941Orientation.signs 0 box19941_31_gram235_left

private def box19941_31_gram236_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram235_left 0 0 4 11 (52835198318171) false).map Grid.toRows)
private def box19941_31_gram236_left : Option (Grid 12) := box19941_31_gram236_leftRows.map Grid.ofRows
private theorem box19941_31_gram236_left_eq : splitChild? row19941Orientation.signs box19941_31_gram235_left 0 0 4 11 (52835198318171) false = box19941_31_gram236_left := by decide +kernel

private def box19941_31_gram236_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram235_left 0 0 4 11 (52835198318171) true).map Grid.toRows)
private def box19941_31_gram236_right : Option (Grid 12) := box19941_31_gram236_rightRows.map Grid.ofRows
private theorem box19941_31_gram236_right_eq : splitChild? row19941Orientation.signs box19941_31_gram235_left 0 0 4 11 (52835198318171) true = box19941_31_gram236_right := by decide +kernel

private def box19941_31_gram237_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram236_left.bind (run row19941Orientation.signs 1 0x43ba))).map Grid.toRows)
private def box19941_31_gram237_run0 : Option (Grid 12) := box19941_31_gram237_run0Rows.map Grid.ofRows
private theorem box19941_31_gram237_run0_eq : (box19941_31_gram236_left.bind (run row19941Orientation.signs 1 0x43ba)) = box19941_31_gram237_run0 := by decide +kernel

private theorem box19941_31_gram237_run : box19941_31_gram236_left.bind (run row19941Orientation.signs 1 0x43ba) = box19941_31_gram237_run0 :=
  box19941_31_gram237_run0_eq

private def box19941_31_gram237_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram237_run0 0 0 1 11 (64039745413261) false).map Grid.toRows)
private def box19941_31_gram237_left : Option (Grid 12) := box19941_31_gram237_leftRows.map Grid.ofRows
private theorem box19941_31_gram237_left_eq : splitChild? row19941Orientation.signs box19941_31_gram237_run0 0 0 1 11 (64039745413261) false = box19941_31_gram237_left := by decide +kernel

private def box19941_31_gram237_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram237_run0 0 0 1 11 (64039745413261) true).map Grid.toRows)
private def box19941_31_gram237_right : Option (Grid 12) := box19941_31_gram237_rightRows.map Grid.ofRows
private theorem box19941_31_gram237_right_eq : splitChild? row19941Orientation.signs box19941_31_gram237_run0 0 0 1 11 (64039745413261) true = box19941_31_gram237_right := by decide +kernel

private def box19941_31_gram238_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram237_left.bind (run row19941Orientation.signs 14 0x5362653263203210215353b12150b310531050b1b031b04343b1b051))).map Grid.toRows)
private def box19941_31_gram238_run0 : Option (Grid 12) := box19941_31_gram238_run0Rows.map Grid.ofRows
private theorem box19941_31_gram238_run0_eq : (box19941_31_gram237_left.bind (run row19941Orientation.signs 14 0x5362653263203210215353b12150b310531050b1b031b04343b1b051)) = box19941_31_gram238_run0 := by decide +kernel

private theorem box19941_31_gram238_run : box19941_31_gram237_left.bind (run row19941Orientation.signs 14 0x5362653263203210215353b12150b310531050b1b031b04343b1b051) = box19941_31_gram238_run0 :=
  box19941_31_gram238_run0_eq

def box19941_31_gram238 : Tree 12 := .close 14 0x5362653263203210215353b12150b310531050b1b031b04343b1b051
private theorem box19941_31_gram238_checked : box19941_31_gram238.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram237_left = true :=
  Tree.checkToFrom_close_eq box19941_31_gram238_run (by decide +kernel)

private def box19941_31_gram239_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram237_right.bind (run row19941Orientation.signs 30 0x2153b652605265326032b671b730632061203210b7a4215360526532b25184b0743065206320605270b150b140b143515341b031b04354b143b1b051))).map Grid.toRows)
private def box19941_31_gram239_run0 : Option (Grid 12) := box19941_31_gram239_run0Rows.map Grid.ofRows
private theorem box19941_31_gram239_run0_eq : (box19941_31_gram237_right.bind (run row19941Orientation.signs 30 0x2153b652605265326032b671b730632061203210b7a4215360526532b25184b0743065206320605270b150b140b143515341b031b04354b143b1b051)) = box19941_31_gram239_run0 := by decide +kernel

private theorem box19941_31_gram239_run : box19941_31_gram237_right.bind (run row19941Orientation.signs 30 0x2153b652605265326032b671b730632061203210b7a4215360526532b25184b0743065206320605270b150b140b143515341b031b04354b143b1b051) = box19941_31_gram239_run0 :=
  box19941_31_gram239_run0_eq

private def box19941_31_gram239_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram239_run0 0 0 3 11 (-108857933793625) false).map Grid.toRows)
private def box19941_31_gram239_left : Option (Grid 12) := box19941_31_gram239_leftRows.map Grid.ofRows
private theorem box19941_31_gram239_left_eq : splitChild? row19941Orientation.signs box19941_31_gram239_run0 0 0 3 11 (-108857933793625) false = box19941_31_gram239_left := by decide +kernel

private def box19941_31_gram239_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram239_run0 0 0 3 11 (-108857933793625) true).map Grid.toRows)
private def box19941_31_gram239_right : Option (Grid 12) := box19941_31_gram239_rightRows.map Grid.ofRows
private theorem box19941_31_gram239_right_eq : splitChild? row19941Orientation.signs box19941_31_gram239_run0 0 0 3 11 (-108857933793625) true = box19941_31_gram239_right := by decide +kernel

private def box19941_31_gram240_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram239_left.bind (run row19941Orientation.signs 32 0xb21021b5b265b640b63060b460526532635164b0b6806130321060b486942153b652605265326351b25164b061b0b6802130321060b4869460526532635184b064b061b0b680869480b3b65260526532b25164b0213063203210))).map Grid.toRows)
private def box19941_31_gram240_run0 : Option (Grid 12) := box19941_31_gram240_run0Rows.map Grid.ofRows
private theorem box19941_31_gram240_run0_eq : (box19941_31_gram239_left.bind (run row19941Orientation.signs 32 0xb21021b5b265b640b63060b460526532635164b0b6806130321060b486942153b652605265326351b25164b061b0b6802130321060b4869460526532635184b064b061b0b680869480b3b65260526532b25164b0213063203210)) = box19941_31_gram240_run0 := by decide +kernel

private def box19941_31_gram240_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram240_run0.bind (run row19941Orientation.signs 13 0xb21021b5b265b640b63060b460526532635164b0b68061303210))).map Grid.toRows)
private def box19941_31_gram240_run32 : Option (Grid 12) := box19941_31_gram240_run32Rows.map Grid.ofRows
private theorem box19941_31_gram240_run32_eq : (box19941_31_gram240_run0.bind (run row19941Orientation.signs 13 0xb21021b5b265b640b63060b460526532635164b0b68061303210)) = box19941_31_gram240_run32 := by decide +kernel

private theorem box19941_31_gram240_run : box19941_31_gram239_left.bind (run row19941Orientation.signs 45 0xb21021b5b265b640b63060b460526532635164b0b6806130321060b486942153b652605265326351b25164b061b0b6802130321060b4869460526532635184b064b061b0b680869480b3b65260526532b25164b0213063203210) = box19941_31_gram240_run32 :=
  run_from_eq row19941Orientation.signs 32 13 0xb21021b5b265b640b63060b460526532635164b0b6806130321060b486942153b652605265326351b25164b061b0b6802130321060b4869460526532635184b064b061b0b680869480b3b65260526532b25164b0213063203210 box19941_31_gram240_run0_eq (box19941_31_gram240_run32_eq)

def box19941_31_gram240 : Tree 12 := .close 45 0xb21021b5b265b640b63060b460526532635164b0b6806130321060b486942153b652605265326351b25164b061b0b6802130321060b4869460526532635184b064b061b0b680869480b3b65260526532b25164b0213063203210
private theorem box19941_31_gram240_checked : box19941_31_gram240.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram239_left = true :=
  Tree.checkToFrom_close_eq box19941_31_gram240_run (by decide +kernel)

private def box19941_31_gram241_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram239_right.bind (run row19941Orientation.signs 1 0x10b3))).map Grid.toRows)
private def box19941_31_gram241_run0 : Option (Grid 12) := box19941_31_gram241_run0Rows.map Grid.ofRows
private theorem box19941_31_gram241_run0_eq : (box19941_31_gram239_right.bind (run row19941Orientation.signs 1 0x10b3)) = box19941_31_gram241_run0 := by decide +kernel

private theorem box19941_31_gram241_run : box19941_31_gram239_right.bind (run row19941Orientation.signs 1 0x10b3) = box19941_31_gram241_run0 :=
  box19941_31_gram241_run0_eq

def box19941_31_gram241 : Tree 12 := .close 1 0x10b3
private theorem box19941_31_gram241_checked : box19941_31_gram241.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram239_right = true :=
  Tree.checkToFrom_close_eq box19941_31_gram241_run (by decide +kernel)

def box19941_31_gram239 : Tree 12 := .split 30 0x2153b652605265326032b671b730632061203210b7a4215360526532b25184b0743065206320605270b150b140b143515341b031b04354b143b1b051 3 11 (-108857933793625) box19941_31_gram240 box19941_31_gram241
private theorem box19941_31_gram239_checked : box19941_31_gram239.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram237_right = true :=
  Tree.checkToFrom_split_eq box19941_31_gram239_run box19941_31_gram239_left_eq box19941_31_gram239_right_eq box19941_31_gram240_checked box19941_31_gram241_checked

def box19941_31_gram237 : Tree 12 := .split 1 0x43ba 1 11 (64039745413261) box19941_31_gram238 box19941_31_gram239
private theorem box19941_31_gram237_checked : box19941_31_gram237.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram236_left = true :=
  Tree.checkToFrom_split_eq box19941_31_gram237_run box19941_31_gram237_left_eq box19941_31_gram237_right_eq box19941_31_gram238_checked box19941_31_gram239_checked

private theorem box19941_31_gram242_run : box19941_31_gram236_right.bind (run row19941Orientation.signs 0 0x0) = box19941_31_gram236_right :=
  run_from_zero row19941Orientation.signs 0 box19941_31_gram236_right

private def box19941_31_gram242_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram236_right 0 0 1 11 (64039745413261) false).map Grid.toRows)
private def box19941_31_gram242_left : Option (Grid 12) := box19941_31_gram242_leftRows.map Grid.ofRows
private theorem box19941_31_gram242_left_eq : splitChild? row19941Orientation.signs box19941_31_gram236_right 0 0 1 11 (64039745413261) false = box19941_31_gram242_left := by decide +kernel

private def box19941_31_gram242_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram236_right 0 0 1 11 (64039745413261) true).map Grid.toRows)
private def box19941_31_gram242_right : Option (Grid 12) := box19941_31_gram242_rightRows.map Grid.ofRows
private theorem box19941_31_gram242_right_eq : splitChild? row19941Orientation.signs box19941_31_gram236_right 0 0 1 11 (64039745413261) true = box19941_31_gram242_right := by decide +kernel

private def box19941_31_gram243_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram242_left.bind (run row19941Orientation.signs 3 0xa1b454b1b051))).map Grid.toRows)
private def box19941_31_gram243_run0 : Option (Grid 12) := box19941_31_gram243_run0Rows.map Grid.ofRows
private theorem box19941_31_gram243_run0_eq : (box19941_31_gram242_left.bind (run row19941Orientation.signs 3 0xa1b454b1b051)) = box19941_31_gram243_run0 := by decide +kernel

private theorem box19941_31_gram243_run : box19941_31_gram242_left.bind (run row19941Orientation.signs 3 0xa1b454b1b051) = box19941_31_gram243_run0 :=
  box19941_31_gram243_run0_eq

private def box19941_31_gram243_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram243_run0 0 0 3 11 (-108857933793625) false).map Grid.toRows)
private def box19941_31_gram243_left : Option (Grid 12) := box19941_31_gram243_leftRows.map Grid.ofRows
private theorem box19941_31_gram243_left_eq : splitChild? row19941Orientation.signs box19941_31_gram243_run0 0 0 3 11 (-108857933793625) false = box19941_31_gram243_left := by decide +kernel

private def box19941_31_gram243_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram243_run0 0 0 3 11 (-108857933793625) true).map Grid.toRows)
private def box19941_31_gram243_right : Option (Grid 12) := box19941_31_gram243_rightRows.map Grid.ofRows
private theorem box19941_31_gram243_right_eq : splitChild? row19941Orientation.signs box19941_31_gram243_run0 0 0 3 11 (-108857933793625) true = box19941_31_gram243_right := by decide +kernel

private def box19941_31_gram244_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram243_left.bind (run row19941Orientation.signs 11 0xb1535362653263203210215353b1534143b143baa3b1))).map Grid.toRows)
private def box19941_31_gram244_run0 : Option (Grid 12) := box19941_31_gram244_run0Rows.map Grid.ofRows
private theorem box19941_31_gram244_run0_eq : (box19941_31_gram243_left.bind (run row19941Orientation.signs 11 0xb1535362653263203210215353b1534143b143baa3b1)) = box19941_31_gram244_run0 := by decide +kernel

private theorem box19941_31_gram244_run : box19941_31_gram243_left.bind (run row19941Orientation.signs 11 0xb1535362653263203210215353b1534143b143baa3b1) = box19941_31_gram244_run0 :=
  box19941_31_gram244_run0_eq

def box19941_31_gram244 : Tree 12 := .close 11 0xb1535362653263203210215353b1534143b143baa3b1
private theorem box19941_31_gram244_checked : box19941_31_gram244.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram243_left = true :=
  Tree.checkToFrom_close_eq box19941_31_gram244_run (by decide +kernel)

private def box19941_31_gram245_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram243_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_31_gram245_run0 : Option (Grid 12) := box19941_31_gram245_run0Rows.map Grid.ofRows
private theorem box19941_31_gram245_run0_eq : (box19941_31_gram243_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_31_gram245_run0 := by decide +kernel

private theorem box19941_31_gram245_run : box19941_31_gram243_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_31_gram245_run0 :=
  box19941_31_gram245_run0_eq

def box19941_31_gram245 : Tree 12 := .close 1 0xb031
private theorem box19941_31_gram245_checked : box19941_31_gram245.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram243_right = true :=
  Tree.checkToFrom_close_eq box19941_31_gram245_run (by decide +kernel)

def box19941_31_gram243 : Tree 12 := .split 3 0xa1b454b1b051 3 11 (-108857933793625) box19941_31_gram244 box19941_31_gram245
private theorem box19941_31_gram243_checked : box19941_31_gram243.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram242_left = true :=
  Tree.checkToFrom_split_eq box19941_31_gram243_run box19941_31_gram243_left_eq box19941_31_gram243_right_eq box19941_31_gram244_checked box19941_31_gram245_checked

private def box19941_31_gram246_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram242_right.bind (run row19941Orientation.signs 4 0x435154b1b251b051))).map Grid.toRows)
private def box19941_31_gram246_run0 : Option (Grid 12) := box19941_31_gram246_run0Rows.map Grid.ofRows
private theorem box19941_31_gram246_run0_eq : (box19941_31_gram242_right.bind (run row19941Orientation.signs 4 0x435154b1b251b051)) = box19941_31_gram246_run0 := by decide +kernel

private theorem box19941_31_gram246_run : box19941_31_gram242_right.bind (run row19941Orientation.signs 4 0x435154b1b251b051) = box19941_31_gram246_run0 :=
  box19941_31_gram246_run0_eq

private def box19941_31_gram246_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram246_run0 0 0 3 11 (-108857933793625) false).map Grid.toRows)
private def box19941_31_gram246_left : Option (Grid 12) := box19941_31_gram246_leftRows.map Grid.ofRows
private theorem box19941_31_gram246_left_eq : splitChild? row19941Orientation.signs box19941_31_gram246_run0 0 0 3 11 (-108857933793625) false = box19941_31_gram246_left := by decide +kernel

private def box19941_31_gram246_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram246_run0 0 0 3 11 (-108857933793625) true).map Grid.toRows)
private def box19941_31_gram246_right : Option (Grid 12) := box19941_31_gram246_rightRows.map Grid.ofRows
private theorem box19941_31_gram246_right_eq : splitChild? row19941Orientation.signs box19941_31_gram246_run0 0 0 3 11 (-108857933793625) true = box19941_31_gram246_right := by decide +kernel

private def box19941_31_gram247_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram246_left.bind (run row19941Orientation.signs 10 0x63206120605250b1b0737081817387b381b3b731))).map Grid.toRows)
private def box19941_31_gram247_run0 : Option (Grid 12) := box19941_31_gram247_run0Rows.map Grid.ofRows
private theorem box19941_31_gram247_run0_eq : (box19941_31_gram246_left.bind (run row19941Orientation.signs 10 0x63206120605250b1b0737081817387b381b3b731)) = box19941_31_gram247_run0 := by decide +kernel

private theorem box19941_31_gram247_run : box19941_31_gram246_left.bind (run row19941Orientation.signs 10 0x63206120605250b1b0737081817387b381b3b731) = box19941_31_gram247_run0 :=
  box19941_31_gram247_run0_eq

private def box19941_31_gram247_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram247_run0 0 0 4 11 (64039745413261) false).map Grid.toRows)
private def box19941_31_gram247_left : Option (Grid 12) := box19941_31_gram247_leftRows.map Grid.ofRows
private theorem box19941_31_gram247_left_eq : splitChild? row19941Orientation.signs box19941_31_gram247_run0 0 0 4 11 (64039745413261) false = box19941_31_gram247_left := by decide +kernel

private def box19941_31_gram247_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram247_run0 0 0 4 11 (64039745413261) true).map Grid.toRows)
private def box19941_31_gram247_right : Option (Grid 12) := box19941_31_gram247_rightRows.map Grid.ofRows
private theorem box19941_31_gram247_right_eq : splitChild? row19941Orientation.signs box19941_31_gram247_run0 0 0 4 11 (64039745413261) true = box19941_31_gram247_right := by decide +kernel

private def box19941_31_gram248_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram247_left.bind (run row19941Orientation.signs 1 0x43ba))).map Grid.toRows)
private def box19941_31_gram248_run0 : Option (Grid 12) := box19941_31_gram248_run0Rows.map Grid.ofRows
private theorem box19941_31_gram248_run0_eq : (box19941_31_gram247_left.bind (run row19941Orientation.signs 1 0x43ba)) = box19941_31_gram248_run0 := by decide +kernel

private theorem box19941_31_gram248_run : box19941_31_gram247_left.bind (run row19941Orientation.signs 1 0x43ba) = box19941_31_gram248_run0 :=
  box19941_31_gram248_run0_eq

private def box19941_31_gram248_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram248_run0 0 0 1 11 (69642018960806) false).map Grid.toRows)
private def box19941_31_gram248_left : Option (Grid 12) := box19941_31_gram248_leftRows.map Grid.ofRows
private theorem box19941_31_gram248_left_eq : splitChild? row19941Orientation.signs box19941_31_gram248_run0 0 0 1 11 (69642018960806) false = box19941_31_gram248_left := by decide +kernel

private def box19941_31_gram248_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram248_run0 0 0 1 11 (69642018960806) true).map Grid.toRows)
private def box19941_31_gram248_right : Option (Grid 12) := box19941_31_gram248_rightRows.map Grid.ofRows
private theorem box19941_31_gram248_right_eq : splitChild? row19941Orientation.signs box19941_31_gram248_run0 0 0 1 11 (69642018960806) true = box19941_31_gram248_right := by decide +kernel

private def box19941_31_gram249_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram248_left.bind (run row19941Orientation.signs 9 0x51b3b153536253b132506520531050b1b031))).map Grid.toRows)
private def box19941_31_gram249_run0 : Option (Grid 12) := box19941_31_gram249_run0Rows.map Grid.ofRows
private theorem box19941_31_gram249_run0_eq : (box19941_31_gram248_left.bind (run row19941Orientation.signs 9 0x51b3b153536253b132506520531050b1b031)) = box19941_31_gram249_run0 := by decide +kernel

private theorem box19941_31_gram249_run : box19941_31_gram248_left.bind (run row19941Orientation.signs 9 0x51b3b153536253b132506520531050b1b031) = box19941_31_gram249_run0 :=
  box19941_31_gram249_run0_eq

def box19941_31_gram249 : Tree 12 := .close 9 0x51b3b153536253b132506520531050b1b031
private theorem box19941_31_gram249_checked : box19941_31_gram249.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram248_left = true :=
  Tree.checkToFrom_close_eq box19941_31_gram249_run (by decide +kernel)

private def box19941_31_gram250_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram248_right.bind (run row19941Orientation.signs 32 0xb640b6306320321060b421535362b65260526532b671503164b061b0b240b7306320321021536052653253b170b150b140b1b6715341b031652042b550b4b043b65254b143b1b251b051))).map Grid.toRows)
private def box19941_31_gram250_run0 : Option (Grid 12) := box19941_31_gram250_run0Rows.map Grid.ofRows
private theorem box19941_31_gram250_run0_eq : (box19941_31_gram248_right.bind (run row19941Orientation.signs 32 0xb640b6306320321060b421535362b65260526532b671503164b061b0b240b7306320321021536052653253b170b150b140b1b6715341b031652042b550b4b043b65254b143b1b251b051)) = box19941_31_gram250_run0 := by decide +kernel

private def box19941_31_gram250_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram250_run0.bind (run row19941Orientation.signs 5 0xb640b6306320321060b4))).map Grid.toRows)
private def box19941_31_gram250_run32 : Option (Grid 12) := box19941_31_gram250_run32Rows.map Grid.ofRows
private theorem box19941_31_gram250_run32_eq : (box19941_31_gram250_run0.bind (run row19941Orientation.signs 5 0xb640b6306320321060b4)) = box19941_31_gram250_run32 := by decide +kernel

private theorem box19941_31_gram250_run : box19941_31_gram248_right.bind (run row19941Orientation.signs 37 0xb640b6306320321060b421535362b65260526532b671503164b061b0b240b7306320321021536052653253b170b150b140b1b6715341b031652042b550b4b043b65254b143b1b251b051) = box19941_31_gram250_run32 :=
  run_from_eq row19941Orientation.signs 32 5 0xb640b6306320321060b421535362b65260526532b671503164b061b0b240b7306320321021536052653253b170b150b140b1b6715341b031652042b550b4b043b65254b143b1b251b051 box19941_31_gram250_run0_eq (box19941_31_gram250_run32_eq)

def box19941_31_gram250 : Tree 12 := .close 37 0xb640b6306320321060b421535362b65260526532b671503164b061b0b240b7306320321021536052653253b170b150b140b1b6715341b031652042b550b4b043b65254b143b1b251b051
private theorem box19941_31_gram250_checked : box19941_31_gram250.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram248_right = true :=
  Tree.checkToFrom_close_eq box19941_31_gram250_run (by decide +kernel)

def box19941_31_gram248 : Tree 12 := .split 1 0x43ba 1 11 (69642018960806) box19941_31_gram249 box19941_31_gram250
private theorem box19941_31_gram248_checked : box19941_31_gram248.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram247_left = true :=
  Tree.checkToFrom_split_eq box19941_31_gram248_run box19941_31_gram248_left_eq box19941_31_gram248_right_eq box19941_31_gram249_checked box19941_31_gram250_checked

private def box19941_31_gram251_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram247_right.bind (run row19941Orientation.signs 32 0xb460b640b630609490626052653260b1b6a1635161b0b68061b460b486949084924360526532b6a1b671904164b061b0a6306320321071ba6175a3b49384918442532153b6526052653243b1b67184b0b240b730632061205310431080b3605250b140b1b031b07365326571a051703175ba71ba42b5a5b4a1b454b1))).map Grid.toRows)
private def box19941_31_gram251_run0 : Option (Grid 12) := box19941_31_gram251_run0Rows.map Grid.ofRows
private theorem box19941_31_gram251_run0_eq : (box19941_31_gram247_right.bind (run row19941Orientation.signs 32 0xb460b640b630609490626052653260b1b6a1635161b0b68061b460b486949084924360526532b6a1b671904164b061b0a6306320321071ba6175a3b49384918442532153b6526052653243b1b67184b0b240b730632061205310431080b3605250b140b1b031b07365326571a051703175ba71ba42b5a5b4a1b454b1)) = box19941_31_gram251_run0 := by decide +kernel

private def box19941_31_gram251_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram251_run0.bind (run row19941Orientation.signs 30 0xb460b640b630609490626052653260b1b6a1635161b0b68061b460b486949084924360526532b6a1b671904164b061b0a6306320321071ba6175a3b4))).map Grid.toRows)
private def box19941_31_gram251_run32 : Option (Grid 12) := box19941_31_gram251_run32Rows.map Grid.ofRows
private theorem box19941_31_gram251_run32_eq : (box19941_31_gram251_run0.bind (run row19941Orientation.signs 30 0xb460b640b630609490626052653260b1b6a1635161b0b68061b460b486949084924360526532b6a1b671904164b061b0a6306320321071ba6175a3b4)) = box19941_31_gram251_run32 := by decide +kernel

private theorem box19941_31_gram251_run : box19941_31_gram247_right.bind (run row19941Orientation.signs 62 0xb460b640b630609490626052653260b1b6a1635161b0b68061b460b486949084924360526532b6a1b671904164b061b0a6306320321071ba6175a3b49384918442532153b6526052653243b1b67184b0b240b730632061205310431080b3605250b140b1b031b07365326571a051703175ba71ba42b5a5b4a1b454b1) = box19941_31_gram251_run32 :=
  run_from_eq row19941Orientation.signs 32 30 0xb460b640b630609490626052653260b1b6a1635161b0b68061b460b486949084924360526532b6a1b671904164b061b0a6306320321071ba6175a3b49384918442532153b6526052653243b1b67184b0b240b730632061205310431080b3605250b140b1b031b07365326571a051703175ba71ba42b5a5b4a1b454b1 box19941_31_gram251_run0_eq (box19941_31_gram251_run32_eq)

def box19941_31_gram251 : Tree 12 := .close 62 0xb460b640b630609490626052653260b1b6a1635161b0b68061b460b486949084924360526532b6a1b671904164b061b0a6306320321071ba6175a3b49384918442532153b6526052653243b1b67184b0b240b730632061205310431080b3605250b140b1b031b07365326571a051703175ba71ba42b5a5b4a1b454b1
private theorem box19941_31_gram251_checked : box19941_31_gram251.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram247_right = true :=
  Tree.checkToFrom_close_eq box19941_31_gram251_run (by decide +kernel)

def box19941_31_gram247 : Tree 12 := .split 10 0x63206120605250b1b0737081817387b381b3b731 4 11 (64039745413261) box19941_31_gram248 box19941_31_gram251
private theorem box19941_31_gram247_checked : box19941_31_gram247.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram246_left = true :=
  Tree.checkToFrom_split_eq box19941_31_gram247_run box19941_31_gram247_left_eq box19941_31_gram247_right_eq box19941_31_gram248_checked box19941_31_gram251_checked

private def box19941_31_gram252_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram246_right.bind (run row19941Orientation.signs 4 0x10b3b04343b143ba))).map Grid.toRows)
private def box19941_31_gram252_run0 : Option (Grid 12) := box19941_31_gram252_run0Rows.map Grid.ofRows
private theorem box19941_31_gram252_run0_eq : (box19941_31_gram246_right.bind (run row19941Orientation.signs 4 0x10b3b04343b143ba)) = box19941_31_gram252_run0 := by decide +kernel

private theorem box19941_31_gram252_run : box19941_31_gram246_right.bind (run row19941Orientation.signs 4 0x10b3b04343b143ba) = box19941_31_gram252_run0 :=
  box19941_31_gram252_run0_eq

def box19941_31_gram252 : Tree 12 := .close 4 0x10b3b04343b143ba
private theorem box19941_31_gram252_checked : box19941_31_gram252.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram246_right = true :=
  Tree.checkToFrom_close_eq box19941_31_gram252_run (by decide +kernel)

def box19941_31_gram246 : Tree 12 := .split 4 0x435154b1b251b051 3 11 (-108857933793625) box19941_31_gram247 box19941_31_gram252
private theorem box19941_31_gram246_checked : box19941_31_gram246.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram242_right = true :=
  Tree.checkToFrom_split_eq box19941_31_gram246_run box19941_31_gram246_left_eq box19941_31_gram246_right_eq box19941_31_gram247_checked box19941_31_gram252_checked

def box19941_31_gram242 : Tree 12 := .split 0 0x0 1 11 (64039745413261) box19941_31_gram243 box19941_31_gram246
private theorem box19941_31_gram242_checked : box19941_31_gram242.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram236_right = true :=
  Tree.checkToFrom_split_eq box19941_31_gram242_run box19941_31_gram242_left_eq box19941_31_gram242_right_eq box19941_31_gram243_checked box19941_31_gram246_checked

def box19941_31_gram236 : Tree 12 := .split 0 0x0 4 11 (52835198318171) box19941_31_gram237 box19941_31_gram242
private theorem box19941_31_gram236_checked : box19941_31_gram236.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram235_left = true :=
  Tree.checkToFrom_split_eq box19941_31_gram236_run box19941_31_gram236_left_eq box19941_31_gram236_right_eq box19941_31_gram237_checked box19941_31_gram242_checked

private def box19941_31_gram253_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram235_right.bind (run row19941Orientation.signs 5 0xb051b0315031b08353b1))).map Grid.toRows)
private def box19941_31_gram253_run0 : Option (Grid 12) := box19941_31_gram253_run0Rows.map Grid.ofRows
private theorem box19941_31_gram253_run0_eq : (box19941_31_gram235_right.bind (run row19941Orientation.signs 5 0xb051b0315031b08353b1)) = box19941_31_gram253_run0 := by decide +kernel

private theorem box19941_31_gram253_run : box19941_31_gram235_right.bind (run row19941Orientation.signs 5 0xb051b0315031b08353b1) = box19941_31_gram253_run0 :=
  box19941_31_gram253_run0_eq

def box19941_31_gram253 : Tree 12 := .close 5 0xb051b0315031b08353b1
private theorem box19941_31_gram253_checked : box19941_31_gram253.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram235_right = true :=
  Tree.checkToFrom_close_eq box19941_31_gram253_run (by decide +kernel)

def box19941_31_gram235 : Tree 12 := .split 0 0x0 3 11 (-97653386698534) box19941_31_gram236 box19941_31_gram253
private theorem box19941_31_gram235_checked : box19941_31_gram235.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram215_right = true :=
  Tree.checkToFrom_split_eq box19941_31_gram235_run box19941_31_gram235_left_eq box19941_31_gram235_right_eq box19941_31_gram236_checked box19941_31_gram253_checked

def box19941_31_gram215 : Tree 12 := .split 1 0x4251 1 11 (52835198318171) box19941_31_gram216 box19941_31_gram235
theorem box19941_31_gram215_checked : box19941_31_gram215.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram214_left = true :=
  Tree.checkToFrom_split_eq box19941_31_gram215_run box19941_31_gram215_left_eq box19941_31_gram215_right_eq box19941_31_gram216_checked box19941_31_gram235_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
