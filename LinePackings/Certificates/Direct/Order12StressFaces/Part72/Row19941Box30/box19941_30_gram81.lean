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
private def box19941_30_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram80_left.bind (run row19941Orientation.signs 11 0x6520431050b140b1b03195a4b07354b170b1b051b731))).map Grid.toRows)
private def box19941_30_gram81_run0 : Option (Grid 12) := box19941_30_gram81_run0Rows.map Grid.ofRows
private theorem box19941_30_gram81_run0_eq : (box19941_30_gram80_left.bind (run row19941Orientation.signs 11 0x6520431050b140b1b03195a4b07354b170b1b051b731)) = box19941_30_gram81_run0 := by decide +kernel

private theorem box19941_30_gram81_run : box19941_30_gram80_left.bind (run row19941Orientation.signs 11 0x6520431050b140b1b03195a4b07354b170b1b051b731) = box19941_30_gram81_run0 :=
  box19941_30_gram81_run0_eq

private def box19941_30_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram81_run0 0 0 4 11 (41103732437500) false).map Grid.toRows)
private def box19941_30_gram81_left : Option (Grid 12) := box19941_30_gram81_leftRows.map Grid.ofRows
private theorem box19941_30_gram81_left_eq : splitChild? row19941Orientation.signs box19941_30_gram81_run0 0 0 4 11 (41103732437500) false = box19941_30_gram81_left := by decide +kernel

private def box19941_30_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram81_run0 0 0 4 11 (41103732437500) true).map Grid.toRows)
private def box19941_30_gram81_right : Option (Grid 12) := box19941_30_gram81_rightRows.map Grid.ofRows
private theorem box19941_30_gram81_right_eq : splitChild? row19941Orientation.signs box19941_30_gram81_run0 0 0 4 11 (41103732437500) true = box19941_30_gram81_right := by decide +kernel

private def box19941_30_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram81_left.bind (run row19941Orientation.signs 32 0x2153b65260526532b6716351b25161b021303210215360526532b671635161b0213032102153b65260526532b6716351b25161b021303210b7a3a3b421536052653263514351534161b074bab652605254b143b1b671b25184b0))).map Grid.toRows)
private def box19941_30_gram82_run0 : Option (Grid 12) := box19941_30_gram82_run0Rows.map Grid.ofRows
private theorem box19941_30_gram82_run0_eq : (box19941_30_gram81_left.bind (run row19941Orientation.signs 32 0x2153b65260526532b6716351b25161b021303210215360526532b671635161b0213032102153b65260526532b6716351b25161b021303210b7a3a3b421536052653263514351534161b074bab652605254b143b1b671b25184b0)) = box19941_30_gram82_run0 := by decide +kernel

private def box19941_30_gram82_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram82_run0.bind (run row19941Orientation.signs 13 0x2153b65260526532b6716351b25161b021303210215360526532))).map Grid.toRows)
private def box19941_30_gram82_run32 : Option (Grid 12) := box19941_30_gram82_run32Rows.map Grid.ofRows
private theorem box19941_30_gram82_run32_eq : (box19941_30_gram82_run0.bind (run row19941Orientation.signs 13 0x2153b65260526532b6716351b25161b021303210215360526532)) = box19941_30_gram82_run32 := by decide +kernel

private theorem box19941_30_gram82_run : box19941_30_gram81_left.bind (run row19941Orientation.signs 45 0x2153b65260526532b6716351b25161b021303210215360526532b671635161b0213032102153b65260526532b6716351b25161b021303210b7a3a3b421536052653263514351534161b074bab652605254b143b1b671b25184b0) = box19941_30_gram82_run32 :=
  run_from_eq row19941Orientation.signs 32 13 0x2153b65260526532b6716351b25161b021303210215360526532b671635161b0213032102153b65260526532b6716351b25161b021303210b7a3a3b421536052653263514351534161b074bab652605254b143b1b671b25184b0 box19941_30_gram82_run0_eq (box19941_30_gram82_run32_eq)

private def box19941_30_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram82_run32 0 0 3 11 (-125308936066737) false).map Grid.toRows)
private def box19941_30_gram82_left : Option (Grid 12) := box19941_30_gram82_leftRows.map Grid.ofRows
private theorem box19941_30_gram82_left_eq : splitChild? row19941Orientation.signs box19941_30_gram82_run32 0 0 3 11 (-125308936066737) false = box19941_30_gram82_left := by decide +kernel

private def box19941_30_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram82_run32 0 0 3 11 (-125308936066737) true).map Grid.toRows)
private def box19941_30_gram82_right : Option (Grid 12) := box19941_30_gram82_rightRows.map Grid.ofRows
private theorem box19941_30_gram82_right_eq : splitChild? row19941Orientation.signs box19941_30_gram82_run32 0 0 3 11 (-125308936066737) true = box19941_30_gram82_right := by decide +kernel

private def box19941_30_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram82_left.bind (run row19941Orientation.signs 32 0x81408430813080949062923193b860b4b680b940907660b48694918490849764605265326351904184b064b081b061b0b68074308694918484b381b380b343b170b1b03164b0))).map Grid.toRows)
private def box19941_30_gram83_run0 : Option (Grid 12) := box19941_30_gram83_run0Rows.map Grid.ofRows
private theorem box19941_30_gram83_run0_eq : (box19941_30_gram82_left.bind (run row19941Orientation.signs 32 0x81408430813080949062923193b860b4b680b940907660b48694918490849764605265326351904184b064b081b061b0b68074308694918484b381b380b343b170b1b03164b0)) = box19941_30_gram83_run0 := by decide +kernel

private def box19941_30_gram83_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram83_run0.bind (run row19941Orientation.signs 3 0x814084308130))).map Grid.toRows)
private def box19941_30_gram83_run32 : Option (Grid 12) := box19941_30_gram83_run32Rows.map Grid.ofRows
private theorem box19941_30_gram83_run32_eq : (box19941_30_gram83_run0.bind (run row19941Orientation.signs 3 0x814084308130)) = box19941_30_gram83_run32 := by decide +kernel

private theorem box19941_30_gram83_run : box19941_30_gram82_left.bind (run row19941Orientation.signs 35 0x81408430813080949062923193b860b4b680b940907660b48694918490849764605265326351904184b064b081b061b0b68074308694918484b381b380b343b170b1b03164b0) = box19941_30_gram83_run32 :=
  run_from_eq row19941Orientation.signs 32 3 0x81408430813080949062923193b860b4b680b940907660b48694918490849764605265326351904184b064b081b061b0b68074308694918484b381b380b343b170b1b03164b0 box19941_30_gram83_run0_eq (box19941_30_gram83_run32_eq)

def box19941_30_gram83 : Tree 12 := .close 35 0x81408430813080949062923193b860b4b680b940907660b48694918490849764605265326351904184b064b081b061b0b68074308694918484b381b380b343b170b1b03164b0
private theorem box19941_30_gram83_checked : box19941_30_gram83.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram82_left = true :=
  Tree.checkToFrom_close_eq box19941_30_gram83_run (by decide +kernel)

private def box19941_30_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram82_right.bind (run row19941Orientation.signs 25 0x506260b1b65161b0b680654061b460b4869484b380b3b6526052653243b150b140b1b6716351b251b03164b061b021303210))).map Grid.toRows)
private def box19941_30_gram84_run0 : Option (Grid 12) := box19941_30_gram84_run0Rows.map Grid.ofRows
private theorem box19941_30_gram84_run0_eq : (box19941_30_gram82_right.bind (run row19941Orientation.signs 25 0x506260b1b65161b0b680654061b460b4869484b380b3b6526052653243b150b140b1b6716351b251b03164b061b021303210)) = box19941_30_gram84_run0 := by decide +kernel

private theorem box19941_30_gram84_run : box19941_30_gram82_right.bind (run row19941Orientation.signs 25 0x506260b1b65161b0b680654061b460b4869484b380b3b6526052653243b150b140b1b6716351b251b03164b061b021303210) = box19941_30_gram84_run0 :=
  box19941_30_gram84_run0_eq

def box19941_30_gram84 : Tree 12 := .close 25 0x506260b1b65161b0b680654061b460b4869484b380b3b6526052653243b150b140b1b6716351b251b03164b061b021303210
private theorem box19941_30_gram84_checked : box19941_30_gram84.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram82_right = true :=
  Tree.checkToFrom_close_eq box19941_30_gram84_run (by decide +kernel)

def box19941_30_gram82 : Tree 12 := .split 45 0x2153b65260526532b6716351b25161b021303210215360526532b671635161b0213032102153b65260526532b6716351b25161b021303210b7a3a3b421536052653263514351534161b074bab652605254b143b1b671b25184b0 3 11 (-125308936066737) box19941_30_gram83 box19941_30_gram84
private theorem box19941_30_gram82_checked : box19941_30_gram82.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram81_left = true :=
  Tree.checkToFrom_split_eq box19941_30_gram82_run box19941_30_gram82_left_eq box19941_30_gram82_right_eq box19941_30_gram83_checked box19941_30_gram84_checked

private def box19941_30_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram81_right.bind (run row19941Orientation.signs 22 0x215360526532b671635161b060526532b67163514351534184b061b0a5b4b652605254b143b140b1b671b251))).map Grid.toRows)
private def box19941_30_gram85_run0 : Option (Grid 12) := box19941_30_gram85_run0Rows.map Grid.ofRows
private theorem box19941_30_gram85_run0_eq : (box19941_30_gram81_right.bind (run row19941Orientation.signs 22 0x215360526532b671635161b060526532b67163514351534184b061b0a5b4b652605254b143b140b1b671b251)) = box19941_30_gram85_run0 := by decide +kernel

private theorem box19941_30_gram85_run : box19941_30_gram81_right.bind (run row19941Orientation.signs 22 0x215360526532b671635161b060526532b67163514351534184b061b0a5b4b652605254b143b140b1b671b251) = box19941_30_gram85_run0 :=
  box19941_30_gram85_run0_eq

private def box19941_30_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram85_run0 0 0 3 11 (-125308936066737) false).map Grid.toRows)
private def box19941_30_gram85_left : Option (Grid 12) := box19941_30_gram85_leftRows.map Grid.ofRows
private theorem box19941_30_gram85_left_eq : splitChild? row19941Orientation.signs box19941_30_gram85_run0 0 0 3 11 (-125308936066737) false = box19941_30_gram85_left := by decide +kernel

private def box19941_30_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram85_run0 0 0 3 11 (-125308936066737) true).map Grid.toRows)
private def box19941_30_gram85_right : Option (Grid 12) := box19941_30_gram85_rightRows.map Grid.ofRows
private theorem box19941_30_gram85_right_eq : splitChild? row19941Orientation.signs box19941_30_gram85_run0 0 0 3 11 (-125308936066737) true = box19941_30_gram85_right := by decide +kernel

private def box19941_30_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram85_left.bind (run row19941Orientation.signs 32 0x60949084804390626052653284906350924032404296609492439043906250626052653264b16351923193b842b5b26561b460b461b0b680b940907660b48694975395436052653264b1635161b0b68093b861b486946052653264b17081635161b0b980b68061b48694918490844253904184b064b081b02130321075ba42b560b4918484b381b380b32153b6526052653243b1b6716351b251b731b03161b021303210))).map Grid.toRows)
private def box19941_30_gram86_run0 : Option (Grid 12) := box19941_30_gram86_run0Rows.map Grid.ofRows
private theorem box19941_30_gram86_run0_eq : (box19941_30_gram85_left.bind (run row19941Orientation.signs 32 0x60949084804390626052653284906350924032404296609492439043906250626052653264b16351923193b842b5b26561b460b461b0b680b940907660b48694975395436052653264b1635161b0b68093b861b486946052653264b17081635161b0b980b68061b48694918490844253904184b064b081b02130321075ba42b560b4918484b381b380b32153b6526052653243b1b6716351b251b731b03161b021303210)) = box19941_30_gram86_run0 := by decide +kernel

private def box19941_30_gram86_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram86_run0.bind (run row19941Orientation.signs 32 0x60949084804390626052653284906350924032404296609492439043906250626052653264b16351923193b842b5b26561b460b461b0b680b940907660b48694975395436052653264b1635161b0b68093b861b486946052653264b17081635161b0b980))).map Grid.toRows)
private def box19941_30_gram86_run32 : Option (Grid 12) := box19941_30_gram86_run32Rows.map Grid.ofRows
private theorem box19941_30_gram86_run32_eq : (box19941_30_gram86_run0.bind (run row19941Orientation.signs 32 0x60949084804390626052653284906350924032404296609492439043906250626052653264b16351923193b842b5b26561b460b461b0b680b940907660b48694975395436052653264b1635161b0b68093b861b486946052653264b17081635161b0b980)) = box19941_30_gram86_run32 := by decide +kernel

private def box19941_30_gram86_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram86_run32.bind (run row19941Orientation.signs 18 0x609490848043906260526532849063509240324042966094924390439062506260526532))).map Grid.toRows)
private def box19941_30_gram86_run64 : Option (Grid 12) := box19941_30_gram86_run64Rows.map Grid.ofRows
private theorem box19941_30_gram86_run64_eq : (box19941_30_gram86_run32.bind (run row19941Orientation.signs 18 0x609490848043906260526532849063509240324042966094924390439062506260526532)) = box19941_30_gram86_run64 := by decide +kernel

private theorem box19941_30_gram86_run : box19941_30_gram85_left.bind (run row19941Orientation.signs 82 0x60949084804390626052653284906350924032404296609492439043906250626052653264b16351923193b842b5b26561b460b461b0b680b940907660b48694975395436052653264b1635161b0b68093b861b486946052653264b17081635161b0b980b68061b48694918490844253904184b064b081b02130321075ba42b560b4918484b381b380b32153b6526052653243b1b6716351b251b731b03161b021303210) = box19941_30_gram86_run64 :=
  run_from_eq row19941Orientation.signs 32 50 0x60949084804390626052653284906350924032404296609492439043906250626052653264b16351923193b842b5b26561b460b461b0b680b940907660b48694975395436052653264b1635161b0b68093b861b486946052653264b17081635161b0b980b68061b48694918490844253904184b064b081b02130321075ba42b560b4918484b381b380b32153b6526052653243b1b6716351b251b731b03161b021303210 box19941_30_gram86_run0_eq (run_from_eq row19941Orientation.signs 32 18 0x60949084804390626052653284906350924032404296609492439043906250626052653264b16351923193b842b5b26561b460b461b0b680b940907660b48694975395436052653264b1635161b0b68093b861b486946052653264b17081635161b0b980 box19941_30_gram86_run32_eq (box19941_30_gram86_run64_eq))

def box19941_30_gram86 : Tree 12 := .close 82 0x60949084804390626052653284906350924032404296609492439043906250626052653264b16351923193b842b5b26561b460b461b0b680b940907660b48694975395436052653264b1635161b0b68093b861b486946052653264b17081635161b0b980b68061b48694918490844253904184b064b081b02130321075ba42b560b4918484b381b380b32153b6526052653243b1b6716351b251b731b03161b021303210
private theorem box19941_30_gram86_checked : box19941_30_gram86.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram85_left = true :=
  Tree.checkToFrom_close_eq box19941_30_gram86_run (by decide +kernel)

private def box19941_30_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram85_right.bind (run row19941Orientation.signs 32 0x65406530631061b460b4b6526052653253b16351534164b061b0b680b2103210869484b380b32153b6526052653243b150b140b16351b251b03164b061b021303210))).map Grid.toRows)
private def box19941_30_gram87_run0 : Option (Grid 12) := box19941_30_gram87_run0Rows.map Grid.ofRows
private theorem box19941_30_gram87_run0_eq : (box19941_30_gram85_right.bind (run row19941Orientation.signs 32 0x65406530631061b460b4b6526052653253b16351534164b061b0b680b2103210869484b380b32153b6526052653243b150b140b16351b251b03164b061b021303210)) = box19941_30_gram87_run0 := by decide +kernel

private def box19941_30_gram87_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram87_run0.bind (run row19941Orientation.signs 1 0x6540))).map Grid.toRows)
private def box19941_30_gram87_run32 : Option (Grid 12) := box19941_30_gram87_run32Rows.map Grid.ofRows
private theorem box19941_30_gram87_run32_eq : (box19941_30_gram87_run0.bind (run row19941Orientation.signs 1 0x6540)) = box19941_30_gram87_run32 := by decide +kernel

private theorem box19941_30_gram87_run : box19941_30_gram85_right.bind (run row19941Orientation.signs 33 0x65406530631061b460b4b6526052653253b16351534164b061b0b680b2103210869484b380b32153b6526052653243b150b140b16351b251b03164b061b021303210) = box19941_30_gram87_run32 :=
  run_from_eq row19941Orientation.signs 32 1 0x65406530631061b460b4b6526052653253b16351534164b061b0b680b2103210869484b380b32153b6526052653243b150b140b16351b251b03164b061b021303210 box19941_30_gram87_run0_eq (box19941_30_gram87_run32_eq)

def box19941_30_gram87 : Tree 12 := .close 33 0x65406530631061b460b4b6526052653253b16351534164b061b0b680b2103210869484b380b32153b6526052653243b150b140b16351b251b03164b061b021303210
private theorem box19941_30_gram87_checked : box19941_30_gram87.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram85_right = true :=
  Tree.checkToFrom_close_eq box19941_30_gram87_run (by decide +kernel)

def box19941_30_gram85 : Tree 12 := .split 22 0x215360526532b671635161b060526532b67163514351534184b061b0a5b4b652605254b143b140b1b671b251 3 11 (-125308936066737) box19941_30_gram86 box19941_30_gram87
private theorem box19941_30_gram85_checked : box19941_30_gram85.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram81_right = true :=
  Tree.checkToFrom_split_eq box19941_30_gram85_run box19941_30_gram85_left_eq box19941_30_gram85_right_eq box19941_30_gram86_checked box19941_30_gram87_checked

def box19941_30_gram81 : Tree 12 := .split 11 0x6520431050b140b1b03195a4b07354b170b1b051b731 4 11 (41103732437500) box19941_30_gram82 box19941_30_gram85
theorem box19941_30_gram81_checked : box19941_30_gram81.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram80_left = true :=
  Tree.checkToFrom_split_eq box19941_30_gram81_run box19941_30_gram81_left_eq box19941_30_gram81_right_eq box19941_30_gram82_checked box19941_30_gram85_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
