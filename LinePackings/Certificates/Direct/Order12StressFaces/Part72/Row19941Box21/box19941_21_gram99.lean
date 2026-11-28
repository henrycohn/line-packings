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
private theorem box19941_21_gram99_run : box19941_21_gram81_right.bind (run row19941Orientation.signs 0 0x0) = box19941_21_gram81_right :=
  run_from_zero row19941Orientation.signs 0 box19941_21_gram81_right

private def box19941_21_gram99_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram81_right 0 0 1 11 (59244553927812) false).map Grid.toRows)
private def box19941_21_gram99_left : Option (Grid 12) := box19941_21_gram99_leftRows.map Grid.ofRows
private theorem box19941_21_gram99_left_eq : splitChild? row19941Orientation.signs box19941_21_gram81_right 0 0 1 11 (59244553927812) false = box19941_21_gram99_left := by decide +kernel

private def box19941_21_gram99_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram81_right 0 0 1 11 (59244553927812) true).map Grid.toRows)
private def box19941_21_gram99_right : Option (Grid 12) := box19941_21_gram99_rightRows.map Grid.ofRows
private theorem box19941_21_gram99_right_eq : splitChild? row19941Orientation.signs box19941_21_gram81_right 0 0 1 11 (59244553927812) true = box19941_21_gram99_right := by decide +kernel

private def box19941_21_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram99_left.bind (run row19941Orientation.signs 9 0xb073705175baa5b1a1b4b652b251b051b731))).map Grid.toRows)
private def box19941_21_gram100_run0 : Option (Grid 12) := box19941_21_gram100_run0Rows.map Grid.ofRows
private theorem box19941_21_gram100_run0_eq : (box19941_21_gram99_left.bind (run row19941Orientation.signs 9 0xb073705175baa5b1a1b4b652b251b051b731)) = box19941_21_gram100_run0 := by decide +kernel

private theorem box19941_21_gram100_run : box19941_21_gram99_left.bind (run row19941Orientation.signs 9 0xb073705175baa5b1a1b4b652b251b051b731) = box19941_21_gram100_run0 :=
  box19941_21_gram100_run0_eq

private def box19941_21_gram100_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram100_run0 0 0 3 11 (-127832457398718) false).map Grid.toRows)
private def box19941_21_gram100_left : Option (Grid 12) := box19941_21_gram100_leftRows.map Grid.ofRows
private theorem box19941_21_gram100_left_eq : splitChild? row19941Orientation.signs box19941_21_gram100_run0 0 0 3 11 (-127832457398718) false = box19941_21_gram100_left := by decide +kernel

private def box19941_21_gram100_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram100_run0 0 0 3 11 (-127832457398718) true).map Grid.toRows)
private def box19941_21_gram100_right : Option (Grid 12) := box19941_21_gram100_rightRows.map Grid.ofRows
private theorem box19941_21_gram100_right_eq : splitChild? row19941Orientation.signs box19941_21_gram100_run0 0 0 3 11 (-127832457398718) true = box19941_21_gram100_right := by decide +kernel

private def box19941_21_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram100_left.bind (run row19941Orientation.signs 20 0x60526532b67161b06320605265326320605250b140b1b031b073705175ba74ba71ba81b3b671b731))).map Grid.toRows)
private def box19941_21_gram101_run0 : Option (Grid 12) := box19941_21_gram101_run0Rows.map Grid.ofRows
private theorem box19941_21_gram101_run0_eq : (box19941_21_gram100_left.bind (run row19941Orientation.signs 20 0x60526532b67161b06320605265326320605250b140b1b031b073705175ba74ba71ba81b3b671b731)) = box19941_21_gram101_run0 := by decide +kernel

private theorem box19941_21_gram101_run : box19941_21_gram100_left.bind (run row19941Orientation.signs 20 0x60526532b67161b06320605265326320605250b140b1b031b073705175ba74ba71ba81b3b671b731) = box19941_21_gram101_run0 :=
  box19941_21_gram101_run0_eq

private def box19941_21_gram101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram101_run0 0 0 4 11 (59244553927812) false).map Grid.toRows)
private def box19941_21_gram101_left : Option (Grid 12) := box19941_21_gram101_leftRows.map Grid.ofRows
private theorem box19941_21_gram101_left_eq : splitChild? row19941Orientation.signs box19941_21_gram101_run0 0 0 4 11 (59244553927812) false = box19941_21_gram101_left := by decide +kernel

private def box19941_21_gram101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram101_run0 0 0 4 11 (59244553927812) true).map Grid.toRows)
private def box19941_21_gram101_right : Option (Grid 12) := box19941_21_gram101_rightRows.map Grid.ofRows
private theorem box19941_21_gram101_right_eq : splitChild? row19941Orientation.signs box19941_21_gram101_run0 0 0 4 11 (59244553927812) true = box19941_21_gram101_right := by decide +kernel

private def box19941_21_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram101_left.bind (run row19941Orientation.signs 32 0x60949064904390626052653264b140b1b6a1b05161b0b6806350652093b861b460b4869490849243506240b1b6a1b051903184b064b061b0b680b94093b8907642b5b26560b491a48694a96497645062a6b164b140b1b6a1b05161b0b680b940907661b460b486949764506264b1b6a161b0b68061b460b4869464b1b6a15341904161b0b68061b48694918460526532a6b174b143b163514351703184b064b061b0b6804310a1b4869454b140b184b064b0))).map Grid.toRows)
private def box19941_21_gram102_run0 : Option (Grid 12) := box19941_21_gram102_run0Rows.map Grid.ofRows
private theorem box19941_21_gram102_run0_eq : (box19941_21_gram101_left.bind (run row19941Orientation.signs 32 0x60949064904390626052653264b140b1b6a1b05161b0b6806350652093b861b460b4869490849243506240b1b6a1b051903184b064b061b0b680b94093b8907642b5b26560b491a48694a96497645062a6b164b140b1b6a1b05161b0b680b940907661b460b486949764506264b1b6a161b0b68061b460b4869464b1b6a15341904161b0b68061b48694918460526532a6b174b143b163514351703184b064b061b0b6804310a1b4869454b140b184b064b0)) = box19941_21_gram102_run0 := by decide +kernel

private def box19941_21_gram102_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram102_run0.bind (run row19941Orientation.signs 32 0x60949064904390626052653264b140b1b6a1b05161b0b6806350652093b861b460b4869490849243506240b1b6a1b051903184b064b061b0b680b94093b8907642b5b26560b491a48694a96497645062a6b164b140b1b6a1b05161b0b680b940907661b460b486949764506264b1b6a161b0))).map Grid.toRows)
private def box19941_21_gram102_run32 : Option (Grid 12) := box19941_21_gram102_run32Rows.map Grid.ofRows
private theorem box19941_21_gram102_run32_eq : (box19941_21_gram102_run0.bind (run row19941Orientation.signs 32 0x60949064904390626052653264b140b1b6a1b05161b0b6806350652093b861b460b4869490849243506240b1b6a1b051903184b064b061b0b680b94093b8907642b5b26560b491a48694a96497645062a6b164b140b1b6a1b05161b0b680b940907661b460b486949764506264b1b6a161b0)) = box19941_21_gram102_run32 := by decide +kernel

private def box19941_21_gram102_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram102_run32.bind (run row19941Orientation.signs 25 0x60949064904390626052653264b140b1b6a1b05161b0b6806350652093b861b460b4869490849243506240b1b6a1b0519031))).map Grid.toRows)
private def box19941_21_gram102_run64 : Option (Grid 12) := box19941_21_gram102_run64Rows.map Grid.ofRows
private theorem box19941_21_gram102_run64_eq : (box19941_21_gram102_run32.bind (run row19941Orientation.signs 25 0x60949064904390626052653264b140b1b6a1b05161b0b6806350652093b861b460b4869490849243506240b1b6a1b0519031)) = box19941_21_gram102_run64 := by decide +kernel

private theorem box19941_21_gram102_run : box19941_21_gram101_left.bind (run row19941Orientation.signs 89 0x60949064904390626052653264b140b1b6a1b05161b0b6806350652093b861b460b4869490849243506240b1b6a1b051903184b064b061b0b680b94093b8907642b5b26560b491a48694a96497645062a6b164b140b1b6a1b05161b0b680b940907661b460b486949764506264b1b6a161b0b68061b460b4869464b1b6a15341904161b0b68061b48694918460526532a6b174b143b163514351703184b064b061b0b6804310a1b4869454b140b184b064b0) = box19941_21_gram102_run64 :=
  run_from_eq row19941Orientation.signs 32 57 0x60949064904390626052653264b140b1b6a1b05161b0b6806350652093b861b460b4869490849243506240b1b6a1b051903184b064b061b0b680b94093b8907642b5b26560b491a48694a96497645062a6b164b140b1b6a1b05161b0b680b940907661b460b486949764506264b1b6a161b0b68061b460b4869464b1b6a15341904161b0b68061b48694918460526532a6b174b143b163514351703184b064b061b0b6804310a1b4869454b140b184b064b0 box19941_21_gram102_run0_eq (run_from_eq row19941Orientation.signs 32 25 0x60949064904390626052653264b140b1b6a1b05161b0b6806350652093b861b460b4869490849243506240b1b6a1b051903184b064b061b0b680b94093b8907642b5b26560b491a48694a96497645062a6b164b140b1b6a1b05161b0b680b940907661b460b486949764506264b1b6a161b0 box19941_21_gram102_run32_eq (box19941_21_gram102_run64_eq))

def box19941_21_gram102 : Tree 12 := .close 89 0x60949064904390626052653264b140b1b6a1b05161b0b6806350652093b861b460b4869490849243506240b1b6a1b051903184b064b061b0b680b94093b8907642b5b26560b491a48694a96497645062a6b164b140b1b6a1b05161b0b680b940907661b460b486949764506264b1b6a161b0b68061b460b4869464b1b6a15341904161b0b68061b48694918460526532a6b174b143b163514351703184b064b061b0b6804310a1b4869454b140b184b064b0
private theorem box19941_21_gram102_checked : box19941_21_gram102.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram101_left = true :=
  Tree.checkToFrom_close_eq box19941_21_gram102_run (by decide +kernel)

private def box19941_21_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram101_right.bind (run row19941Orientation.signs 4 0x71baa1b4b7a474b1))).map Grid.toRows)
private def box19941_21_gram103_run0 : Option (Grid 12) := box19941_21_gram103_run0Rows.map Grid.ofRows
private theorem box19941_21_gram103_run0_eq : (box19941_21_gram101_right.bind (run row19941Orientation.signs 4 0x71baa1b4b7a474b1)) = box19941_21_gram103_run0 := by decide +kernel

private theorem box19941_21_gram103_run : box19941_21_gram101_right.bind (run row19941Orientation.signs 4 0x71baa1b4b7a474b1) = box19941_21_gram103_run0 :=
  box19941_21_gram103_run0_eq

def box19941_21_gram103 : Tree 12 := .close 4 0x71baa1b4b7a474b1
private theorem box19941_21_gram103_checked : box19941_21_gram103.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram101_right = true :=
  Tree.checkToFrom_close_eq box19941_21_gram103_run (by decide +kernel)

def box19941_21_gram101 : Tree 12 := .split 20 0x60526532b67161b06320605265326320605250b140b1b031b073705175ba74ba71ba81b3b671b731 4 11 (59244553927812) box19941_21_gram102 box19941_21_gram103
private theorem box19941_21_gram101_checked : box19941_21_gram101.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram100_left = true :=
  Tree.checkToFrom_split_eq box19941_21_gram101_run box19941_21_gram101_left_eq box19941_21_gram101_right_eq box19941_21_gram102_checked box19941_21_gram103_checked

private def box19941_21_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram100_right.bind (run row19941Orientation.signs 10 0xb153536265323210215353b12150531050b1b031))).map Grid.toRows)
private def box19941_21_gram104_run0 : Option (Grid 12) := box19941_21_gram104_run0Rows.map Grid.ofRows
private theorem box19941_21_gram104_run0_eq : (box19941_21_gram100_right.bind (run row19941Orientation.signs 10 0xb153536265323210215353b12150531050b1b031)) = box19941_21_gram104_run0 := by decide +kernel

private theorem box19941_21_gram104_run : box19941_21_gram100_right.bind (run row19941Orientation.signs 10 0xb153536265323210215353b12150531050b1b031) = box19941_21_gram104_run0 :=
  box19941_21_gram104_run0_eq

def box19941_21_gram104 : Tree 12 := .close 10 0xb153536265323210215353b12150531050b1b031
private theorem box19941_21_gram104_checked : box19941_21_gram104.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram100_right = true :=
  Tree.checkToFrom_close_eq box19941_21_gram104_run (by decide +kernel)

def box19941_21_gram100 : Tree 12 := .split 9 0xb073705175baa5b1a1b4b652b251b051b731 3 11 (-127832457398718) box19941_21_gram101 box19941_21_gram104
private theorem box19941_21_gram100_checked : box19941_21_gram100.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram99_left = true :=
  Tree.checkToFrom_split_eq box19941_21_gram100_run box19941_21_gram100_left_eq box19941_21_gram100_right_eq box19941_21_gram101_checked box19941_21_gram104_checked

private def box19941_21_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram99_right.bind (run row19941Orientation.signs 10 0xa051705175baa5b1a1b4b65254b1b251b051b731))).map Grid.toRows)
private def box19941_21_gram105_run0 : Option (Grid 12) := box19941_21_gram105_run0Rows.map Grid.ofRows
private theorem box19941_21_gram105_run0_eq : (box19941_21_gram99_right.bind (run row19941Orientation.signs 10 0xa051705175baa5b1a1b4b65254b1b251b051b731)) = box19941_21_gram105_run0 := by decide +kernel

private theorem box19941_21_gram105_run : box19941_21_gram99_right.bind (run row19941Orientation.signs 10 0xa051705175baa5b1a1b4b65254b1b251b051b731) = box19941_21_gram105_run0 :=
  box19941_21_gram105_run0_eq

private def box19941_21_gram105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram105_run0 0 0 3 11 (-127832457398718) false).map Grid.toRows)
private def box19941_21_gram105_left : Option (Grid 12) := box19941_21_gram105_leftRows.map Grid.ofRows
private theorem box19941_21_gram105_left_eq : splitChild? row19941Orientation.signs box19941_21_gram105_run0 0 0 3 11 (-127832457398718) false = box19941_21_gram105_left := by decide +kernel

private def box19941_21_gram105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram105_run0 0 0 3 11 (-127832457398718) true).map Grid.toRows)
private def box19941_21_gram105_right : Option (Grid 12) := box19941_21_gram105_rightRows.map Grid.ofRows
private theorem box19941_21_gram105_right_eq : splitChild? row19941Orientation.signs box19941_21_gram105_run0 0 0 3 11 (-127832457398718) true = box19941_21_gram105_right := by decide +kernel

private def box19941_21_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram105_left.bind (run row19941Orientation.signs 16 0x6532b671632061206052653250b1b0736571703171ba63b887b381b3b671b731))).map Grid.toRows)
private def box19941_21_gram106_run0 : Option (Grid 12) := box19941_21_gram106_run0Rows.map Grid.ofRows
private theorem box19941_21_gram106_run0_eq : (box19941_21_gram105_left.bind (run row19941Orientation.signs 16 0x6532b671632061206052653250b1b0736571703171ba63b887b381b3b671b731)) = box19941_21_gram106_run0 := by decide +kernel

private theorem box19941_21_gram106_run : box19941_21_gram105_left.bind (run row19941Orientation.signs 16 0x6532b671632061206052653250b1b0736571703171ba63b887b381b3b671b731) = box19941_21_gram106_run0 :=
  box19941_21_gram106_run0_eq

private def box19941_21_gram106_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram106_run0 0 0 4 11 (59244553927812) false).map Grid.toRows)
private def box19941_21_gram106_left : Option (Grid 12) := box19941_21_gram106_leftRows.map Grid.ofRows
private theorem box19941_21_gram106_left_eq : splitChild? row19941Orientation.signs box19941_21_gram106_run0 0 0 4 11 (59244553927812) false = box19941_21_gram106_left := by decide +kernel

private def box19941_21_gram106_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram106_run0 0 0 4 11 (59244553927812) true).map Grid.toRows)
private def box19941_21_gram106_right : Option (Grid 12) := box19941_21_gram106_rightRows.map Grid.ofRows
private theorem box19941_21_gram106_right_eq : splitChild? row19941Orientation.signs box19941_21_gram106_run0 0 0 4 11 (59244553927812) true = box19941_21_gram106_right := by decide +kernel

private def box19941_21_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram106_left.bind (run row19941Orientation.signs 23 0xb6a761b4a6b1b6a761b4a6b164b1b6716120b6a761b460b48073a6b1b6717031612071baa1b461b460b464b140b1))).map Grid.toRows)
private def box19941_21_gram107_run0 : Option (Grid 12) := box19941_21_gram107_run0Rows.map Grid.ofRows
private theorem box19941_21_gram107_run0_eq : (box19941_21_gram106_left.bind (run row19941Orientation.signs 23 0xb6a761b4a6b1b6a761b4a6b164b1b6716120b6a761b460b48073a6b1b6717031612071baa1b461b460b464b140b1)) = box19941_21_gram107_run0 := by decide +kernel

private theorem box19941_21_gram107_run : box19941_21_gram106_left.bind (run row19941Orientation.signs 23 0xb6a761b4a6b1b6a761b4a6b164b1b6716120b6a761b460b48073a6b1b6717031612071baa1b461b460b464b140b1) = box19941_21_gram107_run0 :=
  box19941_21_gram107_run0_eq

private def box19941_21_gram107_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram107_run0 0 0 1 11 (64960212550387) false).map Grid.toRows)
private def box19941_21_gram107_left : Option (Grid 12) := box19941_21_gram107_leftRows.map Grid.ofRows
private theorem box19941_21_gram107_left_eq : splitChild? row19941Orientation.signs box19941_21_gram107_run0 0 0 1 11 (64960212550387) false = box19941_21_gram107_left := by decide +kernel

private def box19941_21_gram107_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram107_run0 0 0 1 11 (64960212550387) true).map Grid.toRows)
private def box19941_21_gram107_right : Option (Grid 12) := box19941_21_gram107_rightRows.map Grid.ofRows
private theorem box19941_21_gram107_right_eq : splitChild? row19941Orientation.signs box19941_21_gram107_run0 0 0 1 11 (64960212550387) true = box19941_21_gram107_right := by decide +kernel

private def box19941_21_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram107_left.bind (run row19941Orientation.signs 32 0x8094906292719761726121b5b26561b49764b6546152653264b1b6a16370726061302130321021b5b26561b460b49184b654653264b0637060b4b671703184b074ba71baa1b4b652605274b154b150b140b1b251b051b731))).map Grid.toRows)
private def box19941_21_gram108_run0 : Option (Grid 12) := box19941_21_gram108_run0Rows.map Grid.ofRows
private theorem box19941_21_gram108_run0_eq : (box19941_21_gram107_left.bind (run row19941Orientation.signs 32 0x8094906292719761726121b5b26561b49764b6546152653264b1b6a16370726061302130321021b5b26561b460b49184b654653264b0637060b4b671703184b074ba71baa1b4b652605274b154b150b140b1b251b051b731)) = box19941_21_gram108_run0 := by decide +kernel

private def box19941_21_gram108_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram108_run0.bind (run row19941Orientation.signs 12 0x8094906292719761726121b5b26561b49764b65461526532))).map Grid.toRows)
private def box19941_21_gram108_run32 : Option (Grid 12) := box19941_21_gram108_run32Rows.map Grid.ofRows
private theorem box19941_21_gram108_run32_eq : (box19941_21_gram108_run0.bind (run row19941Orientation.signs 12 0x8094906292719761726121b5b26561b49764b65461526532)) = box19941_21_gram108_run32 := by decide +kernel

private theorem box19941_21_gram108_run : box19941_21_gram107_left.bind (run row19941Orientation.signs 44 0x8094906292719761726121b5b26561b49764b6546152653264b1b6a16370726061302130321021b5b26561b460b49184b654653264b0637060b4b671703184b074ba71baa1b4b652605274b154b150b140b1b251b051b731) = box19941_21_gram108_run32 :=
  run_from_eq row19941Orientation.signs 32 12 0x8094906292719761726121b5b26561b49764b6546152653264b1b6a16370726061302130321021b5b26561b460b49184b654653264b0637060b4b671703184b074ba71baa1b4b652605274b154b150b140b1b251b051b731 box19941_21_gram108_run0_eq (box19941_21_gram108_run32_eq)

def box19941_21_gram108 : Tree 12 := .close 44 0x8094906292719761726121b5b26561b49764b6546152653264b1b6a16370726061302130321021b5b26561b460b49184b654653264b0637060b4b671703184b074ba71baa1b4b652605274b154b150b140b1b251b051b731
private theorem box19941_21_gram108_checked : box19941_21_gram108.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram107_left = true :=
  Tree.checkToFrom_close_eq box19941_21_gram108_run (by decide +kernel)

private def box19941_21_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram107_right.bind (run row19941Orientation.signs 32 0x809490629271976172616130637561b460b491849764b6546052653275b164b150b140b1b67184b06370612074ba71bab6a761b460b481b3b0736052a6b174b164b154b150b140b1b671b731b031))).map Grid.toRows)
private def box19941_21_gram109_run0 : Option (Grid 12) := box19941_21_gram109_run0Rows.map Grid.ofRows
private theorem box19941_21_gram109_run0_eq : (box19941_21_gram107_right.bind (run row19941Orientation.signs 32 0x809490629271976172616130637561b460b491849764b6546052653275b164b150b140b1b67184b06370612074ba71bab6a761b460b481b3b0736052a6b174b164b154b150b140b1b671b731b031)) = box19941_21_gram109_run0 := by decide +kernel

private def box19941_21_gram109_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram109_run0.bind (run row19941Orientation.signs 7 0x8094906292719761726161306375))).map Grid.toRows)
private def box19941_21_gram109_run32 : Option (Grid 12) := box19941_21_gram109_run32Rows.map Grid.ofRows
private theorem box19941_21_gram109_run32_eq : (box19941_21_gram109_run0.bind (run row19941Orientation.signs 7 0x8094906292719761726161306375)) = box19941_21_gram109_run32 := by decide +kernel

private theorem box19941_21_gram109_run : box19941_21_gram107_right.bind (run row19941Orientation.signs 39 0x809490629271976172616130637561b460b491849764b6546052653275b164b150b140b1b67184b06370612074ba71bab6a761b460b481b3b0736052a6b174b164b154b150b140b1b671b731b031) = box19941_21_gram109_run32 :=
  run_from_eq row19941Orientation.signs 32 7 0x809490629271976172616130637561b460b491849764b6546052653275b164b150b140b1b67184b06370612074ba71bab6a761b460b481b3b0736052a6b174b164b154b150b140b1b671b731b031 box19941_21_gram109_run0_eq (box19941_21_gram109_run32_eq)

def box19941_21_gram109 : Tree 12 := .close 39 0x809490629271976172616130637561b460b491849764b6546052653275b164b150b140b1b67184b06370612074ba71bab6a761b460b481b3b0736052a6b174b164b154b150b140b1b671b731b031
private theorem box19941_21_gram109_checked : box19941_21_gram109.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram107_right = true :=
  Tree.checkToFrom_close_eq box19941_21_gram109_run (by decide +kernel)

def box19941_21_gram107 : Tree 12 := .split 23 0xb6a761b4a6b1b6a761b4a6b164b1b6716120b6a761b460b48073a6b1b6717031612071baa1b461b460b464b140b1 1 11 (64960212550387) box19941_21_gram108 box19941_21_gram109
private theorem box19941_21_gram107_checked : box19941_21_gram107.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram106_left = true :=
  Tree.checkToFrom_split_eq box19941_21_gram107_run box19941_21_gram107_left_eq box19941_21_gram107_right_eq box19941_21_gram108_checked box19941_21_gram109_checked

private def box19941_21_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram106_right.bind (run row19941Orientation.signs 21 0x60a7a675a0b460b4b073a6b1a5b175b1b7a1b671b7417031612074ba71bab1a7a1b461b460b464b140b1))).map Grid.toRows)
private def box19941_21_gram110_run0 : Option (Grid 12) := box19941_21_gram110_run0Rows.map Grid.ofRows
private theorem box19941_21_gram110_run0_eq : (box19941_21_gram106_right.bind (run row19941Orientation.signs 21 0x60a7a675a0b460b4b073a6b1a5b175b1b7a1b671b7417031612074ba71bab1a7a1b461b460b464b140b1)) = box19941_21_gram110_run0 := by decide +kernel

private theorem box19941_21_gram110_run : box19941_21_gram106_right.bind (run row19941Orientation.signs 21 0x60a7a675a0b460b4b073a6b1a5b175b1b7a1b671b7417031612074ba71bab1a7a1b461b460b464b140b1) = box19941_21_gram110_run0 :=
  box19941_21_gram110_run0_eq

def box19941_21_gram110 : Tree 12 := .close 21 0x60a7a675a0b460b4b073a6b1a5b175b1b7a1b671b7417031612074ba71bab1a7a1b461b460b464b140b1
private theorem box19941_21_gram110_checked : box19941_21_gram110.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram106_right = true :=
  Tree.checkToFrom_close_eq box19941_21_gram110_run (by decide +kernel)

def box19941_21_gram106 : Tree 12 := .split 16 0x6532b671632061206052653250b1b0736571703171ba63b887b381b3b671b731 4 11 (59244553927812) box19941_21_gram107 box19941_21_gram110
private theorem box19941_21_gram106_checked : box19941_21_gram106.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram105_left = true :=
  Tree.checkToFrom_split_eq box19941_21_gram106_run box19941_21_gram106_left_eq box19941_21_gram106_right_eq box19941_21_gram107_checked box19941_21_gram110_checked

private def box19941_21_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram105_right.bind (run row19941Orientation.signs 32 0x6052654060b460526532635164b061b0b6803210869421536052653284b064b06320531080b36052653250b140b1b6716571b03163206120b073605270b150b1b073))).map Grid.toRows)
private def box19941_21_gram111_run0 : Option (Grid 12) := box19941_21_gram111_run0Rows.map Grid.ofRows
private theorem box19941_21_gram111_run0_eq : (box19941_21_gram105_right.bind (run row19941Orientation.signs 32 0x6052654060b460526532635164b061b0b6803210869421536052653284b064b06320531080b36052653250b140b1b6716571b03163206120b073605270b150b1b073)) = box19941_21_gram111_run0 := by decide +kernel

private def box19941_21_gram111_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram111_run0.bind (run row19941Orientation.signs 1 0x6052))).map Grid.toRows)
private def box19941_21_gram111_run32 : Option (Grid 12) := box19941_21_gram111_run32Rows.map Grid.ofRows
private theorem box19941_21_gram111_run32_eq : (box19941_21_gram111_run0.bind (run row19941Orientation.signs 1 0x6052)) = box19941_21_gram111_run32 := by decide +kernel

private theorem box19941_21_gram111_run : box19941_21_gram105_right.bind (run row19941Orientation.signs 33 0x6052654060b460526532635164b061b0b6803210869421536052653284b064b06320531080b36052653250b140b1b6716571b03163206120b073605270b150b1b073) = box19941_21_gram111_run32 :=
  run_from_eq row19941Orientation.signs 32 1 0x6052654060b460526532635164b061b0b6803210869421536052653284b064b06320531080b36052653250b140b1b6716571b03163206120b073605270b150b1b073 box19941_21_gram111_run0_eq (box19941_21_gram111_run32_eq)

def box19941_21_gram111 : Tree 12 := .close 33 0x6052654060b460526532635164b061b0b6803210869421536052653284b064b06320531080b36052653250b140b1b6716571b03163206120b073605270b150b1b073
private theorem box19941_21_gram111_checked : box19941_21_gram111.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram105_right = true :=
  Tree.checkToFrom_close_eq box19941_21_gram111_run (by decide +kernel)

def box19941_21_gram105 : Tree 12 := .split 10 0xa051705175baa5b1a1b4b65254b1b251b051b731 3 11 (-127832457398718) box19941_21_gram106 box19941_21_gram111
private theorem box19941_21_gram105_checked : box19941_21_gram105.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram99_right = true :=
  Tree.checkToFrom_split_eq box19941_21_gram105_run box19941_21_gram105_left_eq box19941_21_gram105_right_eq box19941_21_gram106_checked box19941_21_gram111_checked

def box19941_21_gram99 : Tree 12 := .split 0 0x0 1 11 (59244553927812) box19941_21_gram100 box19941_21_gram105
theorem box19941_21_gram99_checked : box19941_21_gram99.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram81_right = true :=
  Tree.checkToFrom_split_eq box19941_21_gram99_run box19941_21_gram99_left_eq box19941_21_gram99_right_eq box19941_21_gram100_checked box19941_21_gram105_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
