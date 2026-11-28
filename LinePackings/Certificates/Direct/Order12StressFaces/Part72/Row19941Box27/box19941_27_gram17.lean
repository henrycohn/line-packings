module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box27.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box27.Bounds

/-! # Gram checks for row 19941 on coherence interval 27

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box19941_27_gram17_run : box19941_27_gram16_left.bind (run row19941Orientation.signs 0 0x0) = box19941_27_gram16_left :=
  run_from_zero row19941Orientation.signs 0 box19941_27_gram16_left

private def box19941_27_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram16_left 0 0 1 11 (39525703556789) false).map Grid.toRows)
private def box19941_27_gram17_left : Option (Grid 12) := box19941_27_gram17_leftRows.map Grid.ofRows
private theorem box19941_27_gram17_left_eq : splitChild? row19941Orientation.signs box19941_27_gram16_left 0 0 1 11 (39525703556789) false = box19941_27_gram17_left := by decide +kernel

private def box19941_27_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram16_left 0 0 1 11 (39525703556789) true).map Grid.toRows)
private def box19941_27_gram17_right : Option (Grid 12) := box19941_27_gram17_rightRows.map Grid.ofRows
private theorem box19941_27_gram17_right_eq : splitChild? row19941Orientation.signs box19941_27_gram16_left 0 0 1 11 (39525703556789) true = box19941_27_gram17_right := by decide +kernel

private def box19941_27_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram17_left.bind (run row19941Orientation.signs 9 0x81b0431042b5b65254b140b1b251b731b031))).map Grid.toRows)
private def box19941_27_gram18_run0 : Option (Grid 12) := box19941_27_gram18_run0Rows.map Grid.ofRows
private theorem box19941_27_gram18_run0_eq : (box19941_27_gram17_left.bind (run row19941Orientation.signs 9 0x81b0431042b5b65254b140b1b251b731b031)) = box19941_27_gram18_run0 := by decide +kernel

private theorem box19941_27_gram18_run : box19941_27_gram17_left.bind (run row19941Orientation.signs 9 0x81b0431042b5b65254b140b1b251b731b031) = box19941_27_gram18_run0 :=
  box19941_27_gram18_run0_eq

private def box19941_27_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram18_run0 0 0 3 11 (-129890654105475) false).map Grid.toRows)
private def box19941_27_gram18_left : Option (Grid 12) := box19941_27_gram18_leftRows.map Grid.ofRows
private theorem box19941_27_gram18_left_eq : splitChild? row19941Orientation.signs box19941_27_gram18_run0 0 0 3 11 (-129890654105475) false = box19941_27_gram18_left := by decide +kernel

private def box19941_27_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram18_run0 0 0 3 11 (-129890654105475) true).map Grid.toRows)
private def box19941_27_gram18_right : Option (Grid 12) := box19941_27_gram18_rightRows.map Grid.ofRows
private theorem box19941_27_gram18_right_eq : splitChild? row19941Orientation.signs box19941_27_gram18_run0 0 0 3 11 (-129890654105475) true = box19941_27_gram18_right := by decide +kernel

private def box19941_27_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram18_left.bind (run row19941Orientation.signs 9 0xb671803161b093b881b340b1b671b731b031))).map Grid.toRows)
private def box19941_27_gram19_run0 : Option (Grid 12) := box19941_27_gram19_run0Rows.map Grid.ofRows
private theorem box19941_27_gram19_run0_eq : (box19941_27_gram18_left.bind (run row19941Orientation.signs 9 0xb671803161b093b881b340b1b671b731b031)) = box19941_27_gram19_run0 := by decide +kernel

private theorem box19941_27_gram19_run : box19941_27_gram18_left.bind (run row19941Orientation.signs 9 0xb671803161b093b881b340b1b671b731b031) = box19941_27_gram19_run0 :=
  box19941_27_gram19_run0_eq

private def box19941_27_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram19_run0 0 0 4 11 (39525703556789) false).map Grid.toRows)
private def box19941_27_gram19_left : Option (Grid 12) := box19941_27_gram19_leftRows.map Grid.ofRows
private theorem box19941_27_gram19_left_eq : splitChild? row19941Orientation.signs box19941_27_gram19_run0 0 0 4 11 (39525703556789) false = box19941_27_gram19_left := by decide +kernel

private def box19941_27_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram19_run0 0 0 4 11 (39525703556789) true).map Grid.toRows)
private def box19941_27_gram19_right : Option (Grid 12) := box19941_27_gram19_rightRows.map Grid.ofRows
private theorem box19941_27_gram19_right_eq : splitChild? row19941Orientation.signs box19941_27_gram19_run0 0 0 4 11 (39525703556789) true = box19941_27_gram19_right := by decide +kernel

private def box19941_27_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram19_left.bind (run row19941Orientation.signs 32 0x90439062934093b86094b9439243904390626052653263b142b160b1b6719031503161b02130321093b861b42153b94392436052b671534164b061b054ba93b8a5b450b4918484b34253b94354b143b142b140b1))).map Grid.toRows)
private def box19941_27_gram20_run0 : Option (Grid 12) := box19941_27_gram20_run0Rows.map Grid.ofRows
private theorem box19941_27_gram20_run0_eq : (box19941_27_gram19_left.bind (run row19941Orientation.signs 32 0x90439062934093b86094b9439243904390626052653263b142b160b1b6719031503161b02130321093b861b42153b94392436052b671534164b061b054ba93b8a5b450b4918484b34253b94354b143b142b140b1)) = box19941_27_gram20_run0 := by decide +kernel

private def box19941_27_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram20_run0.bind (run row19941Orientation.signs 10 0x90439062934093b86094b9439243904390626052))).map Grid.toRows)
private def box19941_27_gram20_run32 : Option (Grid 12) := box19941_27_gram20_run32Rows.map Grid.ofRows
private theorem box19941_27_gram20_run32_eq : (box19941_27_gram20_run0.bind (run row19941Orientation.signs 10 0x90439062934093b86094b9439243904390626052)) = box19941_27_gram20_run32 := by decide +kernel

private theorem box19941_27_gram20_run : box19941_27_gram19_left.bind (run row19941Orientation.signs 42 0x90439062934093b86094b9439243904390626052653263b142b160b1b6719031503161b02130321093b861b42153b94392436052b671534164b061b054ba93b8a5b450b4918484b34253b94354b143b142b140b1) = box19941_27_gram20_run32 :=
  run_from_eq row19941Orientation.signs 32 10 0x90439062934093b86094b9439243904390626052653263b142b160b1b6719031503161b02130321093b861b42153b94392436052b671534164b061b054ba93b8a5b450b4918484b34253b94354b143b142b140b1 box19941_27_gram20_run0_eq (box19941_27_gram20_run32_eq)

def box19941_27_gram20 : Tree 12 := .close 42 0x90439062934093b86094b9439243904390626052653263b142b160b1b6719031503161b02130321093b861b42153b94392436052b671534164b061b054ba93b8a5b450b4918484b34253b94354b143b142b140b1
private theorem box19941_27_gram20_checked : box19941_27_gram20.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram19_left = true :=
  Tree.checkToFrom_close_eq box19941_27_gram20_run (by decide +kernel)

private def box19941_27_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram19_right.bind (run row19941Orientation.signs 5 0x42b1938484b343b184b0))).map Grid.toRows)
private def box19941_27_gram21_run0 : Option (Grid 12) := box19941_27_gram21_run0Rows.map Grid.ofRows
private theorem box19941_27_gram21_run0_eq : (box19941_27_gram19_right.bind (run row19941Orientation.signs 5 0x42b1938484b343b184b0)) = box19941_27_gram21_run0 := by decide +kernel

private theorem box19941_27_gram21_run : box19941_27_gram19_right.bind (run row19941Orientation.signs 5 0x42b1938484b343b184b0) = box19941_27_gram21_run0 :=
  box19941_27_gram21_run0_eq

private def box19941_27_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram21_run0 0 0 4 11 (45173512966082) false).map Grid.toRows)
private def box19941_27_gram21_left : Option (Grid 12) := box19941_27_gram21_leftRows.map Grid.ofRows
private theorem box19941_27_gram21_left_eq : splitChild? row19941Orientation.signs box19941_27_gram21_run0 0 0 4 11 (45173512966082) false = box19941_27_gram21_left := by decide +kernel

private def box19941_27_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram21_run0 0 0 4 11 (45173512966082) true).map Grid.toRows)
private def box19941_27_gram21_right : Option (Grid 12) := box19941_27_gram21_rightRows.map Grid.ofRows
private theorem box19941_27_gram21_right_eq : splitChild? row19941Orientation.signs box19941_27_gram21_run0 0 0 4 11 (45173512966082) true = box19941_27_gram21_right := by decide +kernel

private def box19941_27_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram21_left.bind (run row19941Orientation.signs 24 0x80949062609492439043906293b8b9439243605260b1903193b861b450b4918484b34253b94354b143b142b140b164b0))).map Grid.toRows)
private def box19941_27_gram22_run0 : Option (Grid 12) := box19941_27_gram22_run0Rows.map Grid.ofRows
private theorem box19941_27_gram22_run0_eq : (box19941_27_gram21_left.bind (run row19941Orientation.signs 24 0x80949062609492439043906293b8b9439243605260b1903193b861b450b4918484b34253b94354b143b142b140b164b0)) = box19941_27_gram22_run0 := by decide +kernel

private theorem box19941_27_gram22_run : box19941_27_gram21_left.bind (run row19941Orientation.signs 24 0x80949062609492439043906293b8b9439243605260b1903193b861b450b4918484b34253b94354b143b142b140b164b0) = box19941_27_gram22_run0 :=
  box19941_27_gram22_run0_eq

def box19941_27_gram22 : Tree 12 := .close 24 0x80949062609492439043906293b8b9439243605260b1903193b861b450b4918484b34253b94354b143b142b140b164b0
private theorem box19941_27_gram22_checked : box19941_27_gram22.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram21_left = true :=
  Tree.checkToFrom_close_eq box19941_27_gram22_run (by decide +kernel)

private def box19941_27_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram21_right.bind (run row19941Orientation.signs 32 0x409390629260934093b86094b94392439043906242b193b86094b94392439043906260329031213093b8b94392436052324050b49384918484b3425354b143b184b064b0))).map Grid.toRows)
private def box19941_27_gram23_run0 : Option (Grid 12) := box19941_27_gram23_run0Rows.map Grid.ofRows
private theorem box19941_27_gram23_run0_eq : (box19941_27_gram21_right.bind (run row19941Orientation.signs 32 0x409390629260934093b86094b94392439043906242b193b86094b94392439043906260329031213093b8b94392436052324050b49384918484b3425354b143b184b064b0)) = box19941_27_gram23_run0 := by decide +kernel

private def box19941_27_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram23_run0.bind (run row19941Orientation.signs 2 0x40939062))).map Grid.toRows)
private def box19941_27_gram23_run32 : Option (Grid 12) := box19941_27_gram23_run32Rows.map Grid.ofRows
private theorem box19941_27_gram23_run32_eq : (box19941_27_gram23_run0.bind (run row19941Orientation.signs 2 0x40939062)) = box19941_27_gram23_run32 := by decide +kernel

private theorem box19941_27_gram23_run : box19941_27_gram21_right.bind (run row19941Orientation.signs 34 0x409390629260934093b86094b94392439043906242b193b86094b94392439043906260329031213093b8b94392436052324050b49384918484b3425354b143b184b064b0) = box19941_27_gram23_run32 :=
  run_from_eq row19941Orientation.signs 32 2 0x409390629260934093b86094b94392439043906242b193b86094b94392439043906260329031213093b8b94392436052324050b49384918484b3425354b143b184b064b0 box19941_27_gram23_run0_eq (box19941_27_gram23_run32_eq)

def box19941_27_gram23 : Tree 12 := .close 34 0x409390629260934093b86094b94392439043906242b193b86094b94392439043906260329031213093b8b94392436052324050b49384918484b3425354b143b184b064b0
private theorem box19941_27_gram23_checked : box19941_27_gram23.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram21_right = true :=
  Tree.checkToFrom_close_eq box19941_27_gram23_run (by decide +kernel)

def box19941_27_gram21 : Tree 12 := .split 5 0x42b1938484b343b184b0 4 11 (45173512966082) box19941_27_gram22 box19941_27_gram23
private theorem box19941_27_gram21_checked : box19941_27_gram21.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram19_right = true :=
  Tree.checkToFrom_split_eq box19941_27_gram21_run box19941_27_gram21_left_eq box19941_27_gram21_right_eq box19941_27_gram22_checked box19941_27_gram23_checked

def box19941_27_gram19 : Tree 12 := .split 9 0xb671803161b093b881b340b1b671b731b031 4 11 (39525703556789) box19941_27_gram20 box19941_27_gram21
private theorem box19941_27_gram19_checked : box19941_27_gram19.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram18_left = true :=
  Tree.checkToFrom_split_eq box19941_27_gram19_run box19941_27_gram19_left_eq box19941_27_gram19_right_eq box19941_27_gram20_checked box19941_27_gram21_checked

private def box19941_27_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram18_right.bind (run row19941Orientation.signs 6 0x657161b0b671803181b3b031))).map Grid.toRows)
private def box19941_27_gram24_run0 : Option (Grid 12) := box19941_27_gram24_run0Rows.map Grid.ofRows
private theorem box19941_27_gram24_run0_eq : (box19941_27_gram18_right.bind (run row19941Orientation.signs 6 0x657161b0b671803181b3b031)) = box19941_27_gram24_run0 := by decide +kernel

private theorem box19941_27_gram24_run : box19941_27_gram18_right.bind (run row19941Orientation.signs 6 0x657161b0b671803181b3b031) = box19941_27_gram24_run0 :=
  box19941_27_gram24_run0_eq

private def box19941_27_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram24_run0 0 0 4 11 (39525703556789) false).map Grid.toRows)
private def box19941_27_gram24_left : Option (Grid 12) := box19941_27_gram24_leftRows.map Grid.ofRows
private theorem box19941_27_gram24_left_eq : splitChild? row19941Orientation.signs box19941_27_gram24_run0 0 0 4 11 (39525703556789) false = box19941_27_gram24_left := by decide +kernel

private def box19941_27_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram24_run0 0 0 4 11 (39525703556789) true).map Grid.toRows)
private def box19941_27_gram24_right : Option (Grid 12) := box19941_27_gram24_rightRows.map Grid.ofRows
private theorem box19941_27_gram24_right_eq : splitChild? row19941Orientation.signs box19941_27_gram24_run0 0 0 4 11 (39525703556789) true = box19941_27_gram24_right := by decide +kernel

private def box19941_27_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram24_left.bind (run row19941Orientation.signs 27 0x9043906293b86094b943924390439062605265326351903164b061b093b850b4b9439243605254ba50b49384918484b3425354b143b1))).map Grid.toRows)
private def box19941_27_gram25_run0 : Option (Grid 12) := box19941_27_gram25_run0Rows.map Grid.ofRows
private theorem box19941_27_gram25_run0_eq : (box19941_27_gram24_left.bind (run row19941Orientation.signs 27 0x9043906293b86094b943924390439062605265326351903164b061b093b850b4b9439243605254ba50b49384918484b3425354b143b1)) = box19941_27_gram25_run0 := by decide +kernel

private theorem box19941_27_gram25_run : box19941_27_gram24_left.bind (run row19941Orientation.signs 27 0x9043906293b86094b943924390439062605265326351903164b061b093b850b4b9439243605254ba50b49384918484b3425354b143b1) = box19941_27_gram25_run0 :=
  box19941_27_gram25_run0_eq

def box19941_27_gram25 : Tree 12 := .close 27 0x9043906293b86094b943924390439062605265326351903164b061b093b850b4b9439243605254ba50b49384918484b3425354b143b1
private theorem box19941_27_gram25_checked : box19941_27_gram25.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram24_left = true :=
  Tree.checkToFrom_close_eq box19941_27_gram25_run (by decide +kernel)

private def box19941_27_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram24_right.bind (run row19941Orientation.signs 32 0x813080944093906293b86094b943924390439062603242b164b0b2402130321093b8908342532153b943924342b1b67161b093b8b9436052534150b4938484b3425354b143b1))).map Grid.toRows)
private def box19941_27_gram26_run0 : Option (Grid 12) := box19941_27_gram26_run0Rows.map Grid.ofRows
private theorem box19941_27_gram26_run0_eq : (box19941_27_gram24_right.bind (run row19941Orientation.signs 32 0x813080944093906293b86094b943924390439062603242b164b0b2402130321093b8908342532153b943924342b1b67161b093b8b9436052534150b4938484b3425354b143b1)) = box19941_27_gram26_run0 := by decide +kernel

private def box19941_27_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram26_run0.bind (run row19941Orientation.signs 3 0x813080944093))).map Grid.toRows)
private def box19941_27_gram26_run32 : Option (Grid 12) := box19941_27_gram26_run32Rows.map Grid.ofRows
private theorem box19941_27_gram26_run32_eq : (box19941_27_gram26_run0.bind (run row19941Orientation.signs 3 0x813080944093)) = box19941_27_gram26_run32 := by decide +kernel

private theorem box19941_27_gram26_run : box19941_27_gram24_right.bind (run row19941Orientation.signs 35 0x813080944093906293b86094b943924390439062603242b164b0b2402130321093b8908342532153b943924342b1b67161b093b8b9436052534150b4938484b3425354b143b1) = box19941_27_gram26_run32 :=
  run_from_eq row19941Orientation.signs 32 3 0x813080944093906293b86094b943924390439062603242b164b0b2402130321093b8908342532153b943924342b1b67161b093b8b9436052534150b4938484b3425354b143b1 box19941_27_gram26_run0_eq (box19941_27_gram26_run32_eq)

def box19941_27_gram26 : Tree 12 := .close 35 0x813080944093906293b86094b943924390439062603242b164b0b2402130321093b8908342532153b943924342b1b67161b093b8b9436052534150b4938484b3425354b143b1
private theorem box19941_27_gram26_checked : box19941_27_gram26.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram24_right = true :=
  Tree.checkToFrom_close_eq box19941_27_gram26_run (by decide +kernel)

def box19941_27_gram24 : Tree 12 := .split 6 0x657161b0b671803181b3b031 4 11 (39525703556789) box19941_27_gram25 box19941_27_gram26
private theorem box19941_27_gram24_checked : box19941_27_gram24.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram18_right = true :=
  Tree.checkToFrom_split_eq box19941_27_gram24_run box19941_27_gram24_left_eq box19941_27_gram24_right_eq box19941_27_gram25_checked box19941_27_gram26_checked

def box19941_27_gram18 : Tree 12 := .split 9 0x81b0431042b5b65254b140b1b251b731b031 3 11 (-129890654105475) box19941_27_gram19 box19941_27_gram24
private theorem box19941_27_gram18_checked : box19941_27_gram18.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram17_left = true :=
  Tree.checkToFrom_split_eq box19941_27_gram18_run box19941_27_gram18_left_eq box19941_27_gram18_right_eq box19941_27_gram19_checked box19941_27_gram24_checked

private def box19941_27_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram17_right.bind (run row19941Orientation.signs 5 0xb65254b1b671b051b731))).map Grid.toRows)
private def box19941_27_gram27_run0 : Option (Grid 12) := box19941_27_gram27_run0Rows.map Grid.ofRows
private theorem box19941_27_gram27_run0_eq : (box19941_27_gram17_right.bind (run row19941Orientation.signs 5 0xb65254b1b671b051b731)) = box19941_27_gram27_run0 := by decide +kernel

private theorem box19941_27_gram27_run : box19941_27_gram17_right.bind (run row19941Orientation.signs 5 0xb65254b1b671b051b731) = box19941_27_gram27_run0 :=
  box19941_27_gram27_run0_eq

private def box19941_27_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram27_run0 0 0 3 11 (-129890654105475) false).map Grid.toRows)
private def box19941_27_gram27_left : Option (Grid 12) := box19941_27_gram27_leftRows.map Grid.ofRows
private theorem box19941_27_gram27_left_eq : splitChild? row19941Orientation.signs box19941_27_gram27_run0 0 0 3 11 (-129890654105475) false = box19941_27_gram27_left := by decide +kernel

private def box19941_27_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram27_run0 0 0 3 11 (-129890654105475) true).map Grid.toRows)
private def box19941_27_gram27_right : Option (Grid 12) := box19941_27_gram27_rightRows.map Grid.ofRows
private theorem box19941_27_gram27_right_eq : splitChild? row19941Orientation.signs box19941_27_gram27_run0 0 0 3 11 (-129890654105475) true = box19941_27_gram27_right := by decide +kernel

private def box19941_27_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram27_left.bind (run row19941Orientation.signs 32 0x2153b67161b021303210b67161b0213032102153b67161b032102153b67161b0b6715341803161b081b3605243b1b671657181b061b0431050b470b140b1b0317183b073708193b887b381b3b671b731))).map Grid.toRows)
private def box19941_27_gram28_run0 : Option (Grid 12) := box19941_27_gram28_run0Rows.map Grid.ofRows
private theorem box19941_27_gram28_run0_eq : (box19941_27_gram27_left.bind (run row19941Orientation.signs 32 0x2153b67161b021303210b67161b0213032102153b67161b032102153b67161b0b6715341803161b081b3605243b1b671657181b061b0431050b470b140b1b0317183b073708193b887b381b3b671b731)) = box19941_27_gram28_run0 := by decide +kernel

private def box19941_27_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram28_run0.bind (run row19941Orientation.signs 8 0x2153b67161b021303210b67161b02130))).map Grid.toRows)
private def box19941_27_gram28_run32 : Option (Grid 12) := box19941_27_gram28_run32Rows.map Grid.ofRows
private theorem box19941_27_gram28_run32_eq : (box19941_27_gram28_run0.bind (run row19941Orientation.signs 8 0x2153b67161b021303210b67161b02130)) = box19941_27_gram28_run32 := by decide +kernel

private theorem box19941_27_gram28_run : box19941_27_gram27_left.bind (run row19941Orientation.signs 40 0x2153b67161b021303210b67161b0213032102153b67161b032102153b67161b0b6715341803161b081b3605243b1b671657181b061b0431050b470b140b1b0317183b073708193b887b381b3b671b731) = box19941_27_gram28_run32 :=
  run_from_eq row19941Orientation.signs 32 8 0x2153b67161b021303210b67161b0213032102153b67161b032102153b67161b0b6715341803161b081b3605243b1b671657181b061b0431050b470b140b1b0317183b073708193b887b381b3b671b731 box19941_27_gram28_run0_eq (box19941_27_gram28_run32_eq)

private def box19941_27_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram28_run32 0 0 4 11 (39525703556789) false).map Grid.toRows)
private def box19941_27_gram28_left : Option (Grid 12) := box19941_27_gram28_leftRows.map Grid.ofRows
private theorem box19941_27_gram28_left_eq : splitChild? row19941Orientation.signs box19941_27_gram28_run32 0 0 4 11 (39525703556789) false = box19941_27_gram28_left := by decide +kernel

private def box19941_27_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram28_run32 0 0 4 11 (39525703556789) true).map Grid.toRows)
private def box19941_27_gram28_right : Option (Grid 12) := box19941_27_gram28_rightRows.map Grid.ofRows
private theorem box19941_27_gram28_right_eq : splitChild? row19941Orientation.signs box19941_27_gram28_run32 0 0 4 11 (39525703556789) true = box19941_27_gram28_right := by decide +kernel

private def box19941_27_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram28_left.bind (run row19941Orientation.signs 32 0x2096609490649243904390626052653264b1923161b0b6806350321093b842b521b5b26561b48694b054506264b160b161b0b680b940907661b460b48694976460526532635164b061b0b68086949084b6526052653250b1b2515341904184b064b0743074ba50b4918454b143b140b1635184b0))).map Grid.toRows)
private def box19941_27_gram29_run0 : Option (Grid 12) := box19941_27_gram29_run0Rows.map Grid.ofRows
private theorem box19941_27_gram29_run0_eq : (box19941_27_gram28_left.bind (run row19941Orientation.signs 32 0x2096609490649243904390626052653264b1923161b0b6806350321093b842b521b5b26561b48694b054506264b160b161b0b680b940907661b460b48694976460526532635164b061b0b68086949084b6526052653250b1b2515341904184b064b0743074ba50b4918454b143b140b1635184b0)) = box19941_27_gram29_run0 := by decide +kernel

private def box19941_27_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram29_run0.bind (run row19941Orientation.signs 26 0x2096609490649243904390626052653264b1923161b0b6806350321093b842b521b5b26561b48694b054506264b160b161b0b680))).map Grid.toRows)
private def box19941_27_gram29_run32 : Option (Grid 12) := box19941_27_gram29_run32Rows.map Grid.ofRows
private theorem box19941_27_gram29_run32_eq : (box19941_27_gram29_run0.bind (run row19941Orientation.signs 26 0x2096609490649243904390626052653264b1923161b0b6806350321093b842b521b5b26561b48694b054506264b160b161b0b680)) = box19941_27_gram29_run32 := by decide +kernel

private theorem box19941_27_gram29_run : box19941_27_gram28_left.bind (run row19941Orientation.signs 58 0x2096609490649243904390626052653264b1923161b0b6806350321093b842b521b5b26561b48694b054506264b160b161b0b680b940907661b460b48694976460526532635164b061b0b68086949084b6526052653250b1b2515341904184b064b0743074ba50b4918454b143b140b1635184b0) = box19941_27_gram29_run32 :=
  run_from_eq row19941Orientation.signs 32 26 0x2096609490649243904390626052653264b1923161b0b6806350321093b842b521b5b26561b48694b054506264b160b161b0b680b940907661b460b48694976460526532635164b061b0b68086949084b6526052653250b1b2515341904184b064b0743074ba50b4918454b143b140b1635184b0 box19941_27_gram29_run0_eq (box19941_27_gram29_run32_eq)

def box19941_27_gram29 : Tree 12 := .close 58 0x2096609490649243904390626052653264b1923161b0b6806350321093b842b521b5b26561b48694b054506264b160b161b0b680b940907661b460b48694976460526532635164b061b0b68086949084b6526052653250b1b2515341904184b064b0743074ba50b4918454b143b140b1635184b0
private theorem box19941_27_gram29_checked : box19941_27_gram29.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram28_left = true :=
  Tree.checkToFrom_close_eq box19941_27_gram29_run (by decide +kernel)

private def box19941_27_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram28_right.bind (run row19941Orientation.signs 32 0x60949084804390626052653292b160b140b1b651b251b05184b091b061b08490b980b6806350b94021305310321021b5b26561b486949184906250626052653264b160b140b1b05184b0b680635061b48694b0549243506264b142b160b161b0b68042b5b26561b4869460526532635164b061b0b6808694b652605265326351b25164b061b0b6802130321060b42153b6526052653250b1b251534190412130321050b486949184215354b143b1b671635184b064b061b021303210))).map Grid.toRows)
private def box19941_27_gram30_run0 : Option (Grid 12) := box19941_27_gram30_run0Rows.map Grid.ofRows
private theorem box19941_27_gram30_run0_eq : (box19941_27_gram28_right.bind (run row19941Orientation.signs 32 0x60949084804390626052653292b160b140b1b651b251b05184b091b061b08490b980b6806350b94021305310321021b5b26561b486949184906250626052653264b160b140b1b05184b0b680635061b48694b0549243506264b142b160b161b0b68042b5b26561b4869460526532635164b061b0b6808694b652605265326351b25164b061b0b6802130321060b42153b6526052653250b1b251534190412130321050b486949184215354b143b1b671635184b064b061b021303210)) = box19941_27_gram30_run0 := by decide +kernel

private def box19941_27_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram30_run0.bind (run row19941Orientation.signs 32 0x60949084804390626052653292b160b140b1b651b251b05184b091b061b08490b980b6806350b94021305310321021b5b26561b486949184906250626052653264b160b140b1b05184b0b680635061b48694b0549243506264b142b160b161b0b68042b5b26561b4869460526532635164b061b0b6808694b6526052))).map Grid.toRows)
private def box19941_27_gram30_run32 : Option (Grid 12) := box19941_27_gram30_run32Rows.map Grid.ofRows
private theorem box19941_27_gram30_run32_eq : (box19941_27_gram30_run0.bind (run row19941Orientation.signs 32 0x60949084804390626052653292b160b140b1b651b251b05184b091b061b08490b980b6806350b94021305310321021b5b26561b486949184906250626052653264b160b140b1b05184b0b680635061b48694b0549243506264b142b160b161b0b68042b5b26561b4869460526532635164b061b0b6808694b6526052)) = box19941_27_gram30_run32 := by decide +kernel

private def box19941_27_gram30_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram30_run32.bind (run row19941Orientation.signs 30 0x60949084804390626052653292b160b140b1b651b251b05184b091b061b08490b980b6806350b94021305310321021b5b26561b48694918490625062))).map Grid.toRows)
private def box19941_27_gram30_run64 : Option (Grid 12) := box19941_27_gram30_run64Rows.map Grid.ofRows
private theorem box19941_27_gram30_run64_eq : (box19941_27_gram30_run32.bind (run row19941Orientation.signs 30 0x60949084804390626052653292b160b140b1b651b251b05184b091b061b08490b980b6806350b94021305310321021b5b26561b48694918490625062)) = box19941_27_gram30_run64 := by decide +kernel

private theorem box19941_27_gram30_run : box19941_27_gram28_right.bind (run row19941Orientation.signs 94 0x60949084804390626052653292b160b140b1b651b251b05184b091b061b08490b980b6806350b94021305310321021b5b26561b486949184906250626052653264b160b140b1b05184b0b680635061b48694b0549243506264b142b160b161b0b68042b5b26561b4869460526532635164b061b0b6808694b652605265326351b25164b061b0b6802130321060b42153b6526052653250b1b251534190412130321050b486949184215354b143b1b671635184b064b061b021303210) = box19941_27_gram30_run64 :=
  run_from_eq row19941Orientation.signs 32 62 0x60949084804390626052653292b160b140b1b651b251b05184b091b061b08490b980b6806350b94021305310321021b5b26561b486949184906250626052653264b160b140b1b05184b0b680635061b48694b0549243506264b142b160b161b0b68042b5b26561b4869460526532635164b061b0b6808694b652605265326351b25164b061b0b6802130321060b42153b6526052653250b1b251534190412130321050b486949184215354b143b1b671635184b064b061b021303210 box19941_27_gram30_run0_eq (run_from_eq row19941Orientation.signs 32 30 0x60949084804390626052653292b160b140b1b651b251b05184b091b061b08490b980b6806350b94021305310321021b5b26561b486949184906250626052653264b160b140b1b05184b0b680635061b48694b0549243506264b142b160b161b0b68042b5b26561b4869460526532635164b061b0b6808694b6526052 box19941_27_gram30_run32_eq (box19941_27_gram30_run64_eq))

def box19941_27_gram30 : Tree 12 := .close 94 0x60949084804390626052653292b160b140b1b651b251b05184b091b061b08490b980b6806350b94021305310321021b5b26561b486949184906250626052653264b160b140b1b05184b0b680635061b48694b0549243506264b142b160b161b0b68042b5b26561b4869460526532635164b061b0b6808694b652605265326351b25164b061b0b6802130321060b42153b6526052653250b1b251534190412130321050b486949184215354b143b1b671635184b064b061b021303210
private theorem box19941_27_gram30_checked : box19941_27_gram30.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram28_right = true :=
  Tree.checkToFrom_close_eq box19941_27_gram30_run (by decide +kernel)

def box19941_27_gram28 : Tree 12 := .split 40 0x2153b67161b021303210b67161b0213032102153b67161b032102153b67161b0b6715341803161b081b3605243b1b671657181b061b0431050b470b140b1b0317183b073708193b887b381b3b671b731 4 11 (39525703556789) box19941_27_gram29 box19941_27_gram30
private theorem box19941_27_gram28_checked : box19941_27_gram28.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram27_left = true :=
  Tree.checkToFrom_split_eq box19941_27_gram28_run box19941_27_gram28_left_eq box19941_27_gram28_right_eq box19941_27_gram29_checked box19941_27_gram30_checked

private def box19941_27_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram27_right.bind (run row19941Orientation.signs 32 0x849664b58694653263b1b63186b064b061b0b64032102153b652605265326032b671635184b064b061b0b2103210215360526532b67163515341803161b081b3605243b150b1b67143b081b061b0652050b440b1b031))).map Grid.toRows)
private def box19941_27_gram31_run0 : Option (Grid 12) := box19941_27_gram31_run0Rows.map Grid.ofRows
private theorem box19941_27_gram31_run0_eq : (box19941_27_gram27_right.bind (run row19941Orientation.signs 32 0x849664b58694653263b1b63186b064b061b0b64032102153b652605265326032b671635184b064b061b0b2103210215360526532b67163515341803161b081b3605243b150b1b67143b081b061b0652050b440b1b031)) = box19941_27_gram31_run0 := by decide +kernel

private def box19941_27_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram31_run0.bind (run row19941Orientation.signs 11 0x849664b58694653263b1b63186b064b061b0b6403210))).map Grid.toRows)
private def box19941_27_gram31_run32 : Option (Grid 12) := box19941_27_gram31_run32Rows.map Grid.ofRows
private theorem box19941_27_gram31_run32_eq : (box19941_27_gram31_run0.bind (run row19941Orientation.signs 11 0x849664b58694653263b1b63186b064b061b0b6403210)) = box19941_27_gram31_run32 := by decide +kernel

private theorem box19941_27_gram31_run : box19941_27_gram27_right.bind (run row19941Orientation.signs 43 0x849664b58694653263b1b63186b064b061b0b64032102153b652605265326032b671635184b064b061b0b2103210215360526532b67163515341803161b081b3605243b150b1b67143b081b061b0652050b440b1b031) = box19941_27_gram31_run32 :=
  run_from_eq row19941Orientation.signs 32 11 0x849664b58694653263b1b63186b064b061b0b64032102153b652605265326032b671635184b064b061b0b2103210215360526532b67163515341803161b081b3605243b150b1b67143b081b061b0652050b440b1b031 box19941_27_gram31_run0_eq (box19941_27_gram31_run32_eq)

def box19941_27_gram31 : Tree 12 := .close 43 0x849664b58694653263b1b63186b064b061b0b64032102153b652605265326032b671635184b064b061b0b2103210215360526532b67163515341803161b081b3605243b150b1b67143b081b061b0652050b440b1b031
private theorem box19941_27_gram31_checked : box19941_27_gram31.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram27_right = true :=
  Tree.checkToFrom_close_eq box19941_27_gram31_run (by decide +kernel)

def box19941_27_gram27 : Tree 12 := .split 5 0xb65254b1b671b051b731 3 11 (-129890654105475) box19941_27_gram28 box19941_27_gram31
private theorem box19941_27_gram27_checked : box19941_27_gram27.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram17_right = true :=
  Tree.checkToFrom_split_eq box19941_27_gram27_run box19941_27_gram27_left_eq box19941_27_gram27_right_eq box19941_27_gram28_checked box19941_27_gram31_checked

def box19941_27_gram17 : Tree 12 := .split 0 0x0 1 11 (39525703556789) box19941_27_gram18 box19941_27_gram27
theorem box19941_27_gram17_checked : box19941_27_gram17.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram16_left = true :=
  Tree.checkToFrom_split_eq box19941_27_gram17_run box19941_27_gram17_left_eq box19941_27_gram17_right_eq box19941_27_gram18_checked box19941_27_gram27_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
