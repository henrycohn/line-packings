module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box28.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box28.Bounds

/-! # Gram checks for row 19941 on coherence interval 28

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box19941_28_gram17_run : box19941_28_gram16_left.bind (run row19941Orientation.signs 0 0x0) = box19941_28_gram16_left :=
  run_from_zero row19941Orientation.signs 0 box19941_28_gram16_left

private def box19941_28_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram16_left 0 0 1 11 (40051258604355) false).map Grid.toRows)
private def box19941_28_gram17_left : Option (Grid 12) := box19941_28_gram17_leftRows.map Grid.ofRows
private theorem box19941_28_gram17_left_eq : splitChild? row19941Orientation.signs box19941_28_gram16_left 0 0 1 11 (40051258604355) false = box19941_28_gram17_left := by decide +kernel

private def box19941_28_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram16_left 0 0 1 11 (40051258604355) true).map Grid.toRows)
private def box19941_28_gram17_right : Option (Grid 12) := box19941_28_gram17_rightRows.map Grid.ofRows
private theorem box19941_28_gram17_right_eq : splitChild? row19941Orientation.signs box19941_28_gram16_left 0 0 1 11 (40051258604355) true = box19941_28_gram17_right := by decide +kernel

private def box19941_28_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram17_left.bind (run row19941Orientation.signs 8 0x81b0431042b5b65254b140b1b731b031))).map Grid.toRows)
private def box19941_28_gram18_run0 : Option (Grid 12) := box19941_28_gram18_run0Rows.map Grid.ofRows
private theorem box19941_28_gram18_run0_eq : (box19941_28_gram17_left.bind (run row19941Orientation.signs 8 0x81b0431042b5b65254b140b1b731b031)) = box19941_28_gram18_run0 := by decide +kernel

private theorem box19941_28_gram18_run : box19941_28_gram17_left.bind (run row19941Orientation.signs 8 0x81b0431042b5b65254b140b1b731b031) = box19941_28_gram18_run0 :=
  box19941_28_gram18_run0_eq

private def box19941_28_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram18_run0 0 0 3 11 (-130234429369521) false).map Grid.toRows)
private def box19941_28_gram18_left : Option (Grid 12) := box19941_28_gram18_leftRows.map Grid.ofRows
private theorem box19941_28_gram18_left_eq : splitChild? row19941Orientation.signs box19941_28_gram18_run0 0 0 3 11 (-130234429369521) false = box19941_28_gram18_left := by decide +kernel

private def box19941_28_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram18_run0 0 0 3 11 (-130234429369521) true).map Grid.toRows)
private def box19941_28_gram18_right : Option (Grid 12) := box19941_28_gram18_rightRows.map Grid.ofRows
private theorem box19941_28_gram18_right_eq : splitChild? row19941Orientation.signs box19941_28_gram18_run0 0 0 3 11 (-130234429369521) true = box19941_28_gram18_right := by decide +kernel

private def box19941_28_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram18_left.bind (run row19941Orientation.signs 9 0x6531803161b093b881b340b1b671b731b031))).map Grid.toRows)
private def box19941_28_gram19_run0 : Option (Grid 12) := box19941_28_gram19_run0Rows.map Grid.ofRows
private theorem box19941_28_gram19_run0_eq : (box19941_28_gram18_left.bind (run row19941Orientation.signs 9 0x6531803161b093b881b340b1b671b731b031)) = box19941_28_gram19_run0 := by decide +kernel

private theorem box19941_28_gram19_run : box19941_28_gram18_left.bind (run row19941Orientation.signs 9 0x6531803161b093b881b340b1b671b731b031) = box19941_28_gram19_run0 :=
  box19941_28_gram19_run0_eq

private def box19941_28_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram19_run0 0 0 4 11 (40051258604355) false).map Grid.toRows)
private def box19941_28_gram19_left : Option (Grid 12) := box19941_28_gram19_leftRows.map Grid.ofRows
private theorem box19941_28_gram19_left_eq : splitChild? row19941Orientation.signs box19941_28_gram19_run0 0 0 4 11 (40051258604355) false = box19941_28_gram19_left := by decide +kernel

private def box19941_28_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram19_run0 0 0 4 11 (40051258604355) true).map Grid.toRows)
private def box19941_28_gram19_right : Option (Grid 12) := box19941_28_gram19_rightRows.map Grid.ofRows
private theorem box19941_28_gram19_right_eq : splitChild? row19941Orientation.signs box19941_28_gram19_run0 0 0 4 11 (40051258604355) true = box19941_28_gram19_right := by decide +kernel

private def box19941_28_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram19_left.bind (run row19941Orientation.signs 32 0x809490626094924390439062605242b160b1b671b251903161b093b861b450b491844253b9439243b671534184b064b054ba93b8a5b484b34253b94354b143b142b140b1))).map Grid.toRows)
private def box19941_28_gram20_run0 : Option (Grid 12) := box19941_28_gram20_run0Rows.map Grid.ofRows
private theorem box19941_28_gram20_run0_eq : (box19941_28_gram19_left.bind (run row19941Orientation.signs 32 0x809490626094924390439062605242b160b1b671b251903161b093b861b450b491844253b9439243b671534184b064b054ba93b8a5b484b34253b94354b143b142b140b1)) = box19941_28_gram20_run0 := by decide +kernel

private def box19941_28_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram20_run0.bind (run row19941Orientation.signs 2 0x80949062))).map Grid.toRows)
private def box19941_28_gram20_run32 : Option (Grid 12) := box19941_28_gram20_run32Rows.map Grid.ofRows
private theorem box19941_28_gram20_run32_eq : (box19941_28_gram20_run0.bind (run row19941Orientation.signs 2 0x80949062)) = box19941_28_gram20_run32 := by decide +kernel

private theorem box19941_28_gram20_run : box19941_28_gram19_left.bind (run row19941Orientation.signs 34 0x809490626094924390439062605242b160b1b671b251903161b093b861b450b491844253b9439243b671534184b064b054ba93b8a5b484b34253b94354b143b142b140b1) = box19941_28_gram20_run32 :=
  run_from_eq row19941Orientation.signs 32 2 0x809490626094924390439062605242b160b1b671b251903161b093b861b450b491844253b9439243b671534184b064b054ba93b8a5b484b34253b94354b143b142b140b1 box19941_28_gram20_run0_eq (box19941_28_gram20_run32_eq)

def box19941_28_gram20 : Tree 12 := .close 34 0x809490626094924390439062605242b160b1b671b251903161b093b861b450b491844253b9439243b671534184b064b054ba93b8a5b484b34253b94354b143b142b140b1
private theorem box19941_28_gram20_checked : box19941_28_gram20.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram19_left = true :=
  Tree.checkToFrom_close_eq box19941_28_gram20_run (by decide +kernel)

private def box19941_28_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram19_right.bind (run row19941Orientation.signs 6 0x42b1b671938484b343b184b0))).map Grid.toRows)
private def box19941_28_gram21_run0 : Option (Grid 12) := box19941_28_gram21_run0Rows.map Grid.ofRows
private theorem box19941_28_gram21_run0_eq : (box19941_28_gram19_right.bind (run row19941Orientation.signs 6 0x42b1b671938484b343b184b0)) = box19941_28_gram21_run0 := by decide +kernel

private theorem box19941_28_gram21_run : box19941_28_gram19_right.bind (run row19941Orientation.signs 6 0x42b1b671938484b343b184b0) = box19941_28_gram21_run0 :=
  box19941_28_gram21_run0_eq

private def box19941_28_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram21_run0 0 0 4 11 (45687706777178) false).map Grid.toRows)
private def box19941_28_gram21_left : Option (Grid 12) := box19941_28_gram21_leftRows.map Grid.ofRows
private theorem box19941_28_gram21_left_eq : splitChild? row19941Orientation.signs box19941_28_gram21_run0 0 0 4 11 (45687706777178) false = box19941_28_gram21_left := by decide +kernel

private def box19941_28_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram21_run0 0 0 4 11 (45687706777178) true).map Grid.toRows)
private def box19941_28_gram21_right : Option (Grid 12) := box19941_28_gram21_rightRows.map Grid.ofRows
private theorem box19941_28_gram21_right_eq : splitChild? row19941Orientation.signs box19941_28_gram21_run0 0 0 4 11 (45687706777178) true = box19941_28_gram21_right := by decide +kernel

private def box19941_28_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram21_left.bind (run row19941Orientation.signs 32 0x813080949062605250b4609492439043906242b160b1b671b251903161b0213054ba93b8a5b461b49184b94392436052b67164b061b0324093b850b484b34253b94354b143b142b140b1))).map Grid.toRows)
private def box19941_28_gram22_run0 : Option (Grid 12) := box19941_28_gram22_run0Rows.map Grid.ofRows
private theorem box19941_28_gram22_run0_eq : (box19941_28_gram21_left.bind (run row19941Orientation.signs 32 0x813080949062605250b4609492439043906242b160b1b671b251903161b0213054ba93b8a5b461b49184b94392436052b67164b061b0324093b850b484b34253b94354b143b142b140b1)) = box19941_28_gram22_run0 := by decide +kernel

private def box19941_28_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram22_run0.bind (run row19941Orientation.signs 5 0x813080949062605250b4))).map Grid.toRows)
private def box19941_28_gram22_run32 : Option (Grid 12) := box19941_28_gram22_run32Rows.map Grid.ofRows
private theorem box19941_28_gram22_run32_eq : (box19941_28_gram22_run0.bind (run row19941Orientation.signs 5 0x813080949062605250b4)) = box19941_28_gram22_run32 := by decide +kernel

private theorem box19941_28_gram22_run : box19941_28_gram21_left.bind (run row19941Orientation.signs 37 0x813080949062605250b4609492439043906242b160b1b671b251903161b0213054ba93b8a5b461b49184b94392436052b67164b061b0324093b850b484b34253b94354b143b142b140b1) = box19941_28_gram22_run32 :=
  run_from_eq row19941Orientation.signs 32 5 0x813080949062605250b4609492439043906242b160b1b671b251903161b0213054ba93b8a5b461b49184b94392436052b67164b061b0324093b850b484b34253b94354b143b142b140b1 box19941_28_gram22_run0_eq (box19941_28_gram22_run32_eq)

def box19941_28_gram22 : Tree 12 := .close 37 0x813080949062605250b4609492439043906242b160b1b671b251903161b0213054ba93b8a5b461b49184b94392436052b67164b061b0324093b850b484b34253b94354b143b142b140b1
private theorem box19941_28_gram22_checked : box19941_28_gram22.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram21_left = true :=
  Tree.checkToFrom_close_eq box19941_28_gram22_run (by decide +kernel)

private def box19941_28_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram21_right.bind (run row19941Orientation.signs 29 0x813080949062609492439043906293b86094b9439243904390626032903164b0324093b8b9439243605250b49384918484b3425354b143b184b0))).map Grid.toRows)
private def box19941_28_gram23_run0 : Option (Grid 12) := box19941_28_gram23_run0Rows.map Grid.ofRows
private theorem box19941_28_gram23_run0_eq : (box19941_28_gram21_right.bind (run row19941Orientation.signs 29 0x813080949062609492439043906293b86094b9439243904390626032903164b0324093b8b9439243605250b49384918484b3425354b143b184b0)) = box19941_28_gram23_run0 := by decide +kernel

private theorem box19941_28_gram23_run : box19941_28_gram21_right.bind (run row19941Orientation.signs 29 0x813080949062609492439043906293b86094b9439243904390626032903164b0324093b8b9439243605250b49384918484b3425354b143b184b0) = box19941_28_gram23_run0 :=
  box19941_28_gram23_run0_eq

def box19941_28_gram23 : Tree 12 := .close 29 0x813080949062609492439043906293b86094b9439243904390626032903164b0324093b8b9439243605250b49384918484b3425354b143b184b0
private theorem box19941_28_gram23_checked : box19941_28_gram23.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram21_right = true :=
  Tree.checkToFrom_close_eq box19941_28_gram23_run (by decide +kernel)

def box19941_28_gram21 : Tree 12 := .split 6 0x42b1b671938484b343b184b0 4 11 (45687706777178) box19941_28_gram22 box19941_28_gram23
private theorem box19941_28_gram21_checked : box19941_28_gram21.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram19_right = true :=
  Tree.checkToFrom_split_eq box19941_28_gram21_run box19941_28_gram21_left_eq box19941_28_gram21_right_eq box19941_28_gram22_checked box19941_28_gram23_checked

def box19941_28_gram19 : Tree 12 := .split 9 0x6531803161b093b881b340b1b671b731b031 4 11 (40051258604355) box19941_28_gram20 box19941_28_gram21
private theorem box19941_28_gram19_checked : box19941_28_gram19.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram18_left = true :=
  Tree.checkToFrom_split_eq box19941_28_gram19_run box19941_28_gram19_left_eq box19941_28_gram19_right_eq box19941_28_gram20_checked box19941_28_gram21_checked

private def box19941_28_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram18_right.bind (run row19941Orientation.signs 7 0x657161b0b67161b0b67181b3b031))).map Grid.toRows)
private def box19941_28_gram24_run0 : Option (Grid 12) := box19941_28_gram24_run0Rows.map Grid.ofRows
private theorem box19941_28_gram24_run0_eq : (box19941_28_gram18_right.bind (run row19941Orientation.signs 7 0x657161b0b67161b0b67181b3b031)) = box19941_28_gram24_run0 := by decide +kernel

private theorem box19941_28_gram24_run : box19941_28_gram18_right.bind (run row19941Orientation.signs 7 0x657161b0b67161b0b67181b3b031) = box19941_28_gram24_run0 :=
  box19941_28_gram24_run0_eq

private def box19941_28_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram24_run0 0 0 4 11 (40051258604355) false).map Grid.toRows)
private def box19941_28_gram24_left : Option (Grid 12) := box19941_28_gram24_leftRows.map Grid.ofRows
private theorem box19941_28_gram24_left_eq : splitChild? row19941Orientation.signs box19941_28_gram24_run0 0 0 4 11 (40051258604355) false = box19941_28_gram24_left := by decide +kernel

private def box19941_28_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram24_run0 0 0 4 11 (40051258604355) true).map Grid.toRows)
private def box19941_28_gram24_right : Option (Grid 12) := box19941_28_gram24_rightRows.map Grid.ofRows
private theorem box19941_28_gram24_right_eq : splitChild? row19941Orientation.signs box19941_28_gram24_run0 0 0 4 11 (40051258604355) true = box19941_28_gram24_right := by decide +kernel

private def box19941_28_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram24_left.bind (run row19941Orientation.signs 29 0x9043906293b86094b943924390439062605265326351903164b061b093b850b44253b9439243605254ba50b49384918484b3425354b143b140b1))).map Grid.toRows)
private def box19941_28_gram25_run0 : Option (Grid 12) := box19941_28_gram25_run0Rows.map Grid.ofRows
private theorem box19941_28_gram25_run0_eq : (box19941_28_gram24_left.bind (run row19941Orientation.signs 29 0x9043906293b86094b943924390439062605265326351903164b061b093b850b44253b9439243605254ba50b49384918484b3425354b143b140b1)) = box19941_28_gram25_run0 := by decide +kernel

private theorem box19941_28_gram25_run : box19941_28_gram24_left.bind (run row19941Orientation.signs 29 0x9043906293b86094b943924390439062605265326351903164b061b093b850b44253b9439243605254ba50b49384918484b3425354b143b140b1) = box19941_28_gram25_run0 :=
  box19941_28_gram25_run0_eq

def box19941_28_gram25 : Tree 12 := .close 29 0x9043906293b86094b943924390439062605265326351903164b061b093b850b44253b9439243605254ba50b49384918484b3425354b143b140b1
private theorem box19941_28_gram25_checked : box19941_28_gram25.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram24_left = true :=
  Tree.checkToFrom_close_eq box19941_28_gram25_run (by decide +kernel)

private def box19941_28_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram24_right.bind (run row19941Orientation.signs 32 0x90626052504165315431403161b0439093b86094b9439043906293b86094b9439243904390626032903164b0324093b84253b943924342b1b67161b0b24032402130321093b842532153b943605242b1534150b49384918484b354b143b1))).map Grid.toRows)
private def box19941_28_gram26_run0 : Option (Grid 12) := box19941_28_gram26_run0Rows.map Grid.ofRows
private theorem box19941_28_gram26_run0_eq : (box19941_28_gram24_right.bind (run row19941Orientation.signs 32 0x90626052504165315431403161b0439093b86094b9439043906293b86094b9439243904390626032903164b0324093b84253b943924342b1b67161b0b24032402130321093b842532153b943605242b1534150b49384918484b354b143b1)) = box19941_28_gram26_run0 := by decide +kernel

private def box19941_28_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram26_run0.bind (run row19941Orientation.signs 15 0x90626052504165315431403161b0439093b86094b9439043906293b86094))).map Grid.toRows)
private def box19941_28_gram26_run32 : Option (Grid 12) := box19941_28_gram26_run32Rows.map Grid.ofRows
private theorem box19941_28_gram26_run32_eq : (box19941_28_gram26_run0.bind (run row19941Orientation.signs 15 0x90626052504165315431403161b0439093b86094b9439043906293b86094)) = box19941_28_gram26_run32 := by decide +kernel

private theorem box19941_28_gram26_run : box19941_28_gram24_right.bind (run row19941Orientation.signs 47 0x90626052504165315431403161b0439093b86094b9439043906293b86094b9439243904390626032903164b0324093b84253b943924342b1b67161b0b24032402130321093b842532153b943605242b1534150b49384918484b354b143b1) = box19941_28_gram26_run32 :=
  run_from_eq row19941Orientation.signs 32 15 0x90626052504165315431403161b0439093b86094b9439043906293b86094b9439243904390626032903164b0324093b84253b943924342b1b67161b0b24032402130321093b842532153b943605242b1534150b49384918484b354b143b1 box19941_28_gram26_run0_eq (box19941_28_gram26_run32_eq)

def box19941_28_gram26 : Tree 12 := .close 47 0x90626052504165315431403161b0439093b86094b9439043906293b86094b9439243904390626032903164b0324093b84253b943924342b1b67161b0b24032402130321093b842532153b943605242b1534150b49384918484b354b143b1
private theorem box19941_28_gram26_checked : box19941_28_gram26.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram24_right = true :=
  Tree.checkToFrom_close_eq box19941_28_gram26_run (by decide +kernel)

def box19941_28_gram24 : Tree 12 := .split 7 0x657161b0b67161b0b67181b3b031 4 11 (40051258604355) box19941_28_gram25 box19941_28_gram26
private theorem box19941_28_gram24_checked : box19941_28_gram24.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram18_right = true :=
  Tree.checkToFrom_split_eq box19941_28_gram24_run box19941_28_gram24_left_eq box19941_28_gram24_right_eq box19941_28_gram25_checked box19941_28_gram26_checked

def box19941_28_gram18 : Tree 12 := .split 8 0x81b0431042b5b65254b140b1b731b031 3 11 (-130234429369521) box19941_28_gram19 box19941_28_gram24
private theorem box19941_28_gram18_checked : box19941_28_gram18.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram17_left = true :=
  Tree.checkToFrom_split_eq box19941_28_gram18_run box19941_28_gram18_left_eq box19941_28_gram18_right_eq box19941_28_gram19_checked box19941_28_gram24_checked

private def box19941_28_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram17_right.bind (run row19941Orientation.signs 3 0x54b1b051b731))).map Grid.toRows)
private def box19941_28_gram27_run0 : Option (Grid 12) := box19941_28_gram27_run0Rows.map Grid.ofRows
private theorem box19941_28_gram27_run0_eq : (box19941_28_gram17_right.bind (run row19941Orientation.signs 3 0x54b1b051b731)) = box19941_28_gram27_run0 := by decide +kernel

private theorem box19941_28_gram27_run : box19941_28_gram17_right.bind (run row19941Orientation.signs 3 0x54b1b051b731) = box19941_28_gram27_run0 :=
  box19941_28_gram27_run0_eq

private def box19941_28_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram27_run0 0 0 3 11 (-130234429369521) false).map Grid.toRows)
private def box19941_28_gram27_left : Option (Grid 12) := box19941_28_gram27_leftRows.map Grid.ofRows
private theorem box19941_28_gram27_left_eq : splitChild? row19941Orientation.signs box19941_28_gram27_run0 0 0 3 11 (-130234429369521) false = box19941_28_gram27_left := by decide +kernel

private def box19941_28_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram27_run0 0 0 3 11 (-130234429369521) true).map Grid.toRows)
private def box19941_28_gram27_right : Option (Grid 12) := box19941_28_gram27_rightRows.map Grid.ofRows
private theorem box19941_28_gram27_right_eq : splitChild? row19941Orientation.signs box19941_28_gram27_run0 0 0 3 11 (-130234429369521) true = box19941_28_gram27_right := by decide +kernel

private def box19941_28_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram27_left.bind (run row19941Orientation.signs 17 0xb6525341605243b1b671657181b0431050b440b1b0317183b073708187b381b3b731))).map Grid.toRows)
private def box19941_28_gram28_run0 : Option (Grid 12) := box19941_28_gram28_run0Rows.map Grid.ofRows
private theorem box19941_28_gram28_run0_eq : (box19941_28_gram27_left.bind (run row19941Orientation.signs 17 0xb6525341605243b1b671657181b0431050b440b1b0317183b073708187b381b3b731)) = box19941_28_gram28_run0 := by decide +kernel

private theorem box19941_28_gram28_run : box19941_28_gram27_left.bind (run row19941Orientation.signs 17 0xb6525341605243b1b671657181b0431050b440b1b0317183b073708187b381b3b731) = box19941_28_gram28_run0 :=
  box19941_28_gram28_run0_eq

private def box19941_28_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram28_run0 0 0 4 11 (40051258604355) false).map Grid.toRows)
private def box19941_28_gram28_left : Option (Grid 12) := box19941_28_gram28_leftRows.map Grid.ofRows
private theorem box19941_28_gram28_left_eq : splitChild? row19941Orientation.signs box19941_28_gram28_run0 0 0 4 11 (40051258604355) false = box19941_28_gram28_left := by decide +kernel

private def box19941_28_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram28_run0 0 0 4 11 (40051258604355) true).map Grid.toRows)
private def box19941_28_gram28_right : Option (Grid 12) := box19941_28_gram28_rightRows.map Grid.ofRows
private theorem box19941_28_gram28_right_eq : splitChild? row19941Orientation.signs box19941_28_gram28_run0 0 0 4 11 (40051258604355) true = box19941_28_gram28_right := by decide +kernel

private def box19941_28_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram28_left.bind (run row19941Orientation.signs 21 0x869464b060526532b671635161b0b6526052653250b1b251534184b0321050b4215354b1b671635161b0))).map Grid.toRows)
private def box19941_28_gram29_run0 : Option (Grid 12) := box19941_28_gram29_run0Rows.map Grid.ofRows
private theorem box19941_28_gram29_run0_eq : (box19941_28_gram28_left.bind (run row19941Orientation.signs 21 0x869464b060526532b671635161b0b6526052653250b1b251534184b0321050b4215354b1b671635161b0)) = box19941_28_gram29_run0 := by decide +kernel

private theorem box19941_28_gram29_run : box19941_28_gram28_left.bind (run row19941Orientation.signs 21 0x869464b060526532b671635161b0b6526052653250b1b251534184b0321050b4215354b1b671635161b0) = box19941_28_gram29_run0 :=
  box19941_28_gram29_run0_eq

private def box19941_28_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram29_run0 0 0 1 11 (45687706777178) false).map Grid.toRows)
private def box19941_28_gram29_left : Option (Grid 12) := box19941_28_gram29_leftRows.map Grid.ofRows
private theorem box19941_28_gram29_left_eq : splitChild? row19941Orientation.signs box19941_28_gram29_run0 0 0 1 11 (45687706777178) false = box19941_28_gram29_left := by decide +kernel

private def box19941_28_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram29_run0 0 0 1 11 (45687706777178) true).map Grid.toRows)
private def box19941_28_gram29_right : Option (Grid 12) := box19941_28_gram29_rightRows.map Grid.ofRows
private theorem box19941_28_gram29_right_eq : splitChild? row19941Orientation.signs box19941_28_gram29_run0 0 0 1 11 (45687706777178) true = box19941_28_gram29_right := by decide +kernel

private def box19941_28_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram29_left.bind (run row19941Orientation.signs 18 0xb63161b0b680b640634060b4869484b3b6526052653243b150b140b16351b251b03161b0))).map Grid.toRows)
private def box19941_28_gram30_run0 : Option (Grid 12) := box19941_28_gram30_run0Rows.map Grid.ofRows
private theorem box19941_28_gram30_run0_eq : (box19941_28_gram29_left.bind (run row19941Orientation.signs 18 0xb63161b0b680b640634060b4869484b3b6526052653243b150b140b16351b251b03161b0)) = box19941_28_gram30_run0 := by decide +kernel

private theorem box19941_28_gram30_run : box19941_28_gram29_left.bind (run row19941Orientation.signs 18 0xb63161b0b680b640634060b4869484b3b6526052653243b150b140b16351b251b03161b0) = box19941_28_gram30_run0 :=
  box19941_28_gram30_run0_eq

def box19941_28_gram30 : Tree 12 := .close 18 0xb63161b0b680b640634060b4869484b3b6526052653243b150b140b16351b251b03161b0
private theorem box19941_28_gram30_checked : box19941_28_gram30.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram29_left = true :=
  Tree.checkToFrom_close_eq box19941_28_gram30_run (by decide +kernel)

private def box19941_28_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram29_right.bind (run row19941Orientation.signs 32 0xb860b6408640849660b48694b05450626052653264b160b1b6516351803184b061b0b680321061b4869484b381b32153b6526052653254b143b150b140b1b6716351b251b731b03164b061b0b6802130))).map Grid.toRows)
private def box19941_28_gram31_run0 : Option (Grid 12) := box19941_28_gram31_run0Rows.map Grid.ofRows
private theorem box19941_28_gram31_run0_eq : (box19941_28_gram29_right.bind (run row19941Orientation.signs 32 0xb860b6408640849660b48694b05450626052653264b160b1b6516351803184b061b0b680321061b4869484b381b32153b6526052653254b143b150b140b1b6716351b251b731b03164b061b0b6802130)) = box19941_28_gram31_run0 := by decide +kernel

private def box19941_28_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram31_run0.bind (run row19941Orientation.signs 8 0xb860b6408640849660b48694b0545062))).map Grid.toRows)
private def box19941_28_gram31_run32 : Option (Grid 12) := box19941_28_gram31_run32Rows.map Grid.ofRows
private theorem box19941_28_gram31_run32_eq : (box19941_28_gram31_run0.bind (run row19941Orientation.signs 8 0xb860b6408640849660b48694b0545062)) = box19941_28_gram31_run32 := by decide +kernel

private theorem box19941_28_gram31_run : box19941_28_gram29_right.bind (run row19941Orientation.signs 40 0xb860b6408640849660b48694b05450626052653264b160b1b6516351803184b061b0b680321061b4869484b381b32153b6526052653254b143b150b140b1b6716351b251b731b03164b061b0b6802130) = box19941_28_gram31_run32 :=
  run_from_eq row19941Orientation.signs 32 8 0xb860b6408640849660b48694b05450626052653264b160b1b6516351803184b061b0b680321061b4869484b381b32153b6526052653254b143b150b140b1b6716351b251b731b03164b061b0b6802130 box19941_28_gram31_run0_eq (box19941_28_gram31_run32_eq)

def box19941_28_gram31 : Tree 12 := .close 40 0xb860b6408640849660b48694b05450626052653264b160b1b6516351803184b061b0b680321061b4869484b381b32153b6526052653254b143b150b140b1b6716351b251b731b03164b061b0b6802130
private theorem box19941_28_gram31_checked : box19941_28_gram31.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram29_right = true :=
  Tree.checkToFrom_close_eq box19941_28_gram31_run (by decide +kernel)

def box19941_28_gram29 : Tree 12 := .split 21 0x869464b060526532b671635161b0b6526052653250b1b251534184b0321050b4215354b1b671635161b0 1 11 (45687706777178) box19941_28_gram30 box19941_28_gram31
private theorem box19941_28_gram29_checked : box19941_28_gram29.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram28_left = true :=
  Tree.checkToFrom_split_eq box19941_28_gram29_run box19941_28_gram29_left_eq box19941_28_gram29_right_eq box19941_28_gram30_checked box19941_28_gram31_checked

private def box19941_28_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram28_right.bind (run row19941Orientation.signs 23 0x635164b061b0215360526532b671635161b0b67161b06052653250b15341321050b4215343b1b671635184b061b0))).map Grid.toRows)
private def box19941_28_gram32_run0 : Option (Grid 12) := box19941_28_gram32_run0Rows.map Grid.ofRows
private theorem box19941_28_gram32_run0_eq : (box19941_28_gram28_right.bind (run row19941Orientation.signs 23 0x635164b061b0215360526532b671635161b0b67161b06052653250b15341321050b4215343b1b671635184b061b0)) = box19941_28_gram32_run0 := by decide +kernel

private theorem box19941_28_gram32_run : box19941_28_gram28_right.bind (run row19941Orientation.signs 23 0x635164b061b0215360526532b671635161b0b67161b06052653250b15341321050b4215343b1b671635184b061b0) = box19941_28_gram32_run0 :=
  box19941_28_gram32_run0_eq

private def box19941_28_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram32_run0 0 0 1 11 (45687706777178) false).map Grid.toRows)
private def box19941_28_gram32_left : Option (Grid 12) := box19941_28_gram32_leftRows.map Grid.ofRows
private theorem box19941_28_gram32_left_eq : splitChild? row19941Orientation.signs box19941_28_gram32_run0 0 0 1 11 (45687706777178) false = box19941_28_gram32_left := by decide +kernel

private def box19941_28_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram32_run0 0 0 1 11 (45687706777178) true).map Grid.toRows)
private def box19941_28_gram32_right : Option (Grid 12) := box19941_28_gram32_rightRows.map Grid.ofRows
private theorem box19941_28_gram32_right_eq : splitChild? row19941Orientation.signs box19941_28_gram32_run0 0 0 1 11 (45687706777178) true = box19941_28_gram32_right := by decide +kernel

private def box19941_28_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram32_left.bind (run row19941Orientation.signs 20 0xb064b6836052653263b161b0b680b640869484b3b6526052653243b150b140b16351b251b03161b0))).map Grid.toRows)
private def box19941_28_gram33_run0 : Option (Grid 12) := box19941_28_gram33_run0Rows.map Grid.ofRows
private theorem box19941_28_gram33_run0_eq : (box19941_28_gram32_left.bind (run row19941Orientation.signs 20 0xb064b6836052653263b161b0b680b640869484b3b6526052653243b150b140b16351b251b03161b0)) = box19941_28_gram33_run0 := by decide +kernel

private theorem box19941_28_gram33_run : box19941_28_gram32_left.bind (run row19941Orientation.signs 20 0xb064b6836052653263b161b0b680b640869484b3b6526052653243b150b140b16351b251b03161b0) = box19941_28_gram33_run0 :=
  box19941_28_gram33_run0_eq

def box19941_28_gram33 : Tree 12 := .close 20 0xb064b6836052653263b161b0b680b640869484b3b6526052653243b150b140b16351b251b03161b0
private theorem box19941_28_gram33_checked : box19941_28_gram33.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram32_left = true :=
  Tree.checkToFrom_close_eq box19941_28_gram33_run (by decide +kernel)

private def box19941_28_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram32_right.bind (run row19941Orientation.signs 30 0xb064b654b0636052653263b160b1b63164b061b0b680b640321061b4869484b32153b6526052653254b143b150b140b1b671b251b731b03121303210))).map Grid.toRows)
private def box19941_28_gram34_run0 : Option (Grid 12) := box19941_28_gram34_run0Rows.map Grid.ofRows
private theorem box19941_28_gram34_run0_eq : (box19941_28_gram32_right.bind (run row19941Orientation.signs 30 0xb064b654b0636052653263b160b1b63164b061b0b680b640321061b4869484b32153b6526052653254b143b150b140b1b671b251b731b03121303210)) = box19941_28_gram34_run0 := by decide +kernel

private theorem box19941_28_gram34_run : box19941_28_gram32_right.bind (run row19941Orientation.signs 30 0xb064b654b0636052653263b160b1b63164b061b0b680b640321061b4869484b32153b6526052653254b143b150b140b1b671b251b731b03121303210) = box19941_28_gram34_run0 :=
  box19941_28_gram34_run0_eq

def box19941_28_gram34 : Tree 12 := .close 30 0xb064b654b0636052653263b160b1b63164b061b0b680b640321061b4869484b32153b6526052653254b143b150b140b1b671b251b731b03121303210
private theorem box19941_28_gram34_checked : box19941_28_gram34.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram32_right = true :=
  Tree.checkToFrom_close_eq box19941_28_gram34_run (by decide +kernel)

def box19941_28_gram32 : Tree 12 := .split 23 0x635164b061b0215360526532b671635161b0b67161b06052653250b15341321050b4215343b1b671635184b061b0 1 11 (45687706777178) box19941_28_gram33 box19941_28_gram34
private theorem box19941_28_gram32_checked : box19941_28_gram32.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram28_right = true :=
  Tree.checkToFrom_split_eq box19941_28_gram32_run box19941_28_gram32_left_eq box19941_28_gram32_right_eq box19941_28_gram33_checked box19941_28_gram34_checked

def box19941_28_gram28 : Tree 12 := .split 17 0xb6525341605243b1b671657181b0431050b440b1b0317183b073708187b381b3b731 4 11 (40051258604355) box19941_28_gram29 box19941_28_gram32
private theorem box19941_28_gram28_checked : box19941_28_gram28.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram27_left = true :=
  Tree.checkToFrom_split_eq box19941_28_gram28_run box19941_28_gram28_left_eq box19941_28_gram28_right_eq box19941_28_gram29_checked box19941_28_gram32_checked

private def box19941_28_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram27_right.bind (run row19941Orientation.signs 32 0xb08660b48694b0646052653263b186b064b061b0b680b6408694b652605265326351b63164b061b0b210215360526532b671635184b061b03210215360526532b67163515341803161b081b3b652605243b150b1b67181b06520431050b440b1b031))).map Grid.toRows)
private def box19941_28_gram35_run0 : Option (Grid 12) := box19941_28_gram35_run0Rows.map Grid.ofRows
private theorem box19941_28_gram35_run0_eq : (box19941_28_gram27_right.bind (run row19941Orientation.signs 32 0xb08660b48694b0646052653263b186b064b061b0b680b6408694b652605265326351b63164b061b0b210215360526532b671635184b061b03210215360526532b67163515341803161b081b3b652605243b150b1b67181b06520431050b440b1b031)) = box19941_28_gram35_run0 := by decide +kernel

private def box19941_28_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram35_run0.bind (run row19941Orientation.signs 17 0xb08660b48694b0646052653263b186b064b061b0b680b6408694b652605265326351))).map Grid.toRows)
private def box19941_28_gram35_run32 : Option (Grid 12) := box19941_28_gram35_run32Rows.map Grid.ofRows
private theorem box19941_28_gram35_run32_eq : (box19941_28_gram35_run0.bind (run row19941Orientation.signs 17 0xb08660b48694b0646052653263b186b064b061b0b680b6408694b652605265326351)) = box19941_28_gram35_run32 := by decide +kernel

private theorem box19941_28_gram35_run : box19941_28_gram27_right.bind (run row19941Orientation.signs 49 0xb08660b48694b0646052653263b186b064b061b0b680b6408694b652605265326351b63164b061b0b210215360526532b671635184b061b03210215360526532b67163515341803161b081b3b652605243b150b1b67181b06520431050b440b1b031) = box19941_28_gram35_run32 :=
  run_from_eq row19941Orientation.signs 32 17 0xb08660b48694b0646052653263b186b064b061b0b680b6408694b652605265326351b63164b061b0b210215360526532b671635184b061b03210215360526532b67163515341803161b081b3b652605243b150b1b67181b06520431050b440b1b031 box19941_28_gram35_run0_eq (box19941_28_gram35_run32_eq)

def box19941_28_gram35 : Tree 12 := .close 49 0xb08660b48694b0646052653263b186b064b061b0b680b6408694b652605265326351b63164b061b0b210215360526532b671635184b061b03210215360526532b67163515341803161b081b3b652605243b150b1b67181b06520431050b440b1b031
private theorem box19941_28_gram35_checked : box19941_28_gram35.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram27_right = true :=
  Tree.checkToFrom_close_eq box19941_28_gram35_run (by decide +kernel)

def box19941_28_gram27 : Tree 12 := .split 3 0x54b1b051b731 3 11 (-130234429369521) box19941_28_gram28 box19941_28_gram35
private theorem box19941_28_gram27_checked : box19941_28_gram27.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram17_right = true :=
  Tree.checkToFrom_split_eq box19941_28_gram27_run box19941_28_gram27_left_eq box19941_28_gram27_right_eq box19941_28_gram28_checked box19941_28_gram35_checked

def box19941_28_gram17 : Tree 12 := .split 0 0x0 1 11 (40051258604355) box19941_28_gram18 box19941_28_gram27
theorem box19941_28_gram17_checked : box19941_28_gram17.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram16_left = true :=
  Tree.checkToFrom_split_eq box19941_28_gram17_run box19941_28_gram17_left_eq box19941_28_gram17_right_eq box19941_28_gram18_checked box19941_28_gram27_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
