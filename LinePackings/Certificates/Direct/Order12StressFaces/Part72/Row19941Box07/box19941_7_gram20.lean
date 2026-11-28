module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box07.Bounds

/-! # Gram checks for row 19941 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box19941_7_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_7_gram19_left.bind (run row19941Orientation.signs 6 0x4371b65274b1b251b051b731))).map Grid.toRows)
private def box19941_7_gram20_run0 : Option (Grid 12) := box19941_7_gram20_run0Rows.map Grid.ofRows
private theorem box19941_7_gram20_run0_eq : (box19941_7_gram19_left.bind (run row19941Orientation.signs 6 0x4371b65274b1b251b051b731)) = box19941_7_gram20_run0 := by decide +kernel

private theorem box19941_7_gram20_run : box19941_7_gram19_left.bind (run row19941Orientation.signs 6 0x4371b65274b1b251b051b731) = box19941_7_gram20_run0 :=
  box19941_7_gram20_run0_eq

private def box19941_7_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_7_gram20_run0 0 0 3 11 (-134803401766389) false).map Grid.toRows)
private def box19941_7_gram20_left : Option (Grid 12) := box19941_7_gram20_leftRows.map Grid.ofRows
private theorem box19941_7_gram20_left_eq : splitChild? row19941Orientation.signs box19941_7_gram20_run0 0 0 3 11 (-134803401766389) false = box19941_7_gram20_left := by decide +kernel

private def box19941_7_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_7_gram20_run0 0 0 3 11 (-134803401766389) true).map Grid.toRows)
private def box19941_7_gram20_right : Option (Grid 12) := box19941_7_gram20_rightRows.map Grid.ofRows
private theorem box19941_7_gram20_right_eq : splitChild? row19941Orientation.signs box19941_7_gram20_run0 0 0 3 11 (-134803401766389) true = box19941_7_gram20_right := by decide +kernel

private def box19941_7_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_7_gram20_left.bind (run row19941Orientation.signs 7 0xb073708393b887b3b671b731b031))).map Grid.toRows)
private def box19941_7_gram21_run0 : Option (Grid 12) := box19941_7_gram21_run0Rows.map Grid.ofRows
private theorem box19941_7_gram21_run0_eq : (box19941_7_gram20_left.bind (run row19941Orientation.signs 7 0xb073708393b887b3b671b731b031)) = box19941_7_gram21_run0 := by decide +kernel

private theorem box19941_7_gram21_run : box19941_7_gram20_left.bind (run row19941Orientation.signs 7 0xb073708393b887b3b671b731b031) = box19941_7_gram21_run0 :=
  box19941_7_gram21_run0_eq

private def box19941_7_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_7_gram21_run0 0 0 4 11 (40853768433245) false).map Grid.toRows)
private def box19941_7_gram21_left : Option (Grid 12) := box19941_7_gram21_leftRows.map Grid.ofRows
private theorem box19941_7_gram21_left_eq : splitChild? row19941Orientation.signs box19941_7_gram21_run0 0 0 4 11 (40853768433245) false = box19941_7_gram21_left := by decide +kernel

private def box19941_7_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_7_gram21_run0 0 0 4 11 (40853768433245) true).map Grid.toRows)
private def box19941_7_gram21_right : Option (Grid 12) := box19941_7_gram21_rightRows.map Grid.ofRows
private theorem box19941_7_gram21_right_eq : splitChild? row19941Orientation.signs box19941_7_gram21_run0 0 0 4 11 (40853768433245) true = box19941_7_gram21_right := by decide +kernel

private theorem box19941_7_gram22_run : box19941_7_gram21_left.bind (run row19941Orientation.signs 0 0x0) = box19941_7_gram21_left :=
  run_from_zero row19941Orientation.signs 0 box19941_7_gram21_left

private def box19941_7_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_7_gram21_left 0 0 1 11 (29110064266602) false).map Grid.toRows)
private def box19941_7_gram22_left : Option (Grid 12) := box19941_7_gram22_leftRows.map Grid.ofRows
private theorem box19941_7_gram22_left_eq : splitChild? row19941Orientation.signs box19941_7_gram21_left 0 0 1 11 (29110064266602) false = box19941_7_gram22_left := by decide +kernel

private def box19941_7_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_7_gram21_left 0 0 1 11 (29110064266602) true).map Grid.toRows)
private def box19941_7_gram22_right : Option (Grid 12) := box19941_7_gram22_rightRows.map Grid.ofRows
private theorem box19941_7_gram22_right_eq : splitChild? row19941Orientation.signs box19941_7_gram21_left 0 0 1 11 (29110064266602) true = box19941_7_gram22_right := by decide +kernel

private def box19941_7_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_7_gram22_left.bind (run row19941Orientation.signs 9 0x64b0425343b181b0431054b142b140b1b031))).map Grid.toRows)
private def box19941_7_gram23_run0 : Option (Grid 12) := box19941_7_gram23_run0Rows.map Grid.ofRows
private theorem box19941_7_gram23_run0_eq : (box19941_7_gram22_left.bind (run row19941Orientation.signs 9 0x64b0425343b181b0431054b142b140b1b031)) = box19941_7_gram23_run0 := by decide +kernel

private theorem box19941_7_gram23_run : box19941_7_gram22_left.bind (run row19941Orientation.signs 9 0x64b0425343b181b0431054b142b140b1b031) = box19941_7_gram23_run0 :=
  box19941_7_gram23_run0_eq

private def box19941_7_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_7_gram23_run0 0 0 3 11 (-146547105933032) false).map Grid.toRows)
private def box19941_7_gram23_left : Option (Grid 12) := box19941_7_gram23_leftRows.map Grid.ofRows
private theorem box19941_7_gram23_left_eq : splitChild? row19941Orientation.signs box19941_7_gram23_run0 0 0 3 11 (-146547105933032) false = box19941_7_gram23_left := by decide +kernel

private def box19941_7_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_7_gram23_run0 0 0 3 11 (-146547105933032) true).map Grid.toRows)
private def box19941_7_gram23_right : Option (Grid 12) := box19941_7_gram23_rightRows.map Grid.ofRows
private theorem box19941_7_gram23_right_eq : splitChild? row19941Orientation.signs box19941_7_gram23_run0 0 0 3 11 (-146547105933032) true = box19941_7_gram23_right := by decide +kernel

private def box19941_7_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_7_gram23_left.bind (run row19941Orientation.signs 17 0x409880949083906260b1803184b093b861b481b3b943924343b140b1b671b731b031))).map Grid.toRows)
private def box19941_7_gram24_run0 : Option (Grid 12) := box19941_7_gram24_run0Rows.map Grid.ofRows
private theorem box19941_7_gram24_run0_eq : (box19941_7_gram23_left.bind (run row19941Orientation.signs 17 0x409880949083906260b1803184b093b861b481b3b943924343b140b1b671b731b031)) = box19941_7_gram24_run0 := by decide +kernel

private theorem box19941_7_gram24_run : box19941_7_gram23_left.bind (run row19941Orientation.signs 17 0x409880949083906260b1803184b093b861b481b3b943924343b140b1b671b731b031) = box19941_7_gram24_run0 :=
  box19941_7_gram24_run0_eq

def box19941_7_gram24 : Tree 12 := .close 17 0x409880949083906260b1803184b093b861b481b3b943924343b140b1b671b731b031
private theorem box19941_7_gram24_checked : box19941_7_gram24.checkToFrom row19941Orientation.signs (fun _ => false) box19941_7_gram23_left = true :=
  Tree.checkToFrom_close_eq box19941_7_gram24_run (by decide +kernel)

private def box19941_7_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_7_gram23_right.bind (run row19941Orientation.signs 18 0x90439062439093b890b860949083b94392439062803164b093b881b3b943924343b1b031))).map Grid.toRows)
private def box19941_7_gram25_run0 : Option (Grid 12) := box19941_7_gram25_run0Rows.map Grid.ofRows
private theorem box19941_7_gram25_run0_eq : (box19941_7_gram23_right.bind (run row19941Orientation.signs 18 0x90439062439093b890b860949083b94392439062803164b093b881b3b943924343b1b031)) = box19941_7_gram25_run0 := by decide +kernel

private theorem box19941_7_gram25_run : box19941_7_gram23_right.bind (run row19941Orientation.signs 18 0x90439062439093b890b860949083b94392439062803164b093b881b3b943924343b1b031) = box19941_7_gram25_run0 :=
  box19941_7_gram25_run0_eq

def box19941_7_gram25 : Tree 12 := .close 18 0x90439062439093b890b860949083b94392439062803164b093b881b3b943924343b1b031
private theorem box19941_7_gram25_checked : box19941_7_gram25.checkToFrom row19941Orientation.signs (fun _ => false) box19941_7_gram23_right = true :=
  Tree.checkToFrom_close_eq box19941_7_gram25_run (by decide +kernel)

def box19941_7_gram23 : Tree 12 := .split 9 0x64b0425343b181b0431054b142b140b1b031 3 11 (-146547105933032) box19941_7_gram24 box19941_7_gram25
private theorem box19941_7_gram23_checked : box19941_7_gram23.checkToFrom row19941Orientation.signs (fun _ => false) box19941_7_gram22_left = true :=
  Tree.checkToFrom_split_eq box19941_7_gram23_run box19941_7_gram23_left_eq box19941_7_gram23_right_eq box19941_7_gram24_checked box19941_7_gram25_checked

private def box19941_7_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_7_gram22_right.bind (run row19941Orientation.signs 19 0x61b460b46052b67184b064b06120431060b450b440b14351b031b07354b170b1b671b051b731))).map Grid.toRows)
private def box19941_7_gram26_run0 : Option (Grid 12) := box19941_7_gram26_run0Rows.map Grid.ofRows
private theorem box19941_7_gram26_run0_eq : (box19941_7_gram22_right.bind (run row19941Orientation.signs 19 0x61b460b46052b67184b064b06120431060b450b440b14351b031b07354b170b1b671b051b731)) = box19941_7_gram26_run0 := by decide +kernel

private theorem box19941_7_gram26_run : box19941_7_gram22_right.bind (run row19941Orientation.signs 19 0x61b460b46052b67184b064b06120431060b450b440b14351b031b07354b170b1b671b051b731) = box19941_7_gram26_run0 :=
  box19941_7_gram26_run0_eq

private def box19941_7_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_7_gram26_run0 0 0 3 11 (-146547105933032) false).map Grid.toRows)
private def box19941_7_gram26_left : Option (Grid 12) := box19941_7_gram26_leftRows.map Grid.ofRows
private theorem box19941_7_gram26_left_eq : splitChild? row19941Orientation.signs box19941_7_gram26_run0 0 0 3 11 (-146547105933032) false = box19941_7_gram26_left := by decide +kernel

private def box19941_7_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_7_gram26_run0 0 0 3 11 (-146547105933032) true).map Grid.toRows)
private def box19941_7_gram26_right : Option (Grid 12) := box19941_7_gram26_rightRows.map Grid.ofRows
private theorem box19941_7_gram26_right_eq : splitChild? row19941Orientation.signs box19941_7_gram26_run0 0 0 3 11 (-146547105933032) true = box19941_7_gram26_right := by decide +kernel

private def box19941_7_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_7_gram26_left.bind (run row19941Orientation.signs 19 0x409390439062923193b890b8b94090629041923160b49184b67184b081b093b881b3b731b031))).map Grid.toRows)
private def box19941_7_gram27_run0 : Option (Grid 12) := box19941_7_gram27_run0Rows.map Grid.ofRows
private theorem box19941_7_gram27_run0_eq : (box19941_7_gram26_left.bind (run row19941Orientation.signs 19 0x409390439062923193b890b8b94090629041923160b49184b67184b081b093b881b3b731b031)) = box19941_7_gram27_run0 := by decide +kernel

private theorem box19941_7_gram27_run : box19941_7_gram26_left.bind (run row19941Orientation.signs 19 0x409390439062923193b890b8b94090629041923160b49184b67184b081b093b881b3b731b031) = box19941_7_gram27_run0 :=
  box19941_7_gram27_run0_eq

def box19941_7_gram27 : Tree 12 := .close 19 0x409390439062923193b890b8b94090629041923160b49184b67184b081b093b881b3b731b031
private theorem box19941_7_gram27_checked : box19941_7_gram27.checkToFrom row19941Orientation.signs (fun _ => false) box19941_7_gram26_left = true :=
  Tree.checkToFrom_close_eq box19941_7_gram27_run (by decide +kernel)

private def box19941_7_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_7_gram26_right.bind (run row19941Orientation.signs 28 0xb680b64086946094904390626052653250b1b67163519031803184b064b061b093b850b4918481b3b943814343b160b140b1b671b0316120))).map Grid.toRows)
private def box19941_7_gram28_run0 : Option (Grid 12) := box19941_7_gram28_run0Rows.map Grid.ofRows
private theorem box19941_7_gram28_run0_eq : (box19941_7_gram26_right.bind (run row19941Orientation.signs 28 0xb680b64086946094904390626052653250b1b67163519031803184b064b061b093b850b4918481b3b943814343b160b140b1b671b0316120)) = box19941_7_gram28_run0 := by decide +kernel

private theorem box19941_7_gram28_run : box19941_7_gram26_right.bind (run row19941Orientation.signs 28 0xb680b64086946094904390626052653250b1b67163519031803184b064b061b093b850b4918481b3b943814343b160b140b1b671b0316120) = box19941_7_gram28_run0 :=
  box19941_7_gram28_run0_eq

def box19941_7_gram28 : Tree 12 := .close 28 0xb680b64086946094904390626052653250b1b67163519031803184b064b061b093b850b4918481b3b943814343b160b140b1b671b0316120
private theorem box19941_7_gram28_checked : box19941_7_gram28.checkToFrom row19941Orientation.signs (fun _ => false) box19941_7_gram26_right = true :=
  Tree.checkToFrom_close_eq box19941_7_gram28_run (by decide +kernel)

def box19941_7_gram26 : Tree 12 := .split 19 0x61b460b46052b67184b064b06120431060b450b440b14351b031b07354b170b1b671b051b731 3 11 (-146547105933032) box19941_7_gram27 box19941_7_gram28
private theorem box19941_7_gram26_checked : box19941_7_gram26.checkToFrom row19941Orientation.signs (fun _ => false) box19941_7_gram22_right = true :=
  Tree.checkToFrom_split_eq box19941_7_gram26_run box19941_7_gram26_left_eq box19941_7_gram26_right_eq box19941_7_gram27_checked box19941_7_gram28_checked

def box19941_7_gram22 : Tree 12 := .split 0 0x0 1 11 (29110064266602) box19941_7_gram23 box19941_7_gram26
private theorem box19941_7_gram22_checked : box19941_7_gram22.checkToFrom row19941Orientation.signs (fun _ => false) box19941_7_gram21_left = true :=
  Tree.checkToFrom_split_eq box19941_7_gram22_run box19941_7_gram22_left_eq box19941_7_gram22_right_eq box19941_7_gram23_checked box19941_7_gram26_checked

private def box19941_7_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_7_gram21_right.bind (run row19941Orientation.signs 32 0x43b8849686758694653264b1b6716498849686756375869461536152653264b1b6716498849686756375869461536152653264b1b67185b743b7637571b487b361536152653274b184b06375653275ba6375b073653285b170b140b1b7a1657161b075ba81b771b4b07374b170b1b7a1b7a4a5b174b174baa1b4))).map Grid.toRows)
private def box19941_7_gram29_run0 : Option (Grid 12) := box19941_7_gram29_run0Rows.map Grid.ofRows
private theorem box19941_7_gram29_run0_eq : (box19941_7_gram21_right.bind (run row19941Orientation.signs 32 0x43b8849686758694653264b1b6716498849686756375869461536152653264b1b6716498849686756375869461536152653264b1b67185b743b7637571b487b361536152653274b184b06375653275ba6375b073653285b170b140b1b7a1657161b075ba81b771b4b07374b170b1b7a1b7a4a5b174b174baa1b4)) = box19941_7_gram29_run0 := by decide +kernel

private def box19941_7_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_7_gram29_run0.bind (run row19941Orientation.signs 29 0x43b8849686758694653264b1b6716498849686756375869461536152653264b1b6716498849686756375869461536152653264b1b67185b743b7))).map Grid.toRows)
private def box19941_7_gram29_run32 : Option (Grid 12) := box19941_7_gram29_run32Rows.map Grid.ofRows
private theorem box19941_7_gram29_run32_eq : (box19941_7_gram29_run0.bind (run row19941Orientation.signs 29 0x43b8849686758694653264b1b6716498849686756375869461536152653264b1b6716498849686756375869461536152653264b1b67185b743b7)) = box19941_7_gram29_run32 := by decide +kernel

private theorem box19941_7_gram29_run : box19941_7_gram21_right.bind (run row19941Orientation.signs 61 0x43b8849686758694653264b1b6716498849686756375869461536152653264b1b6716498849686756375869461536152653264b1b67185b743b7637571b487b361536152653274b184b06375653275ba6375b073653285b170b140b1b7a1657161b075ba81b771b4b07374b170b1b7a1b7a4a5b174b174baa1b4) = box19941_7_gram29_run32 :=
  run_from_eq row19941Orientation.signs 32 29 0x43b8849686758694653264b1b6716498849686756375869461536152653264b1b6716498849686756375869461536152653264b1b67185b743b7637571b487b361536152653274b184b06375653275ba6375b073653285b170b140b1b7a1657161b075ba81b771b4b07374b170b1b7a1b7a4a5b174b174baa1b4 box19941_7_gram29_run0_eq (box19941_7_gram29_run32_eq)

def box19941_7_gram29 : Tree 12 := .close 61 0x43b8849686758694653264b1b6716498849686756375869461536152653264b1b6716498849686756375869461536152653264b1b67185b743b7637571b487b361536152653274b184b06375653275ba6375b073653285b170b140b1b7a1657161b075ba81b771b4b07374b170b1b7a1b7a4a5b174b174baa1b4
private theorem box19941_7_gram29_checked : box19941_7_gram29.checkToFrom row19941Orientation.signs (fun _ => false) box19941_7_gram21_right = true :=
  Tree.checkToFrom_close_eq box19941_7_gram29_run (by decide +kernel)

def box19941_7_gram21 : Tree 12 := .split 7 0xb073708393b887b3b671b731b031 4 11 (40853768433245) box19941_7_gram22 box19941_7_gram29
private theorem box19941_7_gram21_checked : box19941_7_gram21.checkToFrom row19941Orientation.signs (fun _ => false) box19941_7_gram20_left = true :=
  Tree.checkToFrom_split_eq box19941_7_gram21_run box19941_7_gram21_left_eq box19941_7_gram21_right_eq box19941_7_gram22_checked box19941_7_gram29_checked

private def box19941_7_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_7_gram20_right.bind (run row19941Orientation.signs 5 0x40b181b0b052b210b031))).map Grid.toRows)
private def box19941_7_gram30_run0 : Option (Grid 12) := box19941_7_gram30_run0Rows.map Grid.ofRows
private theorem box19941_7_gram30_run0_eq : (box19941_7_gram20_right.bind (run row19941Orientation.signs 5 0x40b181b0b052b210b031)) = box19941_7_gram30_run0 := by decide +kernel

private theorem box19941_7_gram30_run : box19941_7_gram20_right.bind (run row19941Orientation.signs 5 0x40b181b0b052b210b031) = box19941_7_gram30_run0 :=
  box19941_7_gram30_run0_eq

private def box19941_7_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_7_gram30_run0 0 0 4 11 (40853768433245) false).map Grid.toRows)
private def box19941_7_gram30_left : Option (Grid 12) := box19941_7_gram30_leftRows.map Grid.ofRows
private theorem box19941_7_gram30_left_eq : splitChild? row19941Orientation.signs box19941_7_gram30_run0 0 0 4 11 (40853768433245) false = box19941_7_gram30_left := by decide +kernel

private def box19941_7_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_7_gram30_run0 0 0 4 11 (40853768433245) true).map Grid.toRows)
private def box19941_7_gram30_right : Option (Grid 12) := box19941_7_gram30_rightRows.map Grid.ofRows
private theorem box19941_7_gram30_right_eq : splitChild? row19941Orientation.signs box19941_7_gram30_run0 0 0 4 11 (40853768433245) true = box19941_7_gram30_right := by decide +kernel

private def box19941_7_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_7_gram30_left.bind (run row19941Orientation.signs 3 0x54b142b140b1))).map Grid.toRows)
private def box19941_7_gram31_run0 : Option (Grid 12) := box19941_7_gram31_run0Rows.map Grid.ofRows
private theorem box19941_7_gram31_run0_eq : (box19941_7_gram30_left.bind (run row19941Orientation.signs 3 0x54b142b140b1)) = box19941_7_gram31_run0 := by decide +kernel

private theorem box19941_7_gram31_run : box19941_7_gram30_left.bind (run row19941Orientation.signs 3 0x54b142b140b1) = box19941_7_gram31_run0 :=
  box19941_7_gram31_run0_eq

private def box19941_7_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_7_gram31_run0 0 0 3 11 (-123059697599746) false).map Grid.toRows)
private def box19941_7_gram31_left : Option (Grid 12) := box19941_7_gram31_leftRows.map Grid.ofRows
private theorem box19941_7_gram31_left_eq : splitChild? row19941Orientation.signs box19941_7_gram31_run0 0 0 3 11 (-123059697599746) false = box19941_7_gram31_left := by decide +kernel

private def box19941_7_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_7_gram31_run0 0 0 3 11 (-123059697599746) true).map Grid.toRows)
private def box19941_7_gram31_right : Option (Grid 12) := box19941_7_gram31_rightRows.map Grid.ofRows
private theorem box19941_7_gram31_right_eq : splitChild? row19941Orientation.signs box19941_7_gram31_run0 0 0 3 11 (-123059697599746) true = box19941_7_gram31_right := by decide +kernel

private def box19941_7_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_7_gram31_left.bind (run row19941Orientation.signs 31 0x9430431093b8409390439062605260325021b940324093b890b821b442939083b9439243906293b84296b943924393b8b94364b093b8425343b1b671b731))).map Grid.toRows)
private def box19941_7_gram32_run0 : Option (Grid 12) := box19941_7_gram32_run0Rows.map Grid.ofRows
private theorem box19941_7_gram32_run0_eq : (box19941_7_gram31_left.bind (run row19941Orientation.signs 31 0x9430431093b8409390439062605260325021b940324093b890b821b442939083b9439243906293b84296b943924393b8b94364b093b8425343b1b671b731)) = box19941_7_gram32_run0 := by decide +kernel

private theorem box19941_7_gram32_run : box19941_7_gram31_left.bind (run row19941Orientation.signs 31 0x9430431093b8409390439062605260325021b940324093b890b821b442939083b9439243906293b84296b943924393b8b94364b093b8425343b1b671b731) = box19941_7_gram32_run0 :=
  box19941_7_gram32_run0_eq

def box19941_7_gram32 : Tree 12 := .close 31 0x9430431093b8409390439062605260325021b940324093b890b821b442939083b9439243906293b84296b943924393b8b94364b093b8425343b1b671b731
private theorem box19941_7_gram32_checked : box19941_7_gram32.checkToFrom row19941Orientation.signs (fun _ => false) box19941_7_gram31_left = true :=
  Tree.checkToFrom_close_eq box19941_7_gram32_run (by decide +kernel)

private def box19941_7_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_7_gram31_right.bind (run row19941Orientation.signs 24 0x90439062605265329032603240b1321093b8b943924350b2b05242b021b093b8b253b943b052b21093b8b94343b1b031))).map Grid.toRows)
private def box19941_7_gram33_run0 : Option (Grid 12) := box19941_7_gram33_run0Rows.map Grid.ofRows
private theorem box19941_7_gram33_run0_eq : (box19941_7_gram31_right.bind (run row19941Orientation.signs 24 0x90439062605265329032603240b1321093b8b943924350b2b05242b021b093b8b253b943b052b21093b8b94343b1b031)) = box19941_7_gram33_run0 := by decide +kernel

private theorem box19941_7_gram33_run : box19941_7_gram31_right.bind (run row19941Orientation.signs 24 0x90439062605265329032603240b1321093b8b943924350b2b05242b021b093b8b253b943b052b21093b8b94343b1b031) = box19941_7_gram33_run0 :=
  box19941_7_gram33_run0_eq

def box19941_7_gram33 : Tree 12 := .close 24 0x90439062605265329032603240b1321093b8b943924350b2b05242b021b093b8b253b943b052b21093b8b94343b1b031
private theorem box19941_7_gram33_checked : box19941_7_gram33.checkToFrom row19941Orientation.signs (fun _ => false) box19941_7_gram31_right = true :=
  Tree.checkToFrom_close_eq box19941_7_gram33_run (by decide +kernel)

def box19941_7_gram31 : Tree 12 := .split 3 0x54b142b140b1 3 11 (-123059697599746) box19941_7_gram32 box19941_7_gram33
private theorem box19941_7_gram31_checked : box19941_7_gram31.checkToFrom row19941Orientation.signs (fun _ => false) box19941_7_gram30_left = true :=
  Tree.checkToFrom_split_eq box19941_7_gram31_run box19941_7_gram31_left_eq box19941_7_gram31_right_eq box19941_7_gram32_checked box19941_7_gram33_checked

private def box19941_7_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_7_gram30_right.bind (run row19941Orientation.signs 21 0x70b1b7a1b7a474b1b7a474b1b7a474b1b7a474b1b7a474b1b7a474b1b7a474b1a1b4b7a474b154b143b0))).map Grid.toRows)
private def box19941_7_gram34_run0 : Option (Grid 12) := box19941_7_gram34_run0Rows.map Grid.ofRows
private theorem box19941_7_gram34_run0_eq : (box19941_7_gram30_right.bind (run row19941Orientation.signs 21 0x70b1b7a1b7a474b1b7a474b1b7a474b1b7a474b1b7a474b1b7a474b1b7a474b1a1b4b7a474b154b143b0)) = box19941_7_gram34_run0 := by decide +kernel

private theorem box19941_7_gram34_run : box19941_7_gram30_right.bind (run row19941Orientation.signs 21 0x70b1b7a1b7a474b1b7a474b1b7a474b1b7a474b1b7a474b1b7a474b1b7a474b1a1b4b7a474b154b143b0) = box19941_7_gram34_run0 :=
  box19941_7_gram34_run0_eq

private def box19941_7_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_7_gram34_run0 0 0 3 11 (-123059697599746) false).map Grid.toRows)
private def box19941_7_gram34_left : Option (Grid 12) := box19941_7_gram34_leftRows.map Grid.ofRows
private theorem box19941_7_gram34_left_eq : splitChild? row19941Orientation.signs box19941_7_gram34_run0 0 0 3 11 (-123059697599746) false = box19941_7_gram34_left := by decide +kernel

private def box19941_7_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_7_gram34_run0 0 0 3 11 (-123059697599746) true).map Grid.toRows)
private def box19941_7_gram34_right : Option (Grid 12) := box19941_7_gram34_rightRows.map Grid.ofRows
private theorem box19941_7_gram34_right_eq : splitChild? row19941Orientation.signs box19941_7_gram34_run0 0 0 3 11 (-123059697599746) true = box19941_7_gram34_right := by decide +kernel

private def box19941_7_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_7_gram34_left.bind (run row19941Orientation.signs 7 0xb0525431b21093b8b07343b1b731))).map Grid.toRows)
private def box19941_7_gram35_run0 : Option (Grid 12) := box19941_7_gram35_run0Rows.map Grid.ofRows
private theorem box19941_7_gram35_run0_eq : (box19941_7_gram34_left.bind (run row19941Orientation.signs 7 0xb0525431b21093b8b07343b1b731)) = box19941_7_gram35_run0 := by decide +kernel

private theorem box19941_7_gram35_run : box19941_7_gram34_left.bind (run row19941Orientation.signs 7 0xb0525431b21093b8b07343b1b731) = box19941_7_gram35_run0 :=
  box19941_7_gram35_run0_eq

private def box19941_7_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_7_gram35_run0 0 0 4 11 (52597472599888) false).map Grid.toRows)
private def box19941_7_gram35_left : Option (Grid 12) := box19941_7_gram35_leftRows.map Grid.ofRows
private theorem box19941_7_gram35_left_eq : splitChild? row19941Orientation.signs box19941_7_gram35_run0 0 0 4 11 (52597472599888) false = box19941_7_gram35_left := by decide +kernel

private def box19941_7_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_7_gram35_run0 0 0 4 11 (52597472599888) true).map Grid.toRows)
private def box19941_7_gram35_right : Option (Grid 12) := box19941_7_gram35_rightRows.map Grid.ofRows
private theorem box19941_7_gram35_right_eq : splitChild? row19941Orientation.signs box19941_7_gram35_run0 0 0 4 11 (52597472599888) true = box19941_7_gram35_right := by decide +kernel

private def box19941_7_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_7_gram35_left.bind (run row19941Orientation.signs 32 0x9076976597539543904397629532653272b1b24093b87296637597b371b342939083b073b94395439243653270b1b7a1632075ba93b8a5b471b34253b9436052b7a1543193b8a1b450b4b94354b143b142b140b1))).map Grid.toRows)
private def box19941_7_gram36_run0 : Option (Grid 12) := box19941_7_gram36_run0Rows.map Grid.ofRows
private theorem box19941_7_gram36_run0_eq : (box19941_7_gram35_left.bind (run row19941Orientation.signs 32 0x9076976597539543904397629532653272b1b24093b87296637597b371b342939083b073b94395439243653270b1b7a1632075ba93b8a5b471b34253b9436052b7a1543193b8a1b450b4b94354b143b142b140b1)) = box19941_7_gram36_run0 := by decide +kernel

private def box19941_7_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_7_gram36_run0.bind (run row19941Orientation.signs 10 0x9076976597539543904397629532653272b1b240))).map Grid.toRows)
private def box19941_7_gram36_run32 : Option (Grid 12) := box19941_7_gram36_run32Rows.map Grid.ofRows
private theorem box19941_7_gram36_run32_eq : (box19941_7_gram36_run0.bind (run row19941Orientation.signs 10 0x9076976597539543904397629532653272b1b240)) = box19941_7_gram36_run32 := by decide +kernel

private theorem box19941_7_gram36_run : box19941_7_gram35_left.bind (run row19941Orientation.signs 42 0x9076976597539543904397629532653272b1b24093b87296637597b371b342939083b073b94395439243653270b1b7a1632075ba93b8a5b471b34253b9436052b7a1543193b8a1b450b4b94354b143b142b140b1) = box19941_7_gram36_run32 :=
  run_from_eq row19941Orientation.signs 32 10 0x9076976597539543904397629532653272b1b24093b87296637597b371b342939083b073b94395439243653270b1b7a1632075ba93b8a5b471b34253b9436052b7a1543193b8a1b450b4b94354b143b142b140b1 box19941_7_gram36_run0_eq (box19941_7_gram36_run32_eq)

def box19941_7_gram36 : Tree 12 := .close 42 0x9076976597539543904397629532653272b1b24093b87296637597b371b342939083b073b94395439243653270b1b7a1632075ba93b8a5b471b34253b9436052b7a1543193b8a1b450b4b94354b143b142b140b1
private theorem box19941_7_gram36_checked : box19941_7_gram36.checkToFrom row19941Orientation.signs (fun _ => false) box19941_7_gram35_left = true :=
  Tree.checkToFrom_close_eq box19941_7_gram36_run (by decide +kernel)

private def box19941_7_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_7_gram35_right.bind (run row19941Orientation.signs 32 0x436063406498849686756375869487b36052653240b1643075ba64988675637550b48694b0526052653240b1b7a16430b21075ba85b7637550b487b371b3b073b05260526532b7a170316320b21075ba50b471b3b0736052a5b170b1b7a140515431a1b450b484b354b143b1))).map Grid.toRows)
private def box19941_7_gram37_run0 : Option (Grid 12) := box19941_7_gram37_run0Rows.map Grid.ofRows
private theorem box19941_7_gram37_run0_eq : (box19941_7_gram35_right.bind (run row19941Orientation.signs 32 0x436063406498849686756375869487b36052653240b1643075ba64988675637550b48694b0526052653240b1b7a16430b21075ba85b7637550b487b371b3b073b05260526532b7a170316320b21075ba50b471b3b0736052a5b170b1b7a140515431a1b450b484b354b143b1)) = box19941_7_gram37_run0 := by decide +kernel

private def box19941_7_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_7_gram37_run0.bind (run row19941Orientation.signs 22 0x436063406498849686756375869487b36052653240b1643075ba64988675637550b48694b0526052653240b1))).map Grid.toRows)
private def box19941_7_gram37_run32 : Option (Grid 12) := box19941_7_gram37_run32Rows.map Grid.ofRows
private theorem box19941_7_gram37_run32_eq : (box19941_7_gram37_run0.bind (run row19941Orientation.signs 22 0x436063406498849686756375869487b36052653240b1643075ba64988675637550b48694b0526052653240b1)) = box19941_7_gram37_run32 := by decide +kernel

private theorem box19941_7_gram37_run : box19941_7_gram35_right.bind (run row19941Orientation.signs 54 0x436063406498849686756375869487b36052653240b1643075ba64988675637550b48694b0526052653240b1b7a16430b21075ba85b7637550b487b371b3b073b05260526532b7a170316320b21075ba50b471b3b0736052a5b170b1b7a140515431a1b450b484b354b143b1) = box19941_7_gram37_run32 :=
  run_from_eq row19941Orientation.signs 32 22 0x436063406498849686756375869487b36052653240b1643075ba64988675637550b48694b0526052653240b1b7a16430b21075ba85b7637550b487b371b3b073b05260526532b7a170316320b21075ba50b471b3b0736052a5b170b1b7a140515431a1b450b484b354b143b1 box19941_7_gram37_run0_eq (box19941_7_gram37_run32_eq)

def box19941_7_gram37 : Tree 12 := .close 54 0x436063406498849686756375869487b36052653240b1643075ba64988675637550b48694b0526052653240b1b7a16430b21075ba85b7637550b487b371b3b073b05260526532b7a170316320b21075ba50b471b3b0736052a5b170b1b7a140515431a1b450b484b354b143b1
private theorem box19941_7_gram37_checked : box19941_7_gram37.checkToFrom row19941Orientation.signs (fun _ => false) box19941_7_gram35_right = true :=
  Tree.checkToFrom_close_eq box19941_7_gram37_run (by decide +kernel)

def box19941_7_gram35 : Tree 12 := .split 7 0xb0525431b21093b8b07343b1b731 4 11 (52597472599888) box19941_7_gram36 box19941_7_gram37
private theorem box19941_7_gram35_checked : box19941_7_gram35.checkToFrom row19941Orientation.signs (fun _ => false) box19941_7_gram34_left = true :=
  Tree.checkToFrom_split_eq box19941_7_gram35_run box19941_7_gram35_left_eq box19941_7_gram35_right_eq box19941_7_gram36_checked box19941_7_gram37_checked

private def box19941_7_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_7_gram34_right.bind (run row19941Orientation.signs 32 0x8496869484b08640643063203210649884966085869480b321538652b05264306320321082b3b253215360526532603240b184b021b06320321080b3215350b2b05260528231502121b0321085b3b253b0524051854121b0b21084b354b381b343b1b031))).map Grid.toRows)
private def box19941_7_gram38_run0 : Option (Grid 12) := box19941_7_gram38_run0Rows.map Grid.ofRows
private theorem box19941_7_gram38_run0_eq : (box19941_7_gram34_right.bind (run row19941Orientation.signs 32 0x8496869484b08640643063203210649884966085869480b321538652b05264306320321082b3b253215360526532603240b184b021b06320321080b3215350b2b05260528231502121b0321085b3b253b0524051854121b0b21084b354b381b343b1b031)) = box19941_7_gram38_run0 := by decide +kernel

private def box19941_7_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_7_gram38_run0.bind (run row19941Orientation.signs 18 0x8496869484b08640643063203210649884966085869480b321538652b052643063203210))).map Grid.toRows)
private def box19941_7_gram38_run32 : Option (Grid 12) := box19941_7_gram38_run32Rows.map Grid.ofRows
private theorem box19941_7_gram38_run32_eq : (box19941_7_gram38_run0.bind (run row19941Orientation.signs 18 0x8496869484b08640643063203210649884966085869480b321538652b052643063203210)) = box19941_7_gram38_run32 := by decide +kernel

private theorem box19941_7_gram38_run : box19941_7_gram34_right.bind (run row19941Orientation.signs 50 0x8496869484b08640643063203210649884966085869480b321538652b05264306320321082b3b253215360526532603240b184b021b06320321080b3215350b2b05260528231502121b0321085b3b253b0524051854121b0b21084b354b381b343b1b031) = box19941_7_gram38_run32 :=
  run_from_eq row19941Orientation.signs 32 18 0x8496869484b08640643063203210649884966085869480b321538652b05264306320321082b3b253215360526532603240b184b021b06320321080b3215350b2b05260528231502121b0321085b3b253b0524051854121b0b21084b354b381b343b1b031 box19941_7_gram38_run0_eq (box19941_7_gram38_run32_eq)

def box19941_7_gram38 : Tree 12 := .close 50 0x8496869484b08640643063203210649884966085869480b321538652b05264306320321082b3b253215360526532603240b184b021b06320321080b3215350b2b05260528231502121b0321085b3b253b0524051854121b0b21084b354b381b343b1b031
private theorem box19941_7_gram38_checked : box19941_7_gram38.checkToFrom row19941Orientation.signs (fun _ => false) box19941_7_gram34_right = true :=
  Tree.checkToFrom_close_eq box19941_7_gram38_run (by decide +kernel)

def box19941_7_gram34 : Tree 12 := .split 21 0x70b1b7a1b7a474b1b7a474b1b7a474b1b7a474b1b7a474b1b7a474b1b7a474b1a1b4b7a474b154b143b0 3 11 (-123059697599746) box19941_7_gram35 box19941_7_gram38
private theorem box19941_7_gram34_checked : box19941_7_gram34.checkToFrom row19941Orientation.signs (fun _ => false) box19941_7_gram30_right = true :=
  Tree.checkToFrom_split_eq box19941_7_gram34_run box19941_7_gram34_left_eq box19941_7_gram34_right_eq box19941_7_gram35_checked box19941_7_gram38_checked

def box19941_7_gram30 : Tree 12 := .split 5 0x40b181b0b052b210b031 4 11 (40853768433245) box19941_7_gram31 box19941_7_gram34
private theorem box19941_7_gram30_checked : box19941_7_gram30.checkToFrom row19941Orientation.signs (fun _ => false) box19941_7_gram20_right = true :=
  Tree.checkToFrom_split_eq box19941_7_gram30_run box19941_7_gram30_left_eq box19941_7_gram30_right_eq box19941_7_gram31_checked box19941_7_gram34_checked

def box19941_7_gram20 : Tree 12 := .split 6 0x4371b65274b1b251b051b731 3 11 (-134803401766389) box19941_7_gram21 box19941_7_gram30
theorem box19941_7_gram20_checked : box19941_7_gram20.checkToFrom row19941Orientation.signs (fun _ => false) box19941_7_gram19_left = true :=
  Tree.checkToFrom_split_eq box19941_7_gram20_run box19941_7_gram20_left_eq box19941_7_gram20_right_eq box19941_7_gram21_checked box19941_7_gram30_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
