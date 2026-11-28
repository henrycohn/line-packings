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
private def box19941_21_gram268_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram242_right.bind (run row19941Orientation.signs 7 0xa3414351a5b4a1b454b1b251b051))).map Grid.toRows)
private def box19941_21_gram268_run0 : Option (Grid 12) := box19941_21_gram268_run0Rows.map Grid.ofRows
private theorem box19941_21_gram268_run0_eq : (box19941_21_gram242_right.bind (run row19941Orientation.signs 7 0xa3414351a5b4a1b454b1b251b051)) = box19941_21_gram268_run0 := by decide +kernel

private theorem box19941_21_gram268_run : box19941_21_gram242_right.bind (run row19941Orientation.signs 7 0xa3414351a5b4a1b454b1b251b051) = box19941_21_gram268_run0 :=
  box19941_21_gram268_run0_eq

private def box19941_21_gram268_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram268_run0 0 0 3 11 (-93538505663266) false).map Grid.toRows)
private def box19941_21_gram268_left : Option (Grid 12) := box19941_21_gram268_leftRows.map Grid.ofRows
private theorem box19941_21_gram268_left_eq : splitChild? row19941Orientation.signs box19941_21_gram268_run0 0 0 3 11 (-93538505663266) false = box19941_21_gram268_left := by decide +kernel

private def box19941_21_gram268_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram268_run0 0 0 3 11 (-93538505663266) true).map Grid.toRows)
private def box19941_21_gram268_right : Option (Grid 12) := box19941_21_gram268_rightRows.map Grid.ofRows
private theorem box19941_21_gram268_right_eq : splitChild? row19941Orientation.signs box19941_21_gram268_run0 0 0 3 11 (-93538505663266) true = box19941_21_gram268_right := by decide +kernel

private theorem box19941_21_gram269_run : box19941_21_gram268_left.bind (run row19941Orientation.signs 0 0x0) = box19941_21_gram268_left :=
  run_from_zero row19941Orientation.signs 0 box19941_21_gram268_left

private def box19941_21_gram269_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram268_left 0 0 4 11 (47813236682661) false).map Grid.toRows)
private def box19941_21_gram269_left : Option (Grid 12) := box19941_21_gram269_leftRows.map Grid.ofRows
private theorem box19941_21_gram269_left_eq : splitChild? row19941Orientation.signs box19941_21_gram268_left 0 0 4 11 (47813236682661) false = box19941_21_gram269_left := by decide +kernel

private def box19941_21_gram269_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram268_left 0 0 4 11 (47813236682661) true).map Grid.toRows)
private def box19941_21_gram269_right : Option (Grid 12) := box19941_21_gram269_rightRows.map Grid.ofRows
private theorem box19941_21_gram269_right_eq : splitChild? row19941Orientation.signs box19941_21_gram268_left 0 0 4 11 (47813236682661) true = box19941_21_gram269_right := by decide +kernel

private def box19941_21_gram270_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram269_left.bind (run row19941Orientation.signs 32 0x637560b48694b054b0a380a350626052a03184b064b0b680a130652060b450b48694a0b3b0a380a350626052b051a03184b064b0b680a13060b450b48694a0b3b0a380a350626052b051a03184b064b0b680a13060b450b48694a0b35062b05164b0b68060b48694506264b0b68060b4869480a3a03184b064b0b680a130b6a7869480a3a03184b064b0b680a630a130b6a760b4869480a3a653a2536532a03184b064b0a130632075bab6a7a5b380a36052a5b1b671b0415041a0314031a630a1306320612043baa8b3a0b3b7a3a04360526532a341b041a04150414031632043ba60524351a3415041a531403143baa2b5a1b454b1))).map Grid.toRows)
private def box19941_21_gram270_run0 : Option (Grid 12) := box19941_21_gram270_run0Rows.map Grid.ofRows
private theorem box19941_21_gram270_run0_eq : (box19941_21_gram269_left.bind (run row19941Orientation.signs 32 0x637560b48694b054b0a380a350626052a03184b064b0b680a130652060b450b48694a0b3b0a380a350626052b051a03184b064b0b680a13060b450b48694a0b3b0a380a350626052b051a03184b064b0b680a13060b450b48694a0b35062b05164b0b68060b48694506264b0b68060b4869480a3a03184b064b0b680a130b6a7869480a3a03184b064b0b680a630a130b6a760b4869480a3a653a2536532a03184b064b0a130632075bab6a7a5b380a36052a5b1b671b0415041a0314031a630a1306320612043baa8b3a0b3b7a3a04360526532a341b041a04150414031632043ba60524351a3415041a531403143baa2b5a1b454b1)) = box19941_21_gram270_run0 := by decide +kernel

private def box19941_21_gram270_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram270_run0.bind (run row19941Orientation.signs 32 0x637560b48694b054b0a380a350626052a03184b064b0b680a130652060b450b48694a0b3b0a380a350626052b051a03184b064b0b680a13060b450b48694a0b3b0a380a350626052b051a03184b064b0b680a13060b450b48694a0b35062b05164b0b68060b48694506264b0b68060b4869480a3a03184b064b0b680a130b6a7869480a3a03184b064b0b680a630a130b6a760b4869480a3a653a2536532a03184b064b0a130632075bab6a7a5b380a36052a5b1b671))).map Grid.toRows)
private def box19941_21_gram270_run32 : Option (Grid 12) := box19941_21_gram270_run32Rows.map Grid.ofRows
private theorem box19941_21_gram270_run32_eq : (box19941_21_gram270_run0.bind (run row19941Orientation.signs 32 0x637560b48694b054b0a380a350626052a03184b064b0b680a130652060b450b48694a0b3b0a380a350626052b051a03184b064b0b680a13060b450b48694a0b3b0a380a350626052b051a03184b064b0b680a13060b450b48694a0b35062b05164b0b68060b48694506264b0b68060b4869480a3a03184b064b0b680a130b6a7869480a3a03184b064b0b680a630a130b6a760b4869480a3a653a2536532a03184b064b0a130632075bab6a7a5b380a36052a5b1b671)) = box19941_21_gram270_run32 := by decide +kernel

private def box19941_21_gram270_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram270_run32.bind (run row19941Orientation.signs 32 0x637560b48694b054b0a380a350626052a03184b064b0b680a130652060b450b48694a0b3b0a380a350626052b051a03184b064b0b680a13060b450b48694a0b3b0a380a350626052b051a03184b064b0b680a13060b450b48694a0b35062b05164b0b68060b48694506264b0b68060b4869480a3a031))).map Grid.toRows)
private def box19941_21_gram270_run64 : Option (Grid 12) := box19941_21_gram270_run64Rows.map Grid.ofRows
private theorem box19941_21_gram270_run64_eq : (box19941_21_gram270_run32.bind (run row19941Orientation.signs 32 0x637560b48694b054b0a380a350626052a03184b064b0b680a130652060b450b48694a0b3b0a380a350626052b051a03184b064b0b680a13060b450b48694a0b3b0a380a350626052b051a03184b064b0b680a13060b450b48694a0b35062b05164b0b68060b48694506264b0b68060b4869480a3a031)) = box19941_21_gram270_run64 := by decide +kernel

private def box19941_21_gram270_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram270_run64.bind (run row19941Orientation.signs 27 0x637560b48694b054b0a380a350626052a03184b064b0b680a130652060b450b48694a0b3b0a380a350626052b051a03184b064b0b680))).map Grid.toRows)
private def box19941_21_gram270_run96 : Option (Grid 12) := box19941_21_gram270_run96Rows.map Grid.ofRows
private theorem box19941_21_gram270_run96_eq : (box19941_21_gram270_run64.bind (run row19941Orientation.signs 27 0x637560b48694b054b0a380a350626052a03184b064b0b680a130652060b450b48694a0b3b0a380a350626052b051a03184b064b0b680)) = box19941_21_gram270_run96 := by decide +kernel

private theorem box19941_21_gram270_run : box19941_21_gram269_left.bind (run row19941Orientation.signs 123 0x637560b48694b054b0a380a350626052a03184b064b0b680a130652060b450b48694a0b3b0a380a350626052b051a03184b064b0b680a13060b450b48694a0b3b0a380a350626052b051a03184b064b0b680a13060b450b48694a0b35062b05164b0b68060b48694506264b0b68060b4869480a3a03184b064b0b680a130b6a7869480a3a03184b064b0b680a630a130b6a760b4869480a3a653a2536532a03184b064b0a130632075bab6a7a5b380a36052a5b1b671b0415041a0314031a630a1306320612043baa8b3a0b3b7a3a04360526532a341b041a04150414031632043ba60524351a3415041a531403143baa2b5a1b454b1) = box19941_21_gram270_run96 :=
  run_from_eq row19941Orientation.signs 32 91 0x637560b48694b054b0a380a350626052a03184b064b0b680a130652060b450b48694a0b3b0a380a350626052b051a03184b064b0b680a13060b450b48694a0b3b0a380a350626052b051a03184b064b0b680a13060b450b48694a0b35062b05164b0b68060b48694506264b0b68060b4869480a3a03184b064b0b680a130b6a7869480a3a03184b064b0b680a630a130b6a760b4869480a3a653a2536532a03184b064b0a130632075bab6a7a5b380a36052a5b1b671b0415041a0314031a630a1306320612043baa8b3a0b3b7a3a04360526532a341b041a04150414031632043ba60524351a3415041a531403143baa2b5a1b454b1 box19941_21_gram270_run0_eq (run_from_eq row19941Orientation.signs 32 59 0x637560b48694b054b0a380a350626052a03184b064b0b680a130652060b450b48694a0b3b0a380a350626052b051a03184b064b0b680a13060b450b48694a0b3b0a380a350626052b051a03184b064b0b680a13060b450b48694a0b35062b05164b0b68060b48694506264b0b68060b4869480a3a03184b064b0b680a130b6a7869480a3a03184b064b0b680a630a130b6a760b4869480a3a653a2536532a03184b064b0a130632075bab6a7a5b380a36052a5b1b671 box19941_21_gram270_run32_eq (run_from_eq row19941Orientation.signs 32 27 0x637560b48694b054b0a380a350626052a03184b064b0b680a130652060b450b48694a0b3b0a380a350626052b051a03184b064b0b680a13060b450b48694a0b3b0a380a350626052b051a03184b064b0b680a13060b450b48694a0b35062b05164b0b68060b48694506264b0b68060b4869480a3a031 box19941_21_gram270_run64_eq (box19941_21_gram270_run96_eq)))

private def box19941_21_gram270_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram270_run96 0 0 1 11 (104969822908416) false).map Grid.toRows)
private def box19941_21_gram270_left : Option (Grid 12) := box19941_21_gram270_leftRows.map Grid.ofRows
private theorem box19941_21_gram270_left_eq : splitChild? row19941Orientation.signs box19941_21_gram270_run96 0 0 1 11 (104969822908416) false = box19941_21_gram270_left := by decide +kernel

private def box19941_21_gram270_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram270_run96 0 0 1 11 (104969822908416) true).map Grid.toRows)
private def box19941_21_gram270_right : Option (Grid 12) := box19941_21_gram270_rightRows.map Grid.ofRows
private theorem box19941_21_gram270_right_eq : splitChild? row19941Orientation.signs box19941_21_gram270_run96 0 0 1 11 (104969822908416) true = box19941_21_gram270_right := by decide +kernel

private def box19941_21_gram271_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram270_left.bind (run row19941Orientation.signs 18 0x536232a0531050b4a0b3b0a3a263a06350626052a632653254b150b140b1b05163b0b680))).map Grid.toRows)
private def box19941_21_gram271_run0 : Option (Grid 12) := box19941_21_gram271_run0Rows.map Grid.ofRows
private theorem box19941_21_gram271_run0_eq : (box19941_21_gram270_left.bind (run row19941Orientation.signs 18 0x536232a0531050b4a0b3b0a3a263a06350626052a632653254b150b140b1b05163b0b680)) = box19941_21_gram271_run0 := by decide +kernel

private theorem box19941_21_gram271_run : box19941_21_gram270_left.bind (run row19941Orientation.signs 18 0x536232a0531050b4a0b3b0a3a263a06350626052a632653254b150b140b1b05163b0b680) = box19941_21_gram271_run0 :=
  box19941_21_gram271_run0_eq

def box19941_21_gram271 : Tree 12 := .close 18 0x536232a0531050b4a0b3b0a3a263a06350626052a632653254b150b140b1b05163b0b680
private theorem box19941_21_gram271_checked : box19941_21_gram271.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram270_left = true :=
  Tree.checkToFrom_close_eq box19941_21_gram271_run (by decide +kernel)

private def box19941_21_gram272_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram270_right.bind (run row19941Orientation.signs 10 0xa21021b5a1b4a0b3b2a3a263b051b34163b0b680))).map Grid.toRows)
private def box19941_21_gram272_run0 : Option (Grid 12) := box19941_21_gram272_run0Rows.map Grid.ofRows
private theorem box19941_21_gram272_run0_eq : (box19941_21_gram270_right.bind (run row19941Orientation.signs 10 0xa21021b5a1b4a0b3b2a3a263b051b34163b0b680)) = box19941_21_gram272_run0 := by decide +kernel

private theorem box19941_21_gram272_run : box19941_21_gram270_right.bind (run row19941Orientation.signs 10 0xa21021b5a1b4a0b3b2a3a263b051b34163b0b680) = box19941_21_gram272_run0 :=
  box19941_21_gram272_run0_eq

def box19941_21_gram272 : Tree 12 := .close 10 0xa21021b5a1b4a0b3b2a3a263b051b34163b0b680
private theorem box19941_21_gram272_checked : box19941_21_gram272.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram270_right = true :=
  Tree.checkToFrom_close_eq box19941_21_gram272_run (by decide +kernel)

def box19941_21_gram270 : Tree 12 := .split 123 0x637560b48694b054b0a380a350626052a03184b064b0b680a130652060b450b48694a0b3b0a380a350626052b051a03184b064b0b680a13060b450b48694a0b3b0a380a350626052b051a03184b064b0b680a13060b450b48694a0b35062b05164b0b68060b48694506264b0b68060b4869480a3a03184b064b0b680a130b6a7869480a3a03184b064b0b680a630a130b6a760b4869480a3a653a2536532a03184b064b0a130632075bab6a7a5b380a36052a5b1b671b0415041a0314031a630a1306320612043baa8b3a0b3b7a3a04360526532a341b041a04150414031632043ba60524351a3415041a531403143baa2b5a1b454b1 1 11 (104969822908416) box19941_21_gram271 box19941_21_gram272
private theorem box19941_21_gram270_checked : box19941_21_gram270.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram269_left = true :=
  Tree.checkToFrom_split_eq box19941_21_gram270_run box19941_21_gram270_left_eq box19941_21_gram270_right_eq box19941_21_gram271_checked box19941_21_gram272_checked

private def box19941_21_gram273_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram269_right.bind (run row19941Orientation.signs 2 0xa2b5a5b4))).map Grid.toRows)
private def box19941_21_gram273_run0 : Option (Grid 12) := box19941_21_gram273_run0Rows.map Grid.ofRows
private theorem box19941_21_gram273_run0_eq : (box19941_21_gram269_right.bind (run row19941Orientation.signs 2 0xa2b5a5b4)) = box19941_21_gram273_run0 := by decide +kernel

private theorem box19941_21_gram273_run : box19941_21_gram269_right.bind (run row19941Orientation.signs 2 0xa2b5a5b4) = box19941_21_gram273_run0 :=
  box19941_21_gram273_run0_eq

private def box19941_21_gram273_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram273_run0 0 0 1 11 (104969822908416) false).map Grid.toRows)
private def box19941_21_gram273_left : Option (Grid 12) := box19941_21_gram273_leftRows.map Grid.ofRows
private theorem box19941_21_gram273_left_eq : splitChild? row19941Orientation.signs box19941_21_gram273_run0 0 0 1 11 (104969822908416) false = box19941_21_gram273_left := by decide +kernel

private def box19941_21_gram273_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram273_run0 0 0 1 11 (104969822908416) true).map Grid.toRows)
private def box19941_21_gram273_right : Option (Grid 12) := box19941_21_gram273_rightRows.map Grid.ofRows
private theorem box19941_21_gram273_right_eq : splitChild? row19941Orientation.signs box19941_21_gram273_run0 0 0 1 11 (104969822908416) true = box19941_21_gram273_right := by decide +kernel

private def box19941_21_gram274_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram273_left.bind (run row19941Orientation.signs 14 0x65326320605265326320605250b1b07370b4b07370b474bab051b731))).map Grid.toRows)
private def box19941_21_gram274_run0 : Option (Grid 12) := box19941_21_gram274_run0Rows.map Grid.ofRows
private theorem box19941_21_gram274_run0_eq : (box19941_21_gram273_left.bind (run row19941Orientation.signs 14 0x65326320605265326320605250b1b07370b4b07370b474bab051b731)) = box19941_21_gram274_run0 := by decide +kernel

private theorem box19941_21_gram274_run : box19941_21_gram273_left.bind (run row19941Orientation.signs 14 0x65326320605265326320605250b1b07370b4b07370b474bab051b731) = box19941_21_gram274_run0 :=
  box19941_21_gram274_run0_eq

private def box19941_21_gram274_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram274_run0 0 0 4 11 (59244553927812) false).map Grid.toRows)
private def box19941_21_gram274_left : Option (Grid 12) := box19941_21_gram274_leftRows.map Grid.ofRows
private theorem box19941_21_gram274_left_eq : splitChild? row19941Orientation.signs box19941_21_gram274_run0 0 0 4 11 (59244553927812) false = box19941_21_gram274_left := by decide +kernel

private def box19941_21_gram274_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram274_run0 0 0 4 11 (59244553927812) true).map Grid.toRows)
private def box19941_21_gram274_right : Option (Grid 12) := box19941_21_gram274_rightRows.map Grid.ofRows
private theorem box19941_21_gram274_right_eq : splitChild? row19941Orientation.signs box19941_21_gram274_run0 0 0 4 11 (59244553927812) true = box19941_21_gram274_right := by decide +kernel

private def box19941_21_gram275_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram274_left.bind (run row19941Orientation.signs 26 0xa0b460b46052b671a341b0415041403184b06120b6a770b4b754a653745360524351a051b0415041403175ba43baa5b4a1b454b1))).map Grid.toRows)
private def box19941_21_gram275_run0 : Option (Grid 12) := box19941_21_gram275_run0Rows.map Grid.ofRows
private theorem box19941_21_gram275_run0_eq : (box19941_21_gram274_left.bind (run row19941Orientation.signs 26 0xa0b460b46052b671a341b0415041403184b06120b6a770b4b754a653745360524351a051b0415041403175ba43baa5b4a1b454b1)) = box19941_21_gram275_run0 := by decide +kernel

private theorem box19941_21_gram275_run : box19941_21_gram274_left.bind (run row19941Orientation.signs 26 0xa0b460b46052b671a341b0415041403184b06120b6a770b4b754a653745360524351a051b0415041403175ba43baa5b4a1b454b1) = box19941_21_gram275_run0 :=
  box19941_21_gram275_run0_eq

private def box19941_21_gram275_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram275_run0 0 0 3 11 (-104969822908417) false).map Grid.toRows)
private def box19941_21_gram275_left : Option (Grid 12) := box19941_21_gram275_leftRows.map Grid.ofRows
private theorem box19941_21_gram275_left_eq : splitChild? row19941Orientation.signs box19941_21_gram275_run0 0 0 3 11 (-104969822908417) false = box19941_21_gram275_left := by decide +kernel

private def box19941_21_gram275_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram275_run0 0 0 3 11 (-104969822908417) true).map Grid.toRows)
private def box19941_21_gram275_right : Option (Grid 12) := box19941_21_gram275_rightRows.map Grid.ofRows
private theorem box19941_21_gram275_right_eq : splitChild? row19941Orientation.signs box19941_21_gram275_run0 0 0 3 11 (-104969822908417) true = box19941_21_gram275_right := by decide +kernel

private def box19941_21_gram276_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram275_left.bind (run row19941Orientation.signs 32 0x809480a3a063a653906292719761726163b06180726061b460b486949174b654a8b3817380736052653263b19781a3415041403184b064b0612074ba43bab6a760b4918487b381b370b3b07343b1b671b73164b0a6306320))).map Grid.toRows)
private def box19941_21_gram276_run0 : Option (Grid 12) := box19941_21_gram276_run0Rows.map Grid.ofRows
private theorem box19941_21_gram276_run0_eq : (box19941_21_gram275_left.bind (run row19941Orientation.signs 32 0x809480a3a063a653906292719761726163b06180726061b460b486949174b654a8b3817380736052653263b19781a3415041403184b064b0612074ba43bab6a760b4918487b381b370b3b07343b1b671b73164b0a6306320)) = box19941_21_gram276_run0 := by decide +kernel

private def box19941_21_gram276_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram276_run0.bind (run row19941Orientation.signs 12 0x809480a3a063a653906292719761726163b06180726061b4))).map Grid.toRows)
private def box19941_21_gram276_run32 : Option (Grid 12) := box19941_21_gram276_run32Rows.map Grid.ofRows
private theorem box19941_21_gram276_run32_eq : (box19941_21_gram276_run0.bind (run row19941Orientation.signs 12 0x809480a3a063a653906292719761726163b06180726061b4)) = box19941_21_gram276_run32 := by decide +kernel

private theorem box19941_21_gram276_run : box19941_21_gram275_left.bind (run row19941Orientation.signs 44 0x809480a3a063a653906292719761726163b06180726061b460b486949174b654a8b3817380736052653263b19781a3415041403184b064b0612074ba43bab6a760b4918487b381b370b3b07343b1b671b73164b0a6306320) = box19941_21_gram276_run32 :=
  run_from_eq row19941Orientation.signs 32 12 0x809480a3a063a653906292719761726163b06180726061b460b486949174b654a8b3817380736052653263b19781a3415041403184b064b0612074ba43bab6a760b4918487b381b370b3b07343b1b671b73164b0a6306320 box19941_21_gram276_run0_eq (box19941_21_gram276_run32_eq)

def box19941_21_gram276 : Tree 12 := .close 44 0x809480a3a063a653906292719761726163b06180726061b460b486949174b654a8b3817380736052653263b19781a3415041403184b064b0612074ba43bab6a760b4918487b381b370b3b07343b1b671b73164b0a6306320
private theorem box19941_21_gram276_checked : box19941_21_gram276.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram275_left = true :=
  Tree.checkToFrom_close_eq box19941_21_gram276_run (by decide +kernel)

private def box19941_21_gram277_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram275_right.bind (run row19941Orientation.signs 32 0xa36263b0b63063203210b6a721b560b4b253a253536260526532534150414031b730a63021306320321043bab6a721b560b4a5b3a0b3b0a3b253b730a6306320))).map Grid.toRows)
private def box19941_21_gram277_run0 : Option (Grid 12) := box19941_21_gram277_run0Rows.map Grid.ofRows
private theorem box19941_21_gram277_run0_eq : (box19941_21_gram275_right.bind (run row19941Orientation.signs 32 0xa36263b0b63063203210b6a721b560b4b253a253536260526532534150414031b730a63021306320321043bab6a721b560b4a5b3a0b3b0a3b253b730a6306320)) = box19941_21_gram277_run0 := by decide +kernel

private theorem box19941_21_gram277_run : box19941_21_gram275_right.bind (run row19941Orientation.signs 32 0xa36263b0b63063203210b6a721b560b4b253a253536260526532534150414031b730a63021306320321043bab6a721b560b4a5b3a0b3b0a3b253b730a6306320) = box19941_21_gram277_run0 :=
  box19941_21_gram277_run0_eq

def box19941_21_gram277 : Tree 12 := .close 32 0xa36263b0b63063203210b6a721b560b4b253a253536260526532534150414031b730a63021306320321043bab6a721b560b4a5b3a0b3b0a3b253b730a6306320
private theorem box19941_21_gram277_checked : box19941_21_gram277.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram275_right = true :=
  Tree.checkToFrom_close_eq box19941_21_gram277_run (by decide +kernel)

def box19941_21_gram275 : Tree 12 := .split 26 0xa0b460b46052b671a341b0415041403184b06120b6a770b4b754a653745360524351a051b0415041403175ba43baa5b4a1b454b1 3 11 (-104969822908417) box19941_21_gram276 box19941_21_gram277
private theorem box19941_21_gram275_checked : box19941_21_gram275.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram274_left = true :=
  Tree.checkToFrom_split_eq box19941_21_gram275_run box19941_21_gram275_left_eq box19941_21_gram275_right_eq box19941_21_gram276_checked box19941_21_gram277_checked

private def box19941_21_gram278_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram274_right.bind (run row19941Orientation.signs 20 0xa63263206120b6a7a653a253605250b1a34184b0b07343517031403143ba71baa5b4a1b470b454b1))).map Grid.toRows)
private def box19941_21_gram278_run0 : Option (Grid 12) := box19941_21_gram278_run0Rows.map Grid.ofRows
private theorem box19941_21_gram278_run0_eq : (box19941_21_gram274_right.bind (run row19941Orientation.signs 20 0xa63263206120b6a7a653a253605250b1a34184b0b07343517031403143ba71baa5b4a1b470b454b1)) = box19941_21_gram278_run0 := by decide +kernel

private theorem box19941_21_gram278_run : box19941_21_gram274_right.bind (run row19941Orientation.signs 20 0xa63263206120b6a7a653a253605250b1a34184b0b07343517031403143ba71baa5b4a1b470b454b1) = box19941_21_gram278_run0 :=
  box19941_21_gram278_run0_eq

private def box19941_21_gram278_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram278_run0 0 0 3 11 (-104747531865702) false).map Grid.toRows)
private def box19941_21_gram278_left : Option (Grid 12) := box19941_21_gram278_leftRows.map Grid.ofRows
private theorem box19941_21_gram278_left_eq : splitChild? row19941Orientation.signs box19941_21_gram278_run0 0 0 3 11 (-104747531865702) false = box19941_21_gram278_left := by decide +kernel

private def box19941_21_gram278_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram278_run0 0 0 3 11 (-104747531865702) true).map Grid.toRows)
private def box19941_21_gram278_right : Option (Grid 12) := box19941_21_gram278_rightRows.map Grid.ofRows
private theorem box19941_21_gram278_right_eq : splitChild? row19941Orientation.signs box19941_21_gram278_run0 0 0 3 11 (-104747531865702) true = box19941_21_gram278_right := by decide +kernel

private def box19941_21_gram279_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram278_left.bind (run row19941Orientation.signs 32 0x80949062927197617261618061b460b49174b654817380736052653250b186919761403184b064b06120637575b461b460b4917487b381b3b073807372536052653263b150b19781b671b341612074ba43bab6a786a760b4918487b381b370b3b073b671b73164b0))).map Grid.toRows)
private def box19941_21_gram279_run0 : Option (Grid 12) := box19941_21_gram279_run0Rows.map Grid.ofRows
private theorem box19941_21_gram279_run0_eq : (box19941_21_gram278_left.bind (run row19941Orientation.signs 32 0x80949062927197617261618061b460b49174b654817380736052653250b186919761403184b064b06120637575b461b460b4917487b381b3b073807372536052653263b150b19781b671b341612074ba43bab6a786a760b4918487b381b370b3b073b671b73164b0)) = box19941_21_gram279_run0 := by decide +kernel

private def box19941_21_gram279_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram279_run0.bind (run row19941Orientation.signs 20 0x80949062927197617261618061b460b49174b654817380736052653250b186919761403184b064b0))).map Grid.toRows)
private def box19941_21_gram279_run32 : Option (Grid 12) := box19941_21_gram279_run32Rows.map Grid.ofRows
private theorem box19941_21_gram279_run32_eq : (box19941_21_gram279_run0.bind (run row19941Orientation.signs 20 0x80949062927197617261618061b460b49174b654817380736052653250b186919761403184b064b0)) = box19941_21_gram279_run32 := by decide +kernel

private theorem box19941_21_gram279_run : box19941_21_gram278_left.bind (run row19941Orientation.signs 52 0x80949062927197617261618061b460b49174b654817380736052653250b186919761403184b064b06120637575b461b460b4917487b381b3b073807372536052653263b150b19781b671b341612074ba43bab6a786a760b4918487b381b370b3b073b671b73164b0) = box19941_21_gram279_run32 :=
  run_from_eq row19941Orientation.signs 32 20 0x80949062927197617261618061b460b49174b654817380736052653250b186919761403184b064b06120637575b461b460b4917487b381b3b073807372536052653263b150b19781b671b341612074ba43bab6a786a760b4918487b381b370b3b073b671b73164b0 box19941_21_gram279_run0_eq (box19941_21_gram279_run32_eq)

def box19941_21_gram279 : Tree 12 := .close 52 0x80949062927197617261618061b460b49174b654817380736052653250b186919761403184b064b06120637575b461b460b4917487b381b3b073807372536052653263b150b19781b671b341612074ba43bab6a786a760b4918487b381b370b3b073b671b73164b0
private theorem box19941_21_gram279_checked : box19941_21_gram279.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram278_left = true :=
  Tree.checkToFrom_close_eq box19941_21_gram279_run (by decide +kernel)

private def box19941_21_gram280_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram278_right.bind (run row19941Orientation.signs 25 0xa36263b0a2b3b2535362b632b671b25163206120321021b5b754b25353626052603250b12130321074ba21b575b4b073b253))).map Grid.toRows)
private def box19941_21_gram280_run0 : Option (Grid 12) := box19941_21_gram280_run0Rows.map Grid.ofRows
private theorem box19941_21_gram280_run0_eq : (box19941_21_gram278_right.bind (run row19941Orientation.signs 25 0xa36263b0a2b3b2535362b632b671b25163206120321021b5b754b25353626052603250b12130321074ba21b575b4b073b253)) = box19941_21_gram280_run0 := by decide +kernel

private theorem box19941_21_gram280_run : box19941_21_gram278_right.bind (run row19941Orientation.signs 25 0xa36263b0a2b3b2535362b632b671b25163206120321021b5b754b25353626052603250b12130321074ba21b575b4b073b253) = box19941_21_gram280_run0 :=
  box19941_21_gram280_run0_eq

def box19941_21_gram280 : Tree 12 := .close 25 0xa36263b0a2b3b2535362b632b671b25163206120321021b5b754b25353626052603250b12130321074ba21b575b4b073b253
private theorem box19941_21_gram280_checked : box19941_21_gram280.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram278_right = true :=
  Tree.checkToFrom_close_eq box19941_21_gram280_run (by decide +kernel)

def box19941_21_gram278 : Tree 12 := .split 20 0xa63263206120b6a7a653a253605250b1a34184b0b07343517031403143ba71baa5b4a1b470b454b1 3 11 (-104747531865702) box19941_21_gram279 box19941_21_gram280
private theorem box19941_21_gram278_checked : box19941_21_gram278.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram274_right = true :=
  Tree.checkToFrom_split_eq box19941_21_gram278_run box19941_21_gram278_left_eq box19941_21_gram278_right_eq box19941_21_gram279_checked box19941_21_gram280_checked

def box19941_21_gram274 : Tree 12 := .split 14 0x65326320605265326320605250b1b07370b4b07370b474bab051b731 4 11 (59244553927812) box19941_21_gram275 box19941_21_gram278
private theorem box19941_21_gram274_checked : box19941_21_gram274.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram273_left = true :=
  Tree.checkToFrom_split_eq box19941_21_gram274_run box19941_21_gram274_left_eq box19941_21_gram274_right_eq box19941_21_gram275_checked box19941_21_gram278_checked

private def box19941_21_gram281_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram273_right.bind (run row19941Orientation.signs 20 0xb6a7a65360526532632060524351a051a3415041403143baa5b4a1b470b4745354b1b051b341b731))).map Grid.toRows)
private def box19941_21_gram281_run0 : Option (Grid 12) := box19941_21_gram281_run0Rows.map Grid.ofRows
private theorem box19941_21_gram281_run0_eq : (box19941_21_gram273_right.bind (run row19941Orientation.signs 20 0xb6a7a65360526532632060524351a051a3415041403143baa5b4a1b470b4745354b1b051b341b731)) = box19941_21_gram281_run0 := by decide +kernel

private theorem box19941_21_gram281_run : box19941_21_gram273_right.bind (run row19941Orientation.signs 20 0xb6a7a65360526532632060524351a051a3415041403143baa5b4a1b470b4745354b1b051b341b731) = box19941_21_gram281_run0 :=
  box19941_21_gram281_run0_eq

private def box19941_21_gram281_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram281_run0 0 0 4 11 (59244553927812) false).map Grid.toRows)
private def box19941_21_gram281_left : Option (Grid 12) := box19941_21_gram281_leftRows.map Grid.ofRows
private theorem box19941_21_gram281_left_eq : splitChild? row19941Orientation.signs box19941_21_gram281_run0 0 0 4 11 (59244553927812) false = box19941_21_gram281_left := by decide +kernel

private def box19941_21_gram281_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram281_run0 0 0 4 11 (59244553927812) true).map Grid.toRows)
private def box19941_21_gram281_right : Option (Grid 12) := box19941_21_gram281_rightRows.map Grid.ofRows
private theorem box19941_21_gram281_right_eq : splitChild? row19941Orientation.signs box19941_21_gram281_run0 0 0 4 11 (59244553927812) true = box19941_21_gram281_right := by decide +kernel

private def box19941_21_gram282_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram281_left.bind (run row19941Orientation.signs 32 0xa36263b0b62063203210b6a760b4b253a253215360526532b341a3415341b0415041a5314031a630632043baa5b4a1b4a0b460b4a0b3605254b143b150b140b1b671b341b04164b06120))).map Grid.toRows)
private def box19941_21_gram282_run0 : Option (Grid 12) := box19941_21_gram282_run0Rows.map Grid.ofRows
private theorem box19941_21_gram282_run0_eq : (box19941_21_gram281_left.bind (run row19941Orientation.signs 32 0xa36263b0b62063203210b6a760b4b253a253215360526532b341a3415341b0415041a5314031a630632043baa5b4a1b4a0b460b4a0b3605254b143b150b140b1b671b341b04164b06120)) = box19941_21_gram282_run0 := by decide +kernel

private def box19941_21_gram282_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram282_run0.bind (run row19941Orientation.signs 5 0xa36263b0b62063203210))).map Grid.toRows)
private def box19941_21_gram282_run32 : Option (Grid 12) := box19941_21_gram282_run32Rows.map Grid.ofRows
private theorem box19941_21_gram282_run32_eq : (box19941_21_gram282_run0.bind (run row19941Orientation.signs 5 0xa36263b0b62063203210)) = box19941_21_gram282_run32 := by decide +kernel

private theorem box19941_21_gram282_run : box19941_21_gram281_left.bind (run row19941Orientation.signs 37 0xa36263b0b62063203210b6a760b4b253a253215360526532b341a3415341b0415041a5314031a630632043baa5b4a1b4a0b460b4a0b3605254b143b150b140b1b671b341b04164b06120) = box19941_21_gram282_run32 :=
  run_from_eq row19941Orientation.signs 32 5 0xa36263b0b62063203210b6a760b4b253a253215360526532b341a3415341b0415041a5314031a630632043baa5b4a1b4a0b460b4a0b3605254b143b150b140b1b671b341b04164b06120 box19941_21_gram282_run0_eq (box19941_21_gram282_run32_eq)

def box19941_21_gram282 : Tree 12 := .close 37 0xa36263b0b62063203210b6a760b4b253a253215360526532b341a3415341b0415041a5314031a630632043baa5b4a1b4a0b460b4a0b3605254b143b150b140b1b671b341b04164b06120
private theorem box19941_21_gram282_checked : box19941_21_gram282.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram281_left = true :=
  Tree.checkToFrom_close_eq box19941_21_gram282_run (by decide +kernel)

private def box19941_21_gram283_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram281_right.bind (run row19941Orientation.signs 32 0xa073a043a36263b0b6303210637560b4a2532153605265326381b671a3415341b041504140316120321043bab6a775b460b481b3a65321536052b6714351b341a3415341b0415041403164b0612074ba43baa5b4a1b454b1b341))).map Grid.toRows)
private def box19941_21_gram283_run0 : Option (Grid 12) := box19941_21_gram283_run0Rows.map Grid.ofRows
private theorem box19941_21_gram283_run0_eq : (box19941_21_gram281_right.bind (run row19941Orientation.signs 32 0xa073a043a36263b0b6303210637560b4a2532153605265326381b671a3415341b041504140316120321043bab6a775b460b481b3a65321536052b6714351b341a3415341b0415041403164b0612074ba43baa5b4a1b454b1b341)) = box19941_21_gram283_run0 := by decide +kernel

private def box19941_21_gram283_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram283_run0.bind (run row19941Orientation.signs 13 0xa073a043a36263b0b6303210637560b4a2532153605265326381))).map Grid.toRows)
private def box19941_21_gram283_run32 : Option (Grid 12) := box19941_21_gram283_run32Rows.map Grid.ofRows
private theorem box19941_21_gram283_run32_eq : (box19941_21_gram283_run0.bind (run row19941Orientation.signs 13 0xa073a043a36263b0b6303210637560b4a2532153605265326381)) = box19941_21_gram283_run32 := by decide +kernel

private theorem box19941_21_gram283_run : box19941_21_gram281_right.bind (run row19941Orientation.signs 45 0xa073a043a36263b0b6303210637560b4a2532153605265326381b671a3415341b041504140316120321043bab6a775b460b481b3a65321536052b6714351b341a3415341b0415041403164b0612074ba43baa5b4a1b454b1b341) = box19941_21_gram283_run32 :=
  run_from_eq row19941Orientation.signs 32 13 0xa073a043a36263b0b6303210637560b4a2532153605265326381b671a3415341b041504140316120321043bab6a775b460b481b3a65321536052b6714351b341a3415341b0415041403164b0612074ba43baa5b4a1b454b1b341 box19941_21_gram283_run0_eq (box19941_21_gram283_run32_eq)

def box19941_21_gram283 : Tree 12 := .close 45 0xa073a043a36263b0b6303210637560b4a2532153605265326381b671a3415341b041504140316120321043bab6a775b460b481b3a65321536052b6714351b341a3415341b0415041403164b0612074ba43baa5b4a1b454b1b341
private theorem box19941_21_gram283_checked : box19941_21_gram283.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram281_right = true :=
  Tree.checkToFrom_close_eq box19941_21_gram283_run (by decide +kernel)

def box19941_21_gram281 : Tree 12 := .split 20 0xb6a7a65360526532632060524351a051a3415041403143baa5b4a1b470b4745354b1b051b341b731 4 11 (59244553927812) box19941_21_gram282 box19941_21_gram283
private theorem box19941_21_gram281_checked : box19941_21_gram281.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram273_right = true :=
  Tree.checkToFrom_split_eq box19941_21_gram281_run box19941_21_gram281_left_eq box19941_21_gram281_right_eq box19941_21_gram282_checked box19941_21_gram283_checked

def box19941_21_gram273 : Tree 12 := .split 2 0xa2b5a5b4 1 11 (104969822908416) box19941_21_gram274 box19941_21_gram281
private theorem box19941_21_gram273_checked : box19941_21_gram273.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram269_right = true :=
  Tree.checkToFrom_split_eq box19941_21_gram273_run box19941_21_gram273_left_eq box19941_21_gram273_right_eq box19941_21_gram274_checked box19941_21_gram281_checked

def box19941_21_gram269 : Tree 12 := .split 0 0x0 4 11 (47813236682661) box19941_21_gram270 box19941_21_gram273
private theorem box19941_21_gram269_checked : box19941_21_gram269.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram268_left = true :=
  Tree.checkToFrom_split_eq box19941_21_gram269_run box19941_21_gram269_left_eq box19941_21_gram269_right_eq box19941_21_gram270_checked box19941_21_gram273_checked

private def box19941_21_gram284_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram268_right.bind (run row19941Orientation.signs 32 0x53626320321065a7a5b3a653215353626052753121306320321075ba21b5b754a5b3b2535362a532502174302130321021b5a2b3b253536265327081213063203210a2b521b581b3b253))).map Grid.toRows)
private def box19941_21_gram284_run0 : Option (Grid 12) := box19941_21_gram284_run0Rows.map Grid.ofRows
private theorem box19941_21_gram284_run0_eq : (box19941_21_gram268_right.bind (run row19941Orientation.signs 32 0x53626320321065a7a5b3a653215353626052753121306320321075ba21b5b754a5b3b2535362a532502174302130321021b5a2b3b253536265327081213063203210a2b521b581b3b253)) = box19941_21_gram284_run0 := by decide +kernel

private def box19941_21_gram284_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram284_run0.bind (run row19941Orientation.signs 5 0x53626320321065a7a5b3))).map Grid.toRows)
private def box19941_21_gram284_run32 : Option (Grid 12) := box19941_21_gram284_run32Rows.map Grid.ofRows
private theorem box19941_21_gram284_run32_eq : (box19941_21_gram284_run0.bind (run row19941Orientation.signs 5 0x53626320321065a7a5b3)) = box19941_21_gram284_run32 := by decide +kernel

private theorem box19941_21_gram284_run : box19941_21_gram268_right.bind (run row19941Orientation.signs 37 0x53626320321065a7a5b3a653215353626052753121306320321075ba21b5b754a5b3b2535362a532502174302130321021b5a2b3b253536265327081213063203210a2b521b581b3b253) = box19941_21_gram284_run32 :=
  run_from_eq row19941Orientation.signs 32 5 0x53626320321065a7a5b3a653215353626052753121306320321075ba21b5b754a5b3b2535362a532502174302130321021b5a2b3b253536265327081213063203210a2b521b581b3b253 box19941_21_gram284_run0_eq (box19941_21_gram284_run32_eq)

def box19941_21_gram284 : Tree 12 := .close 37 0x53626320321065a7a5b3a653215353626052753121306320321075ba21b5b754a5b3b2535362a532502174302130321021b5a2b3b253536265327081213063203210a2b521b581b3b253
private theorem box19941_21_gram284_checked : box19941_21_gram284.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram268_right = true :=
  Tree.checkToFrom_close_eq box19941_21_gram284_run (by decide +kernel)

def box19941_21_gram268 : Tree 12 := .split 7 0xa3414351a5b4a1b454b1b251b051 3 11 (-93538505663266) box19941_21_gram269 box19941_21_gram284
theorem box19941_21_gram268_checked : box19941_21_gram268.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram242_right = true :=
  Tree.checkToFrom_split_eq box19941_21_gram268_run box19941_21_gram268_left_eq box19941_21_gram268_right_eq box19941_21_gram269_checked box19941_21_gram284_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
