module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27719Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27719Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27719 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27719_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27719Pattern row27719Cuts (204896190859312, 205265626766245)))).map Grid.toRows)
private def box27719_3_start : Option (Grid 12) := box27719_3_startRows.map Grid.ofRows
private theorem box27719_3_start_eq : (some (angleStart row27719Pattern row27719Cuts (204896190859312, 205265626766245))) = box27719_3_start := by decide +kernel

private def box27719_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_3_start.bind (run row27719Orientation.signs 10 0x21303210213032102130321052b663a5a953b041))).map Grid.toRows)
private def box27719_3_gram0_run0 : Option (Grid 12) := box27719_3_gram0_run0Rows.map Grid.ofRows
private theorem box27719_3_gram0_run0_eq : (box27719_3_start.bind (run row27719Orientation.signs 10 0x21303210213032102130321052b663a5a953b041)) = box27719_3_gram0_run0 := by decide +kernel

private theorem box27719_3_gram0_run : box27719_3_start.bind (run row27719Orientation.signs 10 0x21303210213032102130321052b663a5a953b041) = box27719_3_gram0_run0 :=
  box27719_3_gram0_run0_eq

private def box27719_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_3_gram0_run0 0 0 0 6 (111046945961443) false).map Grid.toRows)
private def box27719_3_gram0_left : Option (Grid 12) := box27719_3_gram0_leftRows.map Grid.ofRows
private theorem box27719_3_gram0_left_eq : splitChild? row27719Orientation.signs box27719_3_gram0_run0 0 0 0 6 (111046945961443) false = box27719_3_gram0_left := by decide +kernel

private def box27719_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_3_gram0_run0 0 0 0 6 (111046945961443) true).map Grid.toRows)
private def box27719_3_gram0_right : Option (Grid 12) := box27719_3_gram0_rightRows.map Grid.ofRows
private theorem box27719_3_gram0_right_eq : splitChild? row27719Orientation.signs box27719_3_gram0_run0 0 0 0 6 (111046945961443) true = box27719_3_gram0_right := by decide +kernel

private theorem box27719_3_gram1_run : box27719_3_gram0_left.bind (run row27719Orientation.signs 0 0x0) = box27719_3_gram0_left :=
  run_from_zero row27719Orientation.signs 0 box27719_3_gram0_left

private def box27719_3_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_3_gram0_left 0 0 1 6 (113378073571005) false).map Grid.toRows)
private def box27719_3_gram1_left : Option (Grid 12) := box27719_3_gram1_leftRows.map Grid.ofRows
private theorem box27719_3_gram1_left_eq : splitChild? row27719Orientation.signs box27719_3_gram0_left 0 0 1 6 (113378073571005) false = box27719_3_gram1_left := by decide +kernel

private def box27719_3_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_3_gram0_left 0 0 1 6 (113378073571005) true).map Grid.toRows)
private def box27719_3_gram1_right : Option (Grid 12) := box27719_3_gram1_rightRows.map Grid.ofRows
private theorem box27719_3_gram1_right_eq : splitChild? row27719Orientation.signs box27719_3_gram0_left 0 0 1 6 (113378073571005) true = box27719_3_gram1_right := by decide +kernel

private def box27719_3_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_3_gram1_left.bind (run row27719Orientation.signs 3 0x608380616310))).map Grid.toRows)
private def box27719_3_gram2_run0 : Option (Grid 12) := box27719_3_gram2_run0Rows.map Grid.ofRows
private theorem box27719_3_gram2_run0_eq : (box27719_3_gram1_left.bind (run row27719Orientation.signs 3 0x608380616310)) = box27719_3_gram2_run0 := by decide +kernel

private theorem box27719_3_gram2_run : box27719_3_gram1_left.bind (run row27719Orientation.signs 3 0x608380616310) = box27719_3_gram2_run0 :=
  box27719_3_gram2_run0_eq

private def box27719_3_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_3_gram2_run0 0 0 1 6 (67434296973385) false).map Grid.toRows)
private def box27719_3_gram2_left : Option (Grid 12) := box27719_3_gram2_leftRows.map Grid.ofRows
private theorem box27719_3_gram2_left_eq : splitChild? row27719Orientation.signs box27719_3_gram2_run0 0 0 1 6 (67434296973385) false = box27719_3_gram2_left := by decide +kernel

private def box27719_3_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_3_gram2_run0 0 0 1 6 (67434296973385) true).map Grid.toRows)
private def box27719_3_gram2_right : Option (Grid 12) := box27719_3_gram2_rightRows.map Grid.ofRows
private theorem box27719_3_gram2_right_eq : splitChild? row27719Orientation.signs box27719_3_gram2_run0 0 0 1 6 (67434296973385) true = box27719_3_gram2_right := by decide +kernel

private def box27719_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_3_gram2_left.bind (run row27719Orientation.signs 11 0x63b9b3a8b3a596a3a983a386a9b5ba65a653ba616310))).map Grid.toRows)
private def box27719_3_gram3_run0 : Option (Grid 12) := box27719_3_gram3_run0Rows.map Grid.ofRows
private theorem box27719_3_gram3_run0_eq : (box27719_3_gram2_left.bind (run row27719Orientation.signs 11 0x63b9b3a8b3a596a3a983a386a9b5ba65a653ba616310)) = box27719_3_gram3_run0 := by decide +kernel

private theorem box27719_3_gram3_run : box27719_3_gram2_left.bind (run row27719Orientation.signs 11 0x63b9b3a8b3a596a3a983a386a9b5ba65a653ba616310) = box27719_3_gram3_run0 :=
  box27719_3_gram3_run0_eq

def box27719_3_gram3 : Tree 12 := .close 11 0x63b9b3a8b3a596a3a983a386a9b5ba65a653ba616310
private theorem box27719_3_gram3_checked : box27719_3_gram3.checkToFrom row27719Orientation.signs (fun _ => false) box27719_3_gram2_left = true :=
  Tree.checkToFrom_close_eq box27719_3_gram3_run (by decide +kernel)

private def box27719_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_3_gram2_right.bind (run row27719Orientation.signs 20 0x81b6863063b9b3a8b3a5ba656083a65386b1ba6196506310a386b165a1656083a653806150616310))).map Grid.toRows)
private def box27719_3_gram4_run0 : Option (Grid 12) := box27719_3_gram4_run0Rows.map Grid.ofRows
private theorem box27719_3_gram4_run0_eq : (box27719_3_gram2_right.bind (run row27719Orientation.signs 20 0x81b6863063b9b3a8b3a5ba656083a65386b1ba6196506310a386b165a1656083a653806150616310)) = box27719_3_gram4_run0 := by decide +kernel

private theorem box27719_3_gram4_run : box27719_3_gram2_right.bind (run row27719Orientation.signs 20 0x81b6863063b9b3a8b3a5ba656083a65386b1ba6196506310a386b165a1656083a653806150616310) = box27719_3_gram4_run0 :=
  box27719_3_gram4_run0_eq

def box27719_3_gram4 : Tree 12 := .close 20 0x81b6863063b9b3a8b3a5ba656083a65386b1ba6196506310a386b165a1656083a653806150616310
private theorem box27719_3_gram4_checked : box27719_3_gram4.checkToFrom row27719Orientation.signs (fun _ => false) box27719_3_gram2_right = true :=
  Tree.checkToFrom_close_eq box27719_3_gram4_run (by decide +kernel)

def box27719_3_gram2 : Tree 12 := .split 3 0x608380616310 1 6 (67434296973385) box27719_3_gram3 box27719_3_gram4
private theorem box27719_3_gram2_checked : box27719_3_gram2.checkToFrom row27719Orientation.signs (fun _ => false) box27719_3_gram1_left = true :=
  Tree.checkToFrom_split_eq box27719_3_gram2_run box27719_3_gram2_left_eq box27719_3_gram2_right_eq box27719_3_gram3_checked box27719_3_gram4_checked

private def box27719_3_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_3_gram1_right.bind (run row27719Orientation.signs 32 0xb294b264925364b142b1b261b4215321b490b240213064206120321042a752b6a486b165b06521b4b0836083a263526384b164b142b180b140b1b261b321b4902160b2402130632061206410321063b942a7a486b165b0836083a26384b164b16451b321b4905490216096502130632061206410321084b9a386b165b065b083608340b16381b2615061b321b4902160213063206120b2103210b165b0656083638180615061602121306320612032109230213032102160))).map Grid.toRows)
private def box27719_3_gram5_run0 : Option (Grid 12) := box27719_3_gram5_run0Rows.map Grid.ofRows
private theorem box27719_3_gram5_run0_eq : (box27719_3_gram1_right.bind (run row27719Orientation.signs 32 0xb294b264925364b142b1b261b4215321b490b240213064206120321042a752b6a486b165b06521b4b0836083a263526384b164b142b180b140b1b261b321b4902160b2402130632061206410321063b942a7a486b165b0836083a26384b164b16451b321b4905490216096502130632061206410321084b9a386b165b065b083608340b16381b2615061b321b4902160213063206120b2103210b165b0656083638180615061602121306320612032109230213032102160)) = box27719_3_gram5_run0 := by decide +kernel

private def box27719_3_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_3_gram5_run0.bind (run row27719Orientation.signs 32 0xb294b264925364b142b1b261b4215321b490b240213064206120321042a752b6a486b165b06521b4b0836083a263526384b164b142b180b140b1b261b321b4902160b2402130632061206410321063b942a7a486b165b0836083a26384b164b16451b321b4905490216096502130632061206410321084b9))).map Grid.toRows)
private def box27719_3_gram5_run32 : Option (Grid 12) := box27719_3_gram5_run32Rows.map Grid.ofRows
private theorem box27719_3_gram5_run32_eq : (box27719_3_gram5_run0.bind (run row27719Orientation.signs 32 0xb294b264925364b142b1b261b4215321b490b240213064206120321042a752b6a486b165b06521b4b0836083a263526384b164b142b180b140b1b261b321b4902160b2402130632061206410321063b942a7a486b165b0836083a26384b164b16451b321b4905490216096502130632061206410321084b9)) = box27719_3_gram5_run32 := by decide +kernel

private def box27719_3_gram5_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_3_gram5_run32.bind (run row27719Orientation.signs 28 0xb294b264925364b142b1b261b4215321b490b240213064206120321042a752b6a486b165b06521b4b0836083a263526384b164b142b180b1))).map Grid.toRows)
private def box27719_3_gram5_run64 : Option (Grid 12) := box27719_3_gram5_run64Rows.map Grid.ofRows
private theorem box27719_3_gram5_run64_eq : (box27719_3_gram5_run32.bind (run row27719Orientation.signs 28 0xb294b264925364b142b1b261b4215321b490b240213064206120321042a752b6a486b165b06521b4b0836083a263526384b164b142b180b1)) = box27719_3_gram5_run64 := by decide +kernel

private theorem box27719_3_gram5_run : box27719_3_gram1_right.bind (run row27719Orientation.signs 92 0xb294b264925364b142b1b261b4215321b490b240213064206120321042a752b6a486b165b06521b4b0836083a263526384b164b142b180b140b1b261b321b4902160b2402130632061206410321063b942a7a486b165b0836083a26384b164b16451b321b4905490216096502130632061206410321084b9a386b165b065b083608340b16381b2615061b321b4902160213063206120b2103210b165b0656083638180615061602121306320612032109230213032102160) = box27719_3_gram5_run64 :=
  run_from_eq row27719Orientation.signs 32 60 0xb294b264925364b142b1b261b4215321b490b240213064206120321042a752b6a486b165b06521b4b0836083a263526384b164b142b180b140b1b261b321b4902160b2402130632061206410321063b942a7a486b165b0836083a26384b164b16451b321b4905490216096502130632061206410321084b9a386b165b065b083608340b16381b2615061b321b4902160213063206120b2103210b165b0656083638180615061602121306320612032109230213032102160 box27719_3_gram5_run0_eq (run_from_eq row27719Orientation.signs 32 28 0xb294b264925364b142b1b261b4215321b490b240213064206120321042a752b6a486b165b06521b4b0836083a263526384b164b142b180b140b1b261b321b4902160b2402130632061206410321063b942a7a486b165b0836083a26384b164b16451b321b4905490216096502130632061206410321084b9 box27719_3_gram5_run32_eq (box27719_3_gram5_run64_eq))

def box27719_3_gram5 : Tree 12 := .close 92 0xb294b264925364b142b1b261b4215321b490b240213064206120321042a752b6a486b165b06521b4b0836083a263526384b164b142b180b140b1b261b321b4902160b2402130632061206410321063b942a7a486b165b0836083a26384b164b16451b321b4905490216096502130632061206410321084b9a386b165b065b083608340b16381b2615061b321b4902160213063206120b2103210b165b0656083638180615061602121306320612032109230213032102160
private theorem box27719_3_gram5_checked : box27719_3_gram5.checkToFrom row27719Orientation.signs (fun _ => false) box27719_3_gram1_right = true :=
  Tree.checkToFrom_close_eq box27719_3_gram5_run (by decide +kernel)

def box27719_3_gram1 : Tree 12 := .split 0 0x0 1 6 (113378073571005) box27719_3_gram2 box27719_3_gram5
private theorem box27719_3_gram1_checked : box27719_3_gram1.checkToFrom row27719Orientation.signs (fun _ => false) box27719_3_gram0_left = true :=
  Tree.checkToFrom_split_eq box27719_3_gram1_run box27719_3_gram1_left_eq box27719_3_gram1_right_eq box27719_3_gram2_checked box27719_3_gram5_checked

private theorem box27719_3_gram6_run : box27719_3_gram0_right.bind (run row27719Orientation.signs 0 0x0) = box27719_3_gram0_right :=
  run_from_zero row27719Orientation.signs 0 box27719_3_gram0_right

private def box27719_3_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_3_gram0_right 0 0 1 6 (113378073571005) false).map Grid.toRows)
private def box27719_3_gram6_left : Option (Grid 12) := box27719_3_gram6_leftRows.map Grid.ofRows
private theorem box27719_3_gram6_left_eq : splitChild? row27719Orientation.signs box27719_3_gram0_right 0 0 1 6 (113378073571005) false = box27719_3_gram6_left := by decide +kernel

private def box27719_3_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_3_gram0_right 0 0 1 6 (113378073571005) true).map Grid.toRows)
private def box27719_3_gram6_right : Option (Grid 12) := box27719_3_gram6_rightRows.map Grid.ofRows
private theorem box27719_3_gram6_right_eq : splitChild? row27719Orientation.signs box27719_3_gram0_right 0 0 1 6 (113378073571005) true = box27719_3_gram6_right := by decide +kernel

private def box27719_3_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_3_gram6_left.bind (run row27719Orientation.signs 1 0x5061))).map Grid.toRows)
private def box27719_3_gram7_run0 : Option (Grid 12) := box27719_3_gram7_run0Rows.map Grid.ofRows
private theorem box27719_3_gram7_run0_eq : (box27719_3_gram6_left.bind (run row27719Orientation.signs 1 0x5061)) = box27719_3_gram7_run0 := by decide +kernel

private theorem box27719_3_gram7_run : box27719_3_gram6_left.bind (run row27719Orientation.signs 1 0x5061) = box27719_3_gram7_run0 :=
  box27719_3_gram7_run0_eq

private def box27719_3_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_3_gram7_run0 0 0 0 6 (158156286363844) false).map Grid.toRows)
private def box27719_3_gram7_left : Option (Grid 12) := box27719_3_gram7_leftRows.map Grid.ofRows
private theorem box27719_3_gram7_left_eq : splitChild? row27719Orientation.signs box27719_3_gram7_run0 0 0 0 6 (158156286363844) false = box27719_3_gram7_left := by decide +kernel

private def box27719_3_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_3_gram7_run0 0 0 0 6 (158156286363844) true).map Grid.toRows)
private def box27719_3_gram7_right : Option (Grid 12) := box27719_3_gram7_rightRows.map Grid.ofRows
private theorem box27719_3_gram7_right_eq : splitChild? row27719Orientation.signs box27719_3_gram7_run0 0 0 0 6 (158156286363844) true = box27719_3_gram7_right := by decide +kernel

private def box27719_3_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_3_gram7_left.bind (run row27719Orientation.signs 1 0xb065))).map Grid.toRows)
private def box27719_3_gram8_run0 : Option (Grid 12) := box27719_3_gram8_run0Rows.map Grid.ofRows
private theorem box27719_3_gram8_run0_eq : (box27719_3_gram7_left.bind (run row27719Orientation.signs 1 0xb065)) = box27719_3_gram8_run0 := by decide +kernel

private theorem box27719_3_gram8_run : box27719_3_gram7_left.bind (run row27719Orientation.signs 1 0xb065) = box27719_3_gram8_run0 :=
  box27719_3_gram8_run0_eq

private def box27719_3_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_3_gram8_run0 0 0 1 6 (67434296973385) false).map Grid.toRows)
private def box27719_3_gram8_left : Option (Grid 12) := box27719_3_gram8_leftRows.map Grid.ofRows
private theorem box27719_3_gram8_left_eq : splitChild? row27719Orientation.signs box27719_3_gram8_run0 0 0 1 6 (67434296973385) false = box27719_3_gram8_left := by decide +kernel

private def box27719_3_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_3_gram8_run0 0 0 1 6 (67434296973385) true).map Grid.toRows)
private def box27719_3_gram8_right : Option (Grid 12) := box27719_3_gram8_rightRows.map Grid.ofRows
private theorem box27719_3_gram8_right_eq : splitChild? row27719Orientation.signs box27719_3_gram8_run0 0 0 1 6 (67434296973385) true = box27719_3_gram8_right := by decide +kernel

private def box27719_3_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_3_gram8_left.bind (run row27719Orientation.signs 7 0xa983a051a386a165ba6150616310))).map Grid.toRows)
private def box27719_3_gram9_run0 : Option (Grid 12) := box27719_3_gram9_run0Rows.map Grid.ofRows
private theorem box27719_3_gram9_run0_eq : (box27719_3_gram8_left.bind (run row27719Orientation.signs 7 0xa983a051a386a165ba6150616310)) = box27719_3_gram9_run0 := by decide +kernel

private theorem box27719_3_gram9_run : box27719_3_gram8_left.bind (run row27719Orientation.signs 7 0xa983a051a386a165ba6150616310) = box27719_3_gram9_run0 :=
  box27719_3_gram9_run0_eq

private def box27719_3_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_3_gram9_run0 0 0 0 6 (134601616162643) false).map Grid.toRows)
private def box27719_3_gram9_left : Option (Grid 12) := box27719_3_gram9_leftRows.map Grid.ofRows
private theorem box27719_3_gram9_left_eq : splitChild? row27719Orientation.signs box27719_3_gram9_run0 0 0 0 6 (134601616162643) false = box27719_3_gram9_left := by decide +kernel

private def box27719_3_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_3_gram9_run0 0 0 0 6 (134601616162643) true).map Grid.toRows)
private def box27719_3_gram9_right : Option (Grid 12) := box27719_3_gram9_rightRows.map Grid.ofRows
private theorem box27719_3_gram9_right_eq : splitChild? row27719Orientation.signs box27719_3_gram9_run0 0 0 0 6 (134601616162643) true = box27719_3_gram9_right := by decide +kernel

private def box27719_3_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_3_gram9_left.bind (run row27719Orientation.signs 9 0x1063613063b9b3a8b3a5ba65a65396a06310))).map Grid.toRows)
private def box27719_3_gram10_run0 : Option (Grid 12) := box27719_3_gram10_run0Rows.map Grid.ofRows
private theorem box27719_3_gram10_run0_eq : (box27719_3_gram9_left.bind (run row27719Orientation.signs 9 0x1063613063b9b3a8b3a5ba65a65396a06310)) = box27719_3_gram10_run0 := by decide +kernel

private theorem box27719_3_gram10_run : box27719_3_gram9_left.bind (run row27719Orientation.signs 9 0x1063613063b9b3a8b3a5ba65a65396a06310) = box27719_3_gram10_run0 :=
  box27719_3_gram10_run0_eq

def box27719_3_gram10 : Tree 12 := .close 9 0x1063613063b9b3a8b3a5ba65a65396a06310
private theorem box27719_3_gram10_checked : box27719_3_gram10.checkToFrom row27719Orientation.signs (fun _ => false) box27719_3_gram9_left = true :=
  Tree.checkToFrom_close_eq box27719_3_gram10_run (by decide +kernel)

private def box27719_3_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_3_gram9_right.bind (run row27719Orientation.signs 22 0xb42042a7a490a953a9b0a3b8a2b5a983b321b4903210b3a852b6a386ba65a653b062b2615261b06121606310))).map Grid.toRows)
private def box27719_3_gram11_run0 : Option (Grid 12) := box27719_3_gram11_run0Rows.map Grid.ofRows
private theorem box27719_3_gram11_run0_eq : (box27719_3_gram9_right.bind (run row27719Orientation.signs 22 0xb42042a7a490a953a9b0a3b8a2b5a983b321b4903210b3a852b6a386ba65a653b062b2615261b06121606310)) = box27719_3_gram11_run0 := by decide +kernel

private theorem box27719_3_gram11_run : box27719_3_gram9_right.bind (run row27719Orientation.signs 22 0xb42042a7a490a953a9b0a3b8a2b5a983b321b4903210b3a852b6a386ba65a653b062b2615261b06121606310) = box27719_3_gram11_run0 :=
  box27719_3_gram11_run0_eq

def box27719_3_gram11 : Tree 12 := .close 22 0xb42042a7a490a953a9b0a3b8a2b5a983b321b4903210b3a852b6a386ba65a653b062b2615261b06121606310
private theorem box27719_3_gram11_checked : box27719_3_gram11.checkToFrom row27719Orientation.signs (fun _ => false) box27719_3_gram9_right = true :=
  Tree.checkToFrom_close_eq box27719_3_gram11_run (by decide +kernel)

def box27719_3_gram9 : Tree 12 := .split 7 0xa983a051a386a165ba6150616310 0 6 (134601616162643) box27719_3_gram10 box27719_3_gram11
private theorem box27719_3_gram9_checked : box27719_3_gram9.checkToFrom row27719Orientation.signs (fun _ => false) box27719_3_gram8_left = true :=
  Tree.checkToFrom_split_eq box27719_3_gram9_run box27719_3_gram9_left_eq box27719_3_gram9_right_eq box27719_3_gram10_checked box27719_3_gram11_checked

private def box27719_3_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_3_gram8_right.bind (run row27719Orientation.signs 8 0x645184b954b1b4905490b165b0615061))).map Grid.toRows)
private def box27719_3_gram12_run0 : Option (Grid 12) := box27719_3_gram12_run0Rows.map Grid.ofRows
private theorem box27719_3_gram12_run0_eq : (box27719_3_gram8_right.bind (run row27719Orientation.signs 8 0x645184b954b1b4905490b165b0615061)) = box27719_3_gram12_run0 := by decide +kernel

private theorem box27719_3_gram12_run : box27719_3_gram8_right.bind (run row27719Orientation.signs 8 0x645184b954b1b4905490b165b0615061) = box27719_3_gram12_run0 :=
  box27719_3_gram12_run0_eq

private def box27719_3_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_3_gram12_run0 0 0 0 6 (134601616162643) false).map Grid.toRows)
private def box27719_3_gram12_left : Option (Grid 12) := box27719_3_gram12_leftRows.map Grid.ofRows
private theorem box27719_3_gram12_left_eq : splitChild? row27719Orientation.signs box27719_3_gram12_run0 0 0 0 6 (134601616162643) false = box27719_3_gram12_left := by decide +kernel

private def box27719_3_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_3_gram12_run0 0 0 0 6 (134601616162643) true).map Grid.toRows)
private def box27719_3_gram12_right : Option (Grid 12) := box27719_3_gram12_rightRows.map Grid.ofRows
private theorem box27719_3_gram12_right_eq : splitChild? row27719Orientation.signs box27719_3_gram12_run0 0 0 0 6 (134601616162643) true = box27719_3_gram12_right := by decide +kernel

private def box27719_3_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_3_gram12_left.bind (run row27719Orientation.signs 17 0x63b9b3a8ba63b361613063b9a3b8b3a8ba6596a3a983ba61a386b365a165a6536310))).map Grid.toRows)
private def box27719_3_gram13_run0 : Option (Grid 12) := box27719_3_gram13_run0Rows.map Grid.ofRows
private theorem box27719_3_gram13_run0_eq : (box27719_3_gram12_left.bind (run row27719Orientation.signs 17 0x63b9b3a8ba63b361613063b9a3b8b3a8ba6596a3a983ba61a386b365a165a6536310)) = box27719_3_gram13_run0 := by decide +kernel

private theorem box27719_3_gram13_run : box27719_3_gram12_left.bind (run row27719Orientation.signs 17 0x63b9b3a8ba63b361613063b9a3b8b3a8ba6596a3a983ba61a386b365a165a6536310) = box27719_3_gram13_run0 :=
  box27719_3_gram13_run0_eq

def box27719_3_gram13 : Tree 12 := .close 17 0x63b9b3a8ba63b361613063b9a3b8b3a8ba6596a3a983ba61a386b365a165a6536310
private theorem box27719_3_gram13_checked : box27719_3_gram13.checkToFrom row27719Orientation.signs (fun _ => false) box27719_3_gram12_left = true :=
  Tree.checkToFrom_close_eq box27719_3_gram13_run (by decide +kernel)

private def box27719_3_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_3_gram12_right.bind (run row27719Orientation.signs 6 0x84b164b1b490a386b0616310))).map Grid.toRows)
private def box27719_3_gram14_run0 : Option (Grid 12) := box27719_3_gram14_run0Rows.map Grid.ofRows
private theorem box27719_3_gram14_run0_eq : (box27719_3_gram12_right.bind (run row27719Orientation.signs 6 0x84b164b1b490a386b0616310)) = box27719_3_gram14_run0 := by decide +kernel

private theorem box27719_3_gram14_run : box27719_3_gram12_right.bind (run row27719Orientation.signs 6 0x84b164b1b490a386b0616310) = box27719_3_gram14_run0 :=
  box27719_3_gram14_run0_eq

private def box27719_3_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_3_gram14_run0 0 0 1 6 (90406185272195) false).map Grid.toRows)
private def box27719_3_gram14_left : Option (Grid 12) := box27719_3_gram14_leftRows.map Grid.ofRows
private theorem box27719_3_gram14_left_eq : splitChild? row27719Orientation.signs box27719_3_gram14_run0 0 0 1 6 (90406185272195) false = box27719_3_gram14_left := by decide +kernel

private def box27719_3_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_3_gram14_run0 0 0 1 6 (90406185272195) true).map Grid.toRows)
private def box27719_3_gram14_right : Option (Grid 12) := box27719_3_gram14_rightRows.map Grid.ofRows
private theorem box27719_3_gram14_right_eq : splitChild? row27719Orientation.signs box27719_3_gram14_run0 0 0 1 6 (90406185272195) true = box27719_3_gram14_right := by decide +kernel

private def box27719_3_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_3_gram14_left.bind (run row27719Orientation.signs 17 0xb421b42042a7a486a2b5ba65b1655263a65386b164b16481ba61b261526121606310))).map Grid.toRows)
private def box27719_3_gram15_run0 : Option (Grid 12) := box27719_3_gram15_run0Rows.map Grid.ofRows
private theorem box27719_3_gram15_run0_eq : (box27719_3_gram14_left.bind (run row27719Orientation.signs 17 0xb421b42042a7a486a2b5ba65b1655263a65386b164b16481ba61b261526121606310)) = box27719_3_gram15_run0 := by decide +kernel

private theorem box27719_3_gram15_run : box27719_3_gram14_left.bind (run row27719Orientation.signs 17 0xb421b42042a7a486a2b5ba65b1655263a65386b164b16481ba61b261526121606310) = box27719_3_gram15_run0 :=
  box27719_3_gram15_run0_eq

def box27719_3_gram15 : Tree 12 := .close 17 0xb421b42042a7a486a2b5ba65b1655263a65386b164b16481ba61b261526121606310
private theorem box27719_3_gram15_checked : box27719_3_gram15.checkToFrom row27719Orientation.signs (fun _ => false) box27719_3_gram14_left = true :=
  Tree.checkToFrom_close_eq box27719_3_gram15_run (by decide +kernel)

private def box27719_3_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_3_gram14_right.bind (run row27719Orientation.signs 11 0x642042a7a486a25386b142b16481b261526132612160))).map Grid.toRows)
private def box27719_3_gram16_run0 : Option (Grid 12) := box27719_3_gram16_run0Rows.map Grid.ofRows
private theorem box27719_3_gram16_run0_eq : (box27719_3_gram14_right.bind (run row27719Orientation.signs 11 0x642042a7a486a25386b142b16481b261526132612160)) = box27719_3_gram16_run0 := by decide +kernel

private theorem box27719_3_gram16_run : box27719_3_gram14_right.bind (run row27719Orientation.signs 11 0x642042a7a486a25386b142b16481b261526132612160) = box27719_3_gram16_run0 :=
  box27719_3_gram16_run0_eq

def box27719_3_gram16 : Tree 12 := .close 11 0x642042a7a486a25386b142b16481b261526132612160
private theorem box27719_3_gram16_checked : box27719_3_gram16.checkToFrom row27719Orientation.signs (fun _ => false) box27719_3_gram14_right = true :=
  Tree.checkToFrom_close_eq box27719_3_gram16_run (by decide +kernel)

def box27719_3_gram14 : Tree 12 := .split 6 0x84b164b1b490a386b0616310 1 6 (90406185272195) box27719_3_gram15 box27719_3_gram16
private theorem box27719_3_gram14_checked : box27719_3_gram14.checkToFrom row27719Orientation.signs (fun _ => false) box27719_3_gram12_right = true :=
  Tree.checkToFrom_split_eq box27719_3_gram14_run box27719_3_gram14_left_eq box27719_3_gram14_right_eq box27719_3_gram15_checked box27719_3_gram16_checked

def box27719_3_gram12 : Tree 12 := .split 8 0x645184b954b1b4905490b165b0615061 0 6 (134601616162643) box27719_3_gram13 box27719_3_gram14
private theorem box27719_3_gram12_checked : box27719_3_gram12.checkToFrom row27719Orientation.signs (fun _ => false) box27719_3_gram8_right = true :=
  Tree.checkToFrom_split_eq box27719_3_gram12_run box27719_3_gram12_left_eq box27719_3_gram12_right_eq box27719_3_gram13_checked box27719_3_gram14_checked

def box27719_3_gram8 : Tree 12 := .split 1 0xb065 1 6 (67434296973385) box27719_3_gram9 box27719_3_gram12
private theorem box27719_3_gram8_checked : box27719_3_gram8.checkToFrom row27719Orientation.signs (fun _ => false) box27719_3_gram7_left = true :=
  Tree.checkToFrom_split_eq box27719_3_gram8_run box27719_3_gram8_left_eq box27719_3_gram8_right_eq box27719_3_gram9_checked box27719_3_gram12_checked

private theorem box27719_3_gram17_run : box27719_3_gram7_right.bind (run row27719Orientation.signs 0 0x0) = box27719_3_gram7_right :=
  run_from_zero row27719Orientation.signs 0 box27719_3_gram7_right

private def box27719_3_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_3_gram7_right 0 0 1 6 (68815905479039) false).map Grid.toRows)
private def box27719_3_gram17_left : Option (Grid 12) := box27719_3_gram17_leftRows.map Grid.ofRows
private theorem box27719_3_gram17_left_eq : splitChild? row27719Orientation.signs box27719_3_gram7_right 0 0 1 6 (68815905479039) false = box27719_3_gram17_left := by decide +kernel

private def box27719_3_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_3_gram7_right 0 0 1 6 (68815905479039) true).map Grid.toRows)
private def box27719_3_gram17_right : Option (Grid 12) := box27719_3_gram17_rightRows.map Grid.ofRows
private theorem box27719_3_gram17_right_eq : splitChild? row27719Orientation.signs box27719_3_gram7_right 0 0 1 6 (68815905479039) true = box27719_3_gram17_right := by decide +kernel

private def box27719_3_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_3_gram17_left.bind (run row27719Orientation.signs 15 0xb26121b0b065602121b0b261a05121b082b6a186b065b261b06150612160))).map Grid.toRows)
private def box27719_3_gram18_run0 : Option (Grid 12) := box27719_3_gram18_run0Rows.map Grid.ofRows
private theorem box27719_3_gram18_run0_eq : (box27719_3_gram17_left.bind (run row27719Orientation.signs 15 0xb26121b0b065602121b0b261a05121b082b6a186b065b261b06150612160)) = box27719_3_gram18_run0 := by decide +kernel

private theorem box27719_3_gram18_run : box27719_3_gram17_left.bind (run row27719Orientation.signs 15 0xb26121b0b065602121b0b261a05121b082b6a186b065b261b06150612160) = box27719_3_gram18_run0 :=
  box27719_3_gram18_run0_eq

private def box27719_3_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_3_gram18_run0 0 0 1 6 (46534821433056) false).map Grid.toRows)
private def box27719_3_gram18_left : Option (Grid 12) := box27719_3_gram18_leftRows.map Grid.ofRows
private theorem box27719_3_gram18_left_eq : splitChild? row27719Orientation.signs box27719_3_gram18_run0 0 0 1 6 (46534821433056) false = box27719_3_gram18_left := by decide +kernel

private def box27719_3_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_3_gram18_run0 0 0 1 6 (46534821433056) true).map Grid.toRows)
private def box27719_3_gram18_right : Option (Grid 12) := box27719_3_gram18_rightRows.map Grid.ofRows
private theorem box27719_3_gram18_right_eq : splitChild? row27719Orientation.signs box27719_3_gram18_run0 0 0 1 6 (46534821433056) true = box27719_3_gram18_right := by decide +kernel

private def box27719_3_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_3_gram18_left.bind (run row27719Orientation.signs 22 0xb42042a7a2b5ba65b065a653ba6152616021a4b021b0b490531052b6b065a065a653b26150616351602121b0))).map Grid.toRows)
private def box27719_3_gram19_run0 : Option (Grid 12) := box27719_3_gram19_run0Rows.map Grid.ofRows
private theorem box27719_3_gram19_run0_eq : (box27719_3_gram18_left.bind (run row27719Orientation.signs 22 0xb42042a7a2b5ba65b065a653ba6152616021a4b021b0b490531052b6b065a065a653b26150616351602121b0)) = box27719_3_gram19_run0 := by decide +kernel

private theorem box27719_3_gram19_run : box27719_3_gram18_left.bind (run row27719Orientation.signs 22 0xb42042a7a2b5ba65b065a653ba6152616021a4b021b0b490531052b6b065a065a653b26150616351602121b0) = box27719_3_gram19_run0 :=
  box27719_3_gram19_run0_eq

def box27719_3_gram19 : Tree 12 := .close 22 0xb42042a7a2b5ba65b065a653ba6152616021a4b021b0b490531052b6b065a065a653b26150616351602121b0
private theorem box27719_3_gram19_checked : box27719_3_gram19.checkToFrom row27719Orientation.signs (fun _ => false) box27719_3_gram18_left = true :=
  Tree.checkToFrom_close_eq box27719_3_gram19_run (by decide +kernel)

private def box27719_3_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_3_gram18_right.bind (run row27719Orientation.signs 32 0xb24121b0b49042a7a493a283a95343b182b1b321a940321043b9a386a983a47242b1b261b061a251b3216321602121b0b49063103210a386b493a28343b182b1b26152613261b061a051b3216321602121b06310321043b9a386a18686b1b2613261b061b3216321602121b063103210b165b065b261b0615061602121b0))).map Grid.toRows)
private def box27719_3_gram20_run0 : Option (Grid 12) := box27719_3_gram20_run0Rows.map Grid.ofRows
private theorem box27719_3_gram20_run0_eq : (box27719_3_gram18_right.bind (run row27719Orientation.signs 32 0xb24121b0b49042a7a493a283a95343b182b1b321a940321043b9a386a983a47242b1b261b061a251b3216321602121b0b49063103210a386b493a28343b182b1b26152613261b061a051b3216321602121b06310321043b9a386a18686b1b2613261b061b3216321602121b063103210b165b065b261b0615061602121b0)) = box27719_3_gram20_run0 := by decide +kernel

private def box27719_3_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_3_gram20_run0.bind (run row27719Orientation.signs 31 0xb24121b0b49042a7a493a283a95343b182b1b321a940321043b9a386a983a47242b1b261b061a251b3216321602121b0b49063103210a386b493a28343b1))).map Grid.toRows)
private def box27719_3_gram20_run32 : Option (Grid 12) := box27719_3_gram20_run32Rows.map Grid.ofRows
private theorem box27719_3_gram20_run32_eq : (box27719_3_gram20_run0.bind (run row27719Orientation.signs 31 0xb24121b0b49042a7a493a283a95343b182b1b321a940321043b9a386a983a47242b1b261b061a251b3216321602121b0b49063103210a386b493a28343b1)) = box27719_3_gram20_run32 := by decide +kernel

private theorem box27719_3_gram20_run : box27719_3_gram18_right.bind (run row27719Orientation.signs 63 0xb24121b0b49042a7a493a283a95343b182b1b321a940321043b9a386a983a47242b1b261b061a251b3216321602121b0b49063103210a386b493a28343b182b1b26152613261b061a051b3216321602121b06310321043b9a386a18686b1b2613261b061b3216321602121b063103210b165b065b261b0615061602121b0) = box27719_3_gram20_run32 :=
  run_from_eq row27719Orientation.signs 32 31 0xb24121b0b49042a7a493a283a95343b182b1b321a940321043b9a386a983a47242b1b261b061a251b3216321602121b0b49063103210a386b493a28343b182b1b26152613261b061a051b3216321602121b06310321043b9a386a18686b1b2613261b061b3216321602121b063103210b165b065b261b0615061602121b0 box27719_3_gram20_run0_eq (box27719_3_gram20_run32_eq)

def box27719_3_gram20 : Tree 12 := .close 63 0xb24121b0b49042a7a493a283a95343b182b1b321a940321043b9a386a983a47242b1b261b061a251b3216321602121b0b49063103210a386b493a28343b182b1b26152613261b061a051b3216321602121b06310321043b9a386a18686b1b2613261b061b3216321602121b063103210b165b065b261b0615061602121b0
private theorem box27719_3_gram20_checked : box27719_3_gram20.checkToFrom row27719Orientation.signs (fun _ => false) box27719_3_gram18_right = true :=
  Tree.checkToFrom_close_eq box27719_3_gram20_run (by decide +kernel)

def box27719_3_gram18 : Tree 12 := .split 15 0xb26121b0b065602121b0b261a05121b082b6a186b065b261b06150612160 1 6 (46534821433056) box27719_3_gram19 box27719_3_gram20
private theorem box27719_3_gram18_checked : box27719_3_gram18.checkToFrom row27719Orientation.signs (fun _ => false) box27719_3_gram17_left = true :=
  Tree.checkToFrom_split_eq box27719_3_gram18_run box27719_3_gram18_left_eq box27719_3_gram18_right_eq box27719_3_gram19_checked box27719_3_gram20_checked

private def box27719_3_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_3_gram17_right.bind (run row27719Orientation.signs 5 0x86b184b1b165b0655061))).map Grid.toRows)
private def box27719_3_gram21_run0 : Option (Grid 12) := box27719_3_gram21_run0Rows.map Grid.ofRows
private theorem box27719_3_gram21_run0_eq : (box27719_3_gram17_right.bind (run row27719Orientation.signs 5 0x86b184b1b165b0655061)) = box27719_3_gram21_run0 := by decide +kernel

private theorem box27719_3_gram21_run : box27719_3_gram17_right.bind (run row27719Orientation.signs 5 0x86b184b1b165b0655061) = box27719_3_gram21_run0 :=
  box27719_3_gram21_run0_eq

private def box27719_3_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_3_gram21_run0 0 0 0 6 (181710956565044) false).map Grid.toRows)
private def box27719_3_gram21_left : Option (Grid 12) := box27719_3_gram21_leftRows.map Grid.ofRows
private theorem box27719_3_gram21_left_eq : splitChild? row27719Orientation.signs box27719_3_gram21_run0 0 0 0 6 (181710956565044) false = box27719_3_gram21_left := by decide +kernel

private def box27719_3_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_3_gram21_run0 0 0 0 6 (181710956565044) true).map Grid.toRows)
private def box27719_3_gram21_right : Option (Grid 12) := box27719_3_gram21_rightRows.map Grid.ofRows
private theorem box27719_3_gram21_right_eq : splitChild? row27719Orientation.signs box27719_3_gram21_run0 0 0 0 6 (181710956565044) true = box27719_3_gram21_right := by decide +kernel

private def box27719_3_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_3_gram21_left.bind (run row27719Orientation.signs 15 0xa95384b164b1648184b9a9836451b49054903210a386b061506121606310))).map Grid.toRows)
private def box27719_3_gram22_run0 : Option (Grid 12) := box27719_3_gram22_run0Rows.map Grid.ofRows
private theorem box27719_3_gram22_run0_eq : (box27719_3_gram21_left.bind (run row27719Orientation.signs 15 0xa95384b164b1648184b9a9836451b49054903210a386b061506121606310)) = box27719_3_gram22_run0 := by decide +kernel

private theorem box27719_3_gram22_run : box27719_3_gram21_left.bind (run row27719Orientation.signs 15 0xa95384b164b1648184b9a9836451b49054903210a386b061506121606310) = box27719_3_gram22_run0 :=
  box27719_3_gram22_run0_eq

private def box27719_3_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_3_gram22_run0 0 0 1 6 (91096989525022) false).map Grid.toRows)
private def box27719_3_gram22_left : Option (Grid 12) := box27719_3_gram22_leftRows.map Grid.ofRows
private theorem box27719_3_gram22_left_eq : splitChild? row27719Orientation.signs box27719_3_gram22_run0 0 0 1 6 (91096989525022) false = box27719_3_gram22_left := by decide +kernel

private def box27719_3_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_3_gram22_run0 0 0 1 6 (91096989525022) true).map Grid.toRows)
private def box27719_3_gram22_right : Option (Grid 12) := box27719_3_gram22_rightRows.map Grid.ofRows
private theorem box27719_3_gram22_right_eq : splitChild? row27719Orientation.signs box27719_3_gram22_run0 0 0 1 6 (91096989525022) true = box27719_3_gram22_right := by decide +kernel

private def box27719_3_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_3_gram22_left.bind (run row27719Orientation.signs 32 0x90b490a4a094a953a472406264b142b140b1b261b061a051b42142b021b0b490a49042a7a486a386a186a095b165a083a653a25386b164b16481b2615261b0618061506121606310))).map Grid.toRows)
private def box27719_3_gram23_run0 : Option (Grid 12) := box27719_3_gram23_run0Rows.map Grid.ofRows
private theorem box27719_3_gram23_run0_eq : (box27719_3_gram22_left.bind (run row27719Orientation.signs 32 0x90b490a4a094a953a472406264b142b140b1b261b061a051b42142b021b0b490a49042a7a486a386a186a095b165a083a653a25386b164b16481b2615261b0618061506121606310)) = box27719_3_gram23_run0 := by decide +kernel

private def box27719_3_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_3_gram23_run0.bind (run row27719Orientation.signs 4 0x90b490a4a094a953))).map Grid.toRows)
private def box27719_3_gram23_run32 : Option (Grid 12) := box27719_3_gram23_run32Rows.map Grid.ofRows
private theorem box27719_3_gram23_run32_eq : (box27719_3_gram23_run0.bind (run row27719Orientation.signs 4 0x90b490a4a094a953)) = box27719_3_gram23_run32 := by decide +kernel

private theorem box27719_3_gram23_run : box27719_3_gram22_left.bind (run row27719Orientation.signs 36 0x90b490a4a094a953a472406264b142b140b1b261b061a051b42142b021b0b490a49042a7a486a386a186a095b165a083a653a25386b164b16481b2615261b0618061506121606310) = box27719_3_gram23_run32 :=
  run_from_eq row27719Orientation.signs 32 4 0x90b490a4a094a953a472406264b142b140b1b261b061a051b42142b021b0b490a49042a7a486a386a186a095b165a083a653a25386b164b16481b2615261b0618061506121606310 box27719_3_gram23_run0_eq (box27719_3_gram23_run32_eq)

def box27719_3_gram23 : Tree 12 := .close 36 0x90b490a4a094a953a472406264b142b140b1b261b061a051b42142b021b0b490a49042a7a486a386a186a095b165a083a653a25386b164b16481b2615261b0618061506121606310
private theorem box27719_3_gram23_checked : box27719_3_gram23.checkToFrom row27719Orientation.signs (fun _ => false) box27719_3_gram22_left = true :=
  Tree.checkToFrom_close_eq box27719_3_gram23_run (by decide +kernel)

private def box27719_3_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_3_gram22_right.bind (run row27719Orientation.signs 9 0xb42042a7a486a2536481b2615261b0612160))).map Grid.toRows)
private def box27719_3_gram24_run0 : Option (Grid 12) := box27719_3_gram24_run0Rows.map Grid.ofRows
private theorem box27719_3_gram24_run0_eq : (box27719_3_gram22_right.bind (run row27719Orientation.signs 9 0xb42042a7a486a2536481b2615261b0612160)) = box27719_3_gram24_run0 := by decide +kernel

private theorem box27719_3_gram24_run : box27719_3_gram22_right.bind (run row27719Orientation.signs 9 0xb42042a7a486a2536481b2615261b0612160) = box27719_3_gram24_run0 :=
  box27719_3_gram24_run0_eq

def box27719_3_gram24 : Tree 12 := .close 9 0xb42042a7a486a2536481b2615261b0612160
private theorem box27719_3_gram24_checked : box27719_3_gram24.checkToFrom row27719Orientation.signs (fun _ => false) box27719_3_gram22_right = true :=
  Tree.checkToFrom_close_eq box27719_3_gram24_run (by decide +kernel)

def box27719_3_gram22 : Tree 12 := .split 15 0xa95384b164b1648184b9a9836451b49054903210a386b061506121606310 1 6 (91096989525022) box27719_3_gram23 box27719_3_gram24
private theorem box27719_3_gram22_checked : box27719_3_gram22.checkToFrom row27719Orientation.signs (fun _ => false) box27719_3_gram21_left = true :=
  Tree.checkToFrom_split_eq box27719_3_gram22_run box27719_3_gram22_left_eq box27719_3_gram22_right_eq box27719_3_gram23_checked box27719_3_gram24_checked

private def box27719_3_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_3_gram21_right.bind (run row27719Orientation.signs 3 0x64b996536310))).map Grid.toRows)
private def box27719_3_gram25_run0 : Option (Grid 12) := box27719_3_gram25_run0Rows.map Grid.ofRows
private theorem box27719_3_gram25_run0_eq : (box27719_3_gram21_right.bind (run row27719Orientation.signs 3 0x64b996536310)) = box27719_3_gram25_run0 := by decide +kernel

private theorem box27719_3_gram25_run : box27719_3_gram21_right.bind (run row27719Orientation.signs 3 0x64b996536310) = box27719_3_gram25_run0 :=
  box27719_3_gram25_run0_eq

private def box27719_3_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_3_gram25_run0 0 0 1 6 (91096989525022) false).map Grid.toRows)
private def box27719_3_gram25_left : Option (Grid 12) := box27719_3_gram25_leftRows.map Grid.ofRows
private theorem box27719_3_gram25_left_eq : splitChild? row27719Orientation.signs box27719_3_gram25_run0 0 0 1 6 (91096989525022) false = box27719_3_gram25_left := by decide +kernel

private def box27719_3_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_3_gram25_run0 0 0 1 6 (91096989525022) true).map Grid.toRows)
private def box27719_3_gram25_right : Option (Grid 12) := box27719_3_gram25_rightRows.map Grid.ofRows
private theorem box27719_3_gram25_right_eq : splitChild? row27719Orientation.signs box27719_3_gram25_run0 0 0 1 6 (91096989525022) true = box27719_3_gram25_right := by decide +kernel

private def box27719_3_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_3_gram25_left.bind (run row27719Orientation.signs 32 0xa47242b1a251b42121b0b490a490a94042a7a463a263a953a47264b142b140b1b2615261632121b0b490321043b9a386a983a26386b1b061a051b32121b03210a386a186b165816386b1b2613261b061506121606310))).map Grid.toRows)
private def box27719_3_gram26_run0 : Option (Grid 12) := box27719_3_gram26_run0Rows.map Grid.ofRows
private theorem box27719_3_gram26_run0_eq : (box27719_3_gram25_left.bind (run row27719Orientation.signs 32 0xa47242b1a251b42121b0b490a490a94042a7a463a263a953a47264b142b140b1b2615261632121b0b490321043b9a386a983a26386b1b061a051b32121b03210a386a186b165816386b1b2613261b061506121606310)) = box27719_3_gram26_run0 := by decide +kernel

private def box27719_3_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_3_gram26_run0.bind (run row27719Orientation.signs 11 0xa47242b1a251b42121b0b490a490a94042a7a463a263))).map Grid.toRows)
private def box27719_3_gram26_run32 : Option (Grid 12) := box27719_3_gram26_run32Rows.map Grid.ofRows
private theorem box27719_3_gram26_run32_eq : (box27719_3_gram26_run0.bind (run row27719Orientation.signs 11 0xa47242b1a251b42121b0b490a490a94042a7a463a263)) = box27719_3_gram26_run32 := by decide +kernel

private theorem box27719_3_gram26_run : box27719_3_gram25_left.bind (run row27719Orientation.signs 43 0xa47242b1a251b42121b0b490a490a94042a7a463a263a953a47264b142b140b1b2615261632121b0b490321043b9a386a983a26386b1b061a051b32121b03210a386a186b165816386b1b2613261b061506121606310) = box27719_3_gram26_run32 :=
  run_from_eq row27719Orientation.signs 32 11 0xa47242b1a251b42121b0b490a490a94042a7a463a263a953a47264b142b140b1b2615261632121b0b490321043b9a386a983a26386b1b061a051b32121b03210a386a186b165816386b1b2613261b061506121606310 box27719_3_gram26_run0_eq (box27719_3_gram26_run32_eq)

def box27719_3_gram26 : Tree 12 := .close 43 0xa47242b1a251b42121b0b490a490a94042a7a463a263a953a47264b142b140b1b2615261632121b0b490321043b9a386a983a26386b1b061a051b32121b03210a386a186b165816386b1b2613261b061506121606310
private theorem box27719_3_gram26_checked : box27719_3_gram26.checkToFrom row27719Orientation.signs (fun _ => false) box27719_3_gram25_left = true :=
  Tree.checkToFrom_close_eq box27719_3_gram26_run (by decide +kernel)

private def box27719_3_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_3_gram25_right.bind (run row27719Orientation.signs 32 0xa094a463a953a47264b142b140b1b261a05121b0b49042a7a386a186a983a463a263816386b164b1b261b061b490321043b9a386b365b165b061506121606310))).map Grid.toRows)
private def box27719_3_gram27_run0 : Option (Grid 12) := box27719_3_gram27_run0Rows.map Grid.ofRows
private theorem box27719_3_gram27_run0_eq : (box27719_3_gram25_right.bind (run row27719Orientation.signs 32 0xa094a463a953a47264b142b140b1b261a05121b0b49042a7a386a186a983a463a263816386b164b1b261b061b490321043b9a386b365b165b061506121606310)) = box27719_3_gram27_run0 := by decide +kernel

private theorem box27719_3_gram27_run : box27719_3_gram25_right.bind (run row27719Orientation.signs 32 0xa094a463a953a47264b142b140b1b261a05121b0b49042a7a386a186a983a463a263816386b164b1b261b061b490321043b9a386b365b165b061506121606310) = box27719_3_gram27_run0 :=
  box27719_3_gram27_run0_eq

def box27719_3_gram27 : Tree 12 := .close 32 0xa094a463a953a47264b142b140b1b261a05121b0b49042a7a386a186a983a463a263816386b164b1b261b061b490321043b9a386b365b165b061506121606310
private theorem box27719_3_gram27_checked : box27719_3_gram27.checkToFrom row27719Orientation.signs (fun _ => false) box27719_3_gram25_right = true :=
  Tree.checkToFrom_close_eq box27719_3_gram27_run (by decide +kernel)

def box27719_3_gram25 : Tree 12 := .split 3 0x64b996536310 1 6 (91096989525022) box27719_3_gram26 box27719_3_gram27
private theorem box27719_3_gram25_checked : box27719_3_gram25.checkToFrom row27719Orientation.signs (fun _ => false) box27719_3_gram21_right = true :=
  Tree.checkToFrom_split_eq box27719_3_gram25_run box27719_3_gram25_left_eq box27719_3_gram25_right_eq box27719_3_gram26_checked box27719_3_gram27_checked

def box27719_3_gram21 : Tree 12 := .split 5 0x86b184b1b165b0655061 0 6 (181710956565044) box27719_3_gram22 box27719_3_gram25
private theorem box27719_3_gram21_checked : box27719_3_gram21.checkToFrom row27719Orientation.signs (fun _ => false) box27719_3_gram17_right = true :=
  Tree.checkToFrom_split_eq box27719_3_gram21_run box27719_3_gram21_left_eq box27719_3_gram21_right_eq box27719_3_gram22_checked box27719_3_gram25_checked

def box27719_3_gram17 : Tree 12 := .split 0 0x0 1 6 (68815905479039) box27719_3_gram18 box27719_3_gram21
private theorem box27719_3_gram17_checked : box27719_3_gram17.checkToFrom row27719Orientation.signs (fun _ => false) box27719_3_gram7_right = true :=
  Tree.checkToFrom_split_eq box27719_3_gram17_run box27719_3_gram17_left_eq box27719_3_gram17_right_eq box27719_3_gram18_checked box27719_3_gram21_checked

def box27719_3_gram7 : Tree 12 := .split 1 0x5061 0 6 (158156286363844) box27719_3_gram8 box27719_3_gram17
private theorem box27719_3_gram7_checked : box27719_3_gram7.checkToFrom row27719Orientation.signs (fun _ => false) box27719_3_gram6_left = true :=
  Tree.checkToFrom_split_eq box27719_3_gram7_run box27719_3_gram7_left_eq box27719_3_gram7_right_eq box27719_3_gram8_checked box27719_3_gram17_checked

private theorem box27719_3_gram28_run : box27719_3_gram6_right.bind (run row27719Orientation.signs 0 0x0) = box27719_3_gram6_right :=
  run_from_zero row27719Orientation.signs 0 box27719_3_gram6_right

private def box27719_3_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_3_gram6_right 0 0 0 6 (158156286363844) false).map Grid.toRows)
private def box27719_3_gram28_left : Option (Grid 12) := box27719_3_gram28_leftRows.map Grid.ofRows
private theorem box27719_3_gram28_left_eq : splitChild? row27719Orientation.signs box27719_3_gram6_right 0 0 0 6 (158156286363844) false = box27719_3_gram28_left := by decide +kernel

private def box27719_3_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_3_gram6_right 0 0 0 6 (158156286363844) true).map Grid.toRows)
private def box27719_3_gram28_right : Option (Grid 12) := box27719_3_gram28_rightRows.map Grid.ofRows
private theorem box27719_3_gram28_right_eq : splitChild? row27719Orientation.signs box27719_3_gram6_right 0 0 0 6 (158156286363844) true = box27719_3_gram28_right := by decide +kernel

private def box27719_3_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_3_gram28_left.bind (run row27719Orientation.signs 2 0xb0655061))).map Grid.toRows)
private def box27719_3_gram29_run0 : Option (Grid 12) := box27719_3_gram29_run0Rows.map Grid.ofRows
private theorem box27719_3_gram29_run0_eq : (box27719_3_gram28_left.bind (run row27719Orientation.signs 2 0xb0655061)) = box27719_3_gram29_run0 := by decide +kernel

private theorem box27719_3_gram29_run : box27719_3_gram28_left.bind (run row27719Orientation.signs 2 0xb0655061) = box27719_3_gram29_run0 :=
  box27719_3_gram29_run0_eq

private def box27719_3_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_3_gram29_run0 0 0 1 6 (159321850168625) false).map Grid.toRows)
private def box27719_3_gram29_left : Option (Grid 12) := box27719_3_gram29_leftRows.map Grid.ofRows
private theorem box27719_3_gram29_left_eq : splitChild? row27719Orientation.signs box27719_3_gram29_run0 0 0 1 6 (159321850168625) false = box27719_3_gram29_left := by decide +kernel

private def box27719_3_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_3_gram29_run0 0 0 1 6 (159321850168625) true).map Grid.toRows)
private def box27719_3_gram29_right : Option (Grid 12) := box27719_3_gram29_rightRows.map Grid.ofRows
private theorem box27719_3_gram29_right_eq : splitChild? row27719Orientation.signs box27719_3_gram29_run0 0 0 1 6 (159321850168625) true = box27719_3_gram29_right := by decide +kernel

private def box27719_3_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_3_gram29_left.bind (run row27719Orientation.signs 13 0xa48684b164b1b49084b9b0616451b4905490b165b06180615061))).map Grid.toRows)
private def box27719_3_gram30_run0 : Option (Grid 12) := box27719_3_gram30_run0Rows.map Grid.ofRows
private theorem box27719_3_gram30_run0_eq : (box27719_3_gram29_left.bind (run row27719Orientation.signs 13 0xa48684b164b1b49084b9b0616451b4905490b165b06180615061)) = box27719_3_gram30_run0 := by decide +kernel

private theorem box27719_3_gram30_run : box27719_3_gram29_left.bind (run row27719Orientation.signs 13 0xa48684b164b1b49084b9b0616451b4905490b165b06180615061) = box27719_3_gram30_run0 :=
  box27719_3_gram30_run0_eq

private def box27719_3_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_3_gram30_run0 0 0 0 6 (134601616162643) false).map Grid.toRows)
private def box27719_3_gram30_left : Option (Grid 12) := box27719_3_gram30_leftRows.map Grid.ofRows
private theorem box27719_3_gram30_left_eq : splitChild? row27719Orientation.signs box27719_3_gram30_run0 0 0 0 6 (134601616162643) false = box27719_3_gram30_left := by decide +kernel

private def box27719_3_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_3_gram30_run0 0 0 0 6 (134601616162643) true).map Grid.toRows)
private def box27719_3_gram30_right : Option (Grid 12) := box27719_3_gram30_rightRows.map Grid.ofRows
private theorem box27719_3_gram30_right_eq : splitChild? row27719Orientation.signs box27719_3_gram30_run0 0 0 0 6 (134601616162643) true = box27719_3_gram30_right := by decide +kernel

private def box27719_3_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_3_gram30_left.bind (run row27719Orientation.signs 22 0x86a4a674a47276428461a45154604260642042a7a486a26384b1b4903210a386a18640b1b061216064106310))).map Grid.toRows)
private def box27719_3_gram31_run0 : Option (Grid 12) := box27719_3_gram31_run0Rows.map Grid.ofRows
private theorem box27719_3_gram31_run0_eq : (box27719_3_gram30_left.bind (run row27719Orientation.signs 22 0x86a4a674a47276428461a45154604260642042a7a486a26384b1b4903210a386a18640b1b061216064106310)) = box27719_3_gram31_run0 := by decide +kernel

private theorem box27719_3_gram31_run : box27719_3_gram30_left.bind (run row27719Orientation.signs 22 0x86a4a674a47276428461a45154604260642042a7a486a26384b1b4903210a386a18640b1b061216064106310) = box27719_3_gram31_run0 :=
  box27719_3_gram31_run0_eq

def box27719_3_gram31 : Tree 12 := .close 22 0x86a4a674a47276428461a45154604260642042a7a486a26384b1b4903210a386a18640b1b061216064106310
private theorem box27719_3_gram31_checked : box27719_3_gram31.checkToFrom row27719Orientation.signs (fun _ => false) box27719_3_gram30_left = true :=
  Tree.checkToFrom_close_eq box27719_3_gram31_run (by decide +kernel)

private def box27719_3_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_3_gram30_right.bind (run row27719Orientation.signs 16 0x6041642042a7a486406284b164b1b49042a7b083a2633250a386b36552606310))).map Grid.toRows)
private def box27719_3_gram32_run0 : Option (Grid 12) := box27719_3_gram32_run0Rows.map Grid.ofRows
private theorem box27719_3_gram32_run0_eq : (box27719_3_gram30_right.bind (run row27719Orientation.signs 16 0x6041642042a7a486406284b164b1b49042a7b083a2633250a386b36552606310)) = box27719_3_gram32_run0 := by decide +kernel

private theorem box27719_3_gram32_run : box27719_3_gram30_right.bind (run row27719Orientation.signs 16 0x6041642042a7a486406284b164b1b49042a7b083a2633250a386b36552606310) = box27719_3_gram32_run0 :=
  box27719_3_gram32_run0_eq

def box27719_3_gram32 : Tree 12 := .close 16 0x6041642042a7a486406284b164b1b49042a7b083a2633250a386b36552606310
private theorem box27719_3_gram32_checked : box27719_3_gram32.checkToFrom row27719Orientation.signs (fun _ => false) box27719_3_gram30_right = true :=
  Tree.checkToFrom_close_eq box27719_3_gram32_run (by decide +kernel)

def box27719_3_gram30 : Tree 12 := .split 13 0xa48684b164b1b49084b9b0616451b4905490b165b06180615061 0 6 (134601616162643) box27719_3_gram31 box27719_3_gram32
private theorem box27719_3_gram30_checked : box27719_3_gram30.checkToFrom row27719Orientation.signs (fun _ => false) box27719_3_gram29_left = true :=
  Tree.checkToFrom_split_eq box27719_3_gram30_run box27719_3_gram30_left_eq box27719_3_gram30_right_eq box27719_3_gram31_checked box27719_3_gram32_checked

private def box27719_3_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_3_gram29_right.bind (run row27719Orientation.signs 32 0xb541b4215421b240524021305420321042a752b65096a486b26596b421b4a263526360426451425154603250b2402130642042a7a486b265a263526384b1325084b984a6a46352636451b4903250526384b154b1b04154903210a386b165b065506121606310))).map Grid.toRows)
private def box27719_3_gram33_run0 : Option (Grid 12) := box27719_3_gram33_run0Rows.map Grid.ofRows
private theorem box27719_3_gram33_run0_eq : (box27719_3_gram29_right.bind (run row27719Orientation.signs 32 0xb541b4215421b240524021305420321042a752b65096a486b26596b421b4a263526360426451425154603250b2402130642042a7a486b265a263526384b1325084b984a6a46352636451b4903250526384b154b1b04154903210a386b165b065506121606310)) = box27719_3_gram33_run0 := by decide +kernel

private def box27719_3_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_3_gram33_run0.bind (run row27719Orientation.signs 19 0xb541b4215421b240524021305420321042a752b65096a486b26596b421b4a263526360426451))).map Grid.toRows)
private def box27719_3_gram33_run32 : Option (Grid 12) := box27719_3_gram33_run32Rows.map Grid.ofRows
private theorem box27719_3_gram33_run32_eq : (box27719_3_gram33_run0.bind (run row27719Orientation.signs 19 0xb541b4215421b240524021305420321042a752b65096a486b26596b421b4a263526360426451)) = box27719_3_gram33_run32 := by decide +kernel

private theorem box27719_3_gram33_run : box27719_3_gram29_right.bind (run row27719Orientation.signs 51 0xb541b4215421b240524021305420321042a752b65096a486b26596b421b4a263526360426451425154603250b2402130642042a7a486b265a263526384b1325084b984a6a46352636451b4903250526384b154b1b04154903210a386b165b065506121606310) = box27719_3_gram33_run32 :=
  run_from_eq row27719Orientation.signs 32 19 0xb541b4215421b240524021305420321042a752b65096a486b26596b421b4a263526360426451425154603250b2402130642042a7a486b265a263526384b1325084b984a6a46352636451b4903250526384b154b1b04154903210a386b165b065506121606310 box27719_3_gram33_run0_eq (box27719_3_gram33_run32_eq)

def box27719_3_gram33 : Tree 12 := .close 51 0xb541b4215421b240524021305420321042a752b65096a486b26596b421b4a263526360426451425154603250b2402130642042a7a486b265a263526384b1325084b984a6a46352636451b4903250526384b154b1b04154903210a386b165b065506121606310
private theorem box27719_3_gram33_checked : box27719_3_gram33.checkToFrom row27719Orientation.signs (fun _ => false) box27719_3_gram29_right = true :=
  Tree.checkToFrom_close_eq box27719_3_gram33_run (by decide +kernel)

def box27719_3_gram29 : Tree 12 := .split 2 0xb0655061 1 6 (159321850168625) box27719_3_gram30 box27719_3_gram33
private theorem box27719_3_gram29_checked : box27719_3_gram29.checkToFrom row27719Orientation.signs (fun _ => false) box27719_3_gram28_left = true :=
  Tree.checkToFrom_split_eq box27719_3_gram29_run box27719_3_gram29_left_eq box27719_3_gram29_right_eq box27719_3_gram30_checked box27719_3_gram33_checked

private theorem box27719_3_gram34_run : box27719_3_gram28_right.bind (run row27719Orientation.signs 0 0x0) = box27719_3_gram28_right :=
  run_from_zero row27719Orientation.signs 0 box27719_3_gram28_right

private def box27719_3_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_3_gram28_right 0 0 1 6 (159321850168625) false).map Grid.toRows)
private def box27719_3_gram34_left : Option (Grid 12) := box27719_3_gram34_leftRows.map Grid.ofRows
private theorem box27719_3_gram34_left_eq : splitChild? row27719Orientation.signs box27719_3_gram28_right 0 0 1 6 (159321850168625) false = box27719_3_gram34_left := by decide +kernel

private def box27719_3_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_3_gram28_right 0 0 1 6 (159321850168625) true).map Grid.toRows)
private def box27719_3_gram34_right : Option (Grid 12) := box27719_3_gram34_rightRows.map Grid.ofRows
private theorem box27719_3_gram34_right_eq : splitChild? row27719Orientation.signs box27719_3_gram28_right 0 0 1 6 (159321850168625) true = box27719_3_gram34_right := by decide +kernel

private def box27719_3_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_3_gram34_left.bind (run row27719Orientation.signs 5 0x54b1b265b16552612160))).map Grid.toRows)
private def box27719_3_gram35_run0 : Option (Grid 12) := box27719_3_gram35_run0Rows.map Grid.ofRows
private theorem box27719_3_gram35_run0_eq : (box27719_3_gram34_left.bind (run row27719Orientation.signs 5 0x54b1b265b16552612160)) = box27719_3_gram35_run0 := by decide +kernel

private theorem box27719_3_gram35_run : box27719_3_gram34_left.bind (run row27719Orientation.signs 5 0x54b1b265b16552612160) = box27719_3_gram35_run0 :=
  box27719_3_gram35_run0_eq

private def box27719_3_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_3_gram35_run0 0 0 0 6 (181710956565044) false).map Grid.toRows)
private def box27719_3_gram35_left : Option (Grid 12) := box27719_3_gram35_leftRows.map Grid.ofRows
private theorem box27719_3_gram35_left_eq : splitChild? row27719Orientation.signs box27719_3_gram35_run0 0 0 0 6 (181710956565044) false = box27719_3_gram35_left := by decide +kernel

private def box27719_3_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_3_gram35_run0 0 0 0 6 (181710956565044) true).map Grid.toRows)
private def box27719_3_gram35_right : Option (Grid 12) := box27719_3_gram35_rightRows.map Grid.ofRows
private theorem box27719_3_gram35_right_eq : splitChild? row27719Orientation.signs box27719_3_gram35_run0 0 0 0 6 (181710956565044) true = box27719_3_gram35_right := by decide +kernel

private def box27719_3_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_3_gram35_left.bind (run row27719Orientation.signs 24 0x642042a7a263321021b442a7a486a26384b164b142b184b9b490b061645154903250a386b065b2615261506121606310))).map Grid.toRows)
private def box27719_3_gram36_run0 : Option (Grid 12) := box27719_3_gram36_run0Rows.map Grid.ofRows
private theorem box27719_3_gram36_run0_eq : (box27719_3_gram35_left.bind (run row27719Orientation.signs 24 0x642042a7a263321021b442a7a486a26384b164b142b184b9b490b061645154903250a386b065b2615261506121606310)) = box27719_3_gram36_run0 := by decide +kernel

private theorem box27719_3_gram36_run : box27719_3_gram35_left.bind (run row27719Orientation.signs 24 0x642042a7a263321021b442a7a486a26384b164b142b184b9b490b061645154903250a386b065b2615261506121606310) = box27719_3_gram36_run0 :=
  box27719_3_gram36_run0_eq

def box27719_3_gram36 : Tree 12 := .close 24 0x642042a7a263321021b442a7a486a26384b164b142b184b9b490b061645154903250a386b065b2615261506121606310
private theorem box27719_3_gram36_checked : box27719_3_gram36.checkToFrom row27719Orientation.signs (fun _ => false) box27719_3_gram35_left = true :=
  Tree.checkToFrom_close_eq box27719_3_gram36_run (by decide +kernel)

private def box27719_3_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_3_gram35_right.bind (run row27719Orientation.signs 2 0xb0655061))).map Grid.toRows)
private def box27719_3_gram37_run0 : Option (Grid 12) := box27719_3_gram37_run0Rows.map Grid.ofRows
private theorem box27719_3_gram37_run0_eq : (box27719_3_gram35_right.bind (run row27719Orientation.signs 2 0xb0655061)) = box27719_3_gram37_run0 := by decide +kernel

private theorem box27719_3_gram37_run : box27719_3_gram35_right.bind (run row27719Orientation.signs 2 0xb0655061) = box27719_3_gram37_run0 :=
  box27719_3_gram37_run0_eq

private def box27719_3_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_3_gram37_run0 0 0 1 6 (136349961869815) false).map Grid.toRows)
private def box27719_3_gram37_left : Option (Grid 12) := box27719_3_gram37_leftRows.map Grid.ofRows
private theorem box27719_3_gram37_left_eq : splitChild? row27719Orientation.signs box27719_3_gram37_run0 0 0 1 6 (136349961869815) false = box27719_3_gram37_left := by decide +kernel

private def box27719_3_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_3_gram37_run0 0 0 1 6 (136349961869815) true).map Grid.toRows)
private def box27719_3_gram37_right : Option (Grid 12) := box27719_3_gram37_rightRows.map Grid.ofRows
private theorem box27719_3_gram37_right_eq : splitChild? row27719Orientation.signs box27719_3_gram37_run0 0 0 1 6 (136349961869815) true = box27719_3_gram37_right := by decide +kernel

private def box27719_3_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_3_gram37_left.bind (run row27719Orientation.signs 18 0xb42042a7a463a26364b1b261b061b490321043b9a386b365b16586b1b061645121606310))).map Grid.toRows)
private def box27719_3_gram38_run0 : Option (Grid 12) := box27719_3_gram38_run0Rows.map Grid.ofRows
private theorem box27719_3_gram38_run0_eq : (box27719_3_gram37_left.bind (run row27719Orientation.signs 18 0xb42042a7a463a26364b1b261b061b490321043b9a386b365b16586b1b061645121606310)) = box27719_3_gram38_run0 := by decide +kernel

private theorem box27719_3_gram38_run : box27719_3_gram37_left.bind (run row27719Orientation.signs 18 0xb42042a7a463a26364b1b261b061b490321043b9a386b365b16586b1b061645121606310) = box27719_3_gram38_run0 :=
  box27719_3_gram38_run0_eq

def box27719_3_gram38 : Tree 12 := .close 18 0xb42042a7a463a26364b1b261b061b490321043b9a386b365b16586b1b061645121606310
private theorem box27719_3_gram38_checked : box27719_3_gram38.checkToFrom row27719Orientation.signs (fun _ => false) box27719_3_gram37_left = true :=
  Tree.checkToFrom_close_eq box27719_3_gram38_run (by decide +kernel)

private def box27719_3_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_3_gram37_right.bind (run row27719Orientation.signs 18 0x42a7a463a26364b142b1b2616451b4905490325043b9a386b365b165b061506121606310))).map Grid.toRows)
private def box27719_3_gram39_run0 : Option (Grid 12) := box27719_3_gram39_run0Rows.map Grid.ofRows
private theorem box27719_3_gram39_run0_eq : (box27719_3_gram37_right.bind (run row27719Orientation.signs 18 0x42a7a463a26364b142b1b2616451b4905490325043b9a386b365b165b061506121606310)) = box27719_3_gram39_run0 := by decide +kernel

private theorem box27719_3_gram39_run : box27719_3_gram37_right.bind (run row27719Orientation.signs 18 0x42a7a463a26364b142b1b2616451b4905490325043b9a386b365b165b061506121606310) = box27719_3_gram39_run0 :=
  box27719_3_gram39_run0_eq

def box27719_3_gram39 : Tree 12 := .close 18 0x42a7a463a26364b142b1b2616451b4905490325043b9a386b365b165b061506121606310
private theorem box27719_3_gram39_checked : box27719_3_gram39.checkToFrom row27719Orientation.signs (fun _ => false) box27719_3_gram37_right = true :=
  Tree.checkToFrom_close_eq box27719_3_gram39_run (by decide +kernel)

def box27719_3_gram37 : Tree 12 := .split 2 0xb0655061 1 6 (136349961869815) box27719_3_gram38 box27719_3_gram39
private theorem box27719_3_gram37_checked : box27719_3_gram37.checkToFrom row27719Orientation.signs (fun _ => false) box27719_3_gram35_right = true :=
  Tree.checkToFrom_split_eq box27719_3_gram37_run box27719_3_gram37_left_eq box27719_3_gram37_right_eq box27719_3_gram38_checked box27719_3_gram39_checked

def box27719_3_gram35 : Tree 12 := .split 5 0x54b1b265b16552612160 0 6 (181710956565044) box27719_3_gram36 box27719_3_gram37
private theorem box27719_3_gram35_checked : box27719_3_gram35.checkToFrom row27719Orientation.signs (fun _ => false) box27719_3_gram34_left = true :=
  Tree.checkToFrom_split_eq box27719_3_gram35_run box27719_3_gram35_left_eq box27719_3_gram35_right_eq box27719_3_gram36_checked box27719_3_gram37_checked

private def box27719_3_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_3_gram34_right.bind (run row27719Orientation.signs 4 0xb4515490b1655061))).map Grid.toRows)
private def box27719_3_gram40_run0 : Option (Grid 12) := box27719_3_gram40_run0Rows.map Grid.ofRows
private theorem box27719_3_gram40_run0_eq : (box27719_3_gram34_right.bind (run row27719Orientation.signs 4 0xb4515490b1655061)) = box27719_3_gram40_run0 := by decide +kernel

private theorem box27719_3_gram40_run : box27719_3_gram34_right.bind (run row27719Orientation.signs 4 0xb4515490b1655061) = box27719_3_gram40_run0 :=
  box27719_3_gram40_run0_eq

private def box27719_3_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_3_gram40_run0 0 0 0 6 (181710956565044) false).map Grid.toRows)
private def box27719_3_gram40_left : Option (Grid 12) := box27719_3_gram40_leftRows.map Grid.ofRows
private theorem box27719_3_gram40_left_eq : splitChild? row27719Orientation.signs box27719_3_gram40_run0 0 0 0 6 (181710956565044) false = box27719_3_gram40_left := by decide +kernel

private def box27719_3_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_3_gram40_run0 0 0 0 6 (181710956565044) true).map Grid.toRows)
private def box27719_3_gram40_right : Option (Grid 12) := box27719_3_gram40_rightRows.map Grid.ofRows
private theorem box27719_3_gram40_right_eq : splitChild? row27719Orientation.signs box27719_3_gram40_run0 0 0 0 6 (181710956565044) true = box27719_3_gram40_right := by decide +kernel

private def box27719_3_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_3_gram40_left.bind (run row27719Orientation.signs 10 0x5490325052633250b4905260a386b06550616310))).map Grid.toRows)
private def box27719_3_gram41_run0 : Option (Grid 12) := box27719_3_gram41_run0Rows.map Grid.ofRows
private theorem box27719_3_gram41_run0_eq : (box27719_3_gram40_left.bind (run row27719Orientation.signs 10 0x5490325052633250b4905260a386b06550616310)) = box27719_3_gram41_run0 := by decide +kernel

private theorem box27719_3_gram41_run : box27719_3_gram40_left.bind (run row27719Orientation.signs 10 0x5490325052633250b4905260a386b06550616310) = box27719_3_gram41_run0 :=
  box27719_3_gram41_run0_eq

private def box27719_3_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_3_gram41_run0 0 0 1 6 (182293738467435) false).map Grid.toRows)
private def box27719_3_gram41_left : Option (Grid 12) := box27719_3_gram41_leftRows.map Grid.ofRows
private theorem box27719_3_gram41_left_eq : splitChild? row27719Orientation.signs box27719_3_gram41_run0 0 0 1 6 (182293738467435) false = box27719_3_gram41_left := by decide +kernel

private def box27719_3_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_3_gram41_run0 0 0 1 6 (182293738467435) true).map Grid.toRows)
private def box27719_3_gram41_right : Option (Grid 12) := box27719_3_gram41_rightRows.map Grid.ofRows
private theorem box27719_3_gram41_right_eq : splitChild? row27719Orientation.signs box27719_3_gram41_run0 0 0 1 6 (182293738467435) true = box27719_3_gram41_right := by decide +kernel

private def box27719_3_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_3_gram41_left.bind (run row27719Orientation.signs 17 0xb241b421b4904260b240642042a7b265b165b064a463a2635263b061645121606310))).map Grid.toRows)
private def box27719_3_gram42_run0 : Option (Grid 12) := box27719_3_gram42_run0Rows.map Grid.ofRows
private theorem box27719_3_gram42_run0_eq : (box27719_3_gram41_left.bind (run row27719Orientation.signs 17 0xb241b421b4904260b240642042a7b265b165b064a463a2635263b061645121606310)) = box27719_3_gram42_run0 := by decide +kernel

private theorem box27719_3_gram42_run : box27719_3_gram41_left.bind (run row27719Orientation.signs 17 0xb241b421b4904260b240642042a7b265b165b064a463a2635263b061645121606310) = box27719_3_gram42_run0 :=
  box27719_3_gram42_run0_eq

def box27719_3_gram42 : Tree 12 := .close 17 0xb241b421b4904260b240642042a7b265b165b064a463a2635263b061645121606310
private theorem box27719_3_gram42_checked : box27719_3_gram42.checkToFrom row27719Orientation.signs (fun _ => false) box27719_3_gram41_left = true :=
  Tree.checkToFrom_close_eq box27719_3_gram42_run (by decide +kernel)

private def box27719_3_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_3_gram41_right.bind (run row27719Orientation.signs 6 0x604242a7a463a26364516310))).map Grid.toRows)
private def box27719_3_gram43_run0 : Option (Grid 12) := box27719_3_gram43_run0Rows.map Grid.ofRows
private theorem box27719_3_gram43_run0_eq : (box27719_3_gram41_right.bind (run row27719Orientation.signs 6 0x604242a7a463a26364516310)) = box27719_3_gram43_run0 := by decide +kernel

private theorem box27719_3_gram43_run : box27719_3_gram41_right.bind (run row27719Orientation.signs 6 0x604242a7a463a26364516310) = box27719_3_gram43_run0 :=
  box27719_3_gram43_run0_eq

def box27719_3_gram43 : Tree 12 := .close 6 0x604242a7a463a26364516310
private theorem box27719_3_gram43_checked : box27719_3_gram43.checkToFrom row27719Orientation.signs (fun _ => false) box27719_3_gram41_right = true :=
  Tree.checkToFrom_close_eq box27719_3_gram43_run (by decide +kernel)

def box27719_3_gram41 : Tree 12 := .split 10 0x5490325052633250b4905260a386b06550616310 1 6 (182293738467435) box27719_3_gram42 box27719_3_gram43
private theorem box27719_3_gram41_checked : box27719_3_gram41.checkToFrom row27719Orientation.signs (fun _ => false) box27719_3_gram40_left = true :=
  Tree.checkToFrom_split_eq box27719_3_gram41_run box27719_3_gram41_left_eq box27719_3_gram41_right_eq box27719_3_gram42_checked box27719_3_gram43_checked

private def box27719_3_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_3_gram40_right.bind (run row27719Orientation.signs 7 0x32102165b0655263506221606310))).map Grid.toRows)
private def box27719_3_gram44_run0 : Option (Grid 12) := box27719_3_gram44_run0Rows.map Grid.ofRows
private theorem box27719_3_gram44_run0_eq : (box27719_3_gram40_right.bind (run row27719Orientation.signs 7 0x32102165b0655263506221606310)) = box27719_3_gram44_run0 := by decide +kernel

private theorem box27719_3_gram44_run : box27719_3_gram40_right.bind (run row27719Orientation.signs 7 0x32102165b0655263506221606310) = box27719_3_gram44_run0 :=
  box27719_3_gram44_run0_eq

private def box27719_3_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_3_gram44_run0 0 0 1 6 (182293738467435) false).map Grid.toRows)
private def box27719_3_gram44_left : Option (Grid 12) := box27719_3_gram44_leftRows.map Grid.ofRows
private theorem box27719_3_gram44_left_eq : splitChild? row27719Orientation.signs box27719_3_gram44_run0 0 0 1 6 (182293738467435) false = box27719_3_gram44_left := by decide +kernel

private def box27719_3_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_3_gram44_run0 0 0 1 6 (182293738467435) true).map Grid.toRows)
private def box27719_3_gram44_right : Option (Grid 12) := box27719_3_gram44_rightRows.map Grid.ofRows
private theorem box27719_3_gram44_right_eq : splitChild? row27719Orientation.signs box27719_3_gram44_run0 0 0 1 6 (182293738467435) true = box27719_3_gram44_right := by decide +kernel

private def box27719_3_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_3_gram44_left.bind (run row27719Orientation.signs 21 0x642042a7a463a263a65364b164515321b4905490325043b9a386b365b16521655263b061506121606310))).map Grid.toRows)
private def box27719_3_gram45_run0 : Option (Grid 12) := box27719_3_gram45_run0Rows.map Grid.ofRows
private theorem box27719_3_gram45_run0_eq : (box27719_3_gram44_left.bind (run row27719Orientation.signs 21 0x642042a7a463a263a65364b164515321b4905490325043b9a386b365b16521655263b061506121606310)) = box27719_3_gram45_run0 := by decide +kernel

private theorem box27719_3_gram45_run : box27719_3_gram44_left.bind (run row27719Orientation.signs 21 0x642042a7a463a263a65364b164515321b4905490325043b9a386b365b16521655263b061506121606310) = box27719_3_gram45_run0 :=
  box27719_3_gram45_run0_eq

def box27719_3_gram45 : Tree 12 := .close 21 0x642042a7a463a263a65364b164515321b4905490325043b9a386b365b16521655263b061506121606310
private theorem box27719_3_gram45_checked : box27719_3_gram45.checkToFrom row27719Orientation.signs (fun _ => false) box27719_3_gram44_left = true :=
  Tree.checkToFrom_close_eq box27719_3_gram45_run (by decide +kernel)

private def box27719_3_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_3_gram44_right.bind (run row27719Orientation.signs 21 0x642042a7a46364516420542042a7a463a2635263506254b1645154903210a386b1652165526350616310))).map Grid.toRows)
private def box27719_3_gram46_run0 : Option (Grid 12) := box27719_3_gram46_run0Rows.map Grid.ofRows
private theorem box27719_3_gram46_run0_eq : (box27719_3_gram44_right.bind (run row27719Orientation.signs 21 0x642042a7a46364516420542042a7a463a2635263506254b1645154903210a386b1652165526350616310)) = box27719_3_gram46_run0 := by decide +kernel

private theorem box27719_3_gram46_run : box27719_3_gram44_right.bind (run row27719Orientation.signs 21 0x642042a7a46364516420542042a7a463a2635263506254b1645154903210a386b1652165526350616310) = box27719_3_gram46_run0 :=
  box27719_3_gram46_run0_eq

def box27719_3_gram46 : Tree 12 := .close 21 0x642042a7a46364516420542042a7a463a2635263506254b1645154903210a386b1652165526350616310
private theorem box27719_3_gram46_checked : box27719_3_gram46.checkToFrom row27719Orientation.signs (fun _ => false) box27719_3_gram44_right = true :=
  Tree.checkToFrom_close_eq box27719_3_gram46_run (by decide +kernel)

def box27719_3_gram44 : Tree 12 := .split 7 0x32102165b0655263506221606310 1 6 (182293738467435) box27719_3_gram45 box27719_3_gram46
private theorem box27719_3_gram44_checked : box27719_3_gram44.checkToFrom row27719Orientation.signs (fun _ => false) box27719_3_gram40_right = true :=
  Tree.checkToFrom_split_eq box27719_3_gram44_run box27719_3_gram44_left_eq box27719_3_gram44_right_eq box27719_3_gram45_checked box27719_3_gram46_checked

def box27719_3_gram40 : Tree 12 := .split 4 0xb4515490b1655061 0 6 (181710956565044) box27719_3_gram41 box27719_3_gram44
private theorem box27719_3_gram40_checked : box27719_3_gram40.checkToFrom row27719Orientation.signs (fun _ => false) box27719_3_gram34_right = true :=
  Tree.checkToFrom_split_eq box27719_3_gram40_run box27719_3_gram40_left_eq box27719_3_gram40_right_eq box27719_3_gram41_checked box27719_3_gram44_checked

def box27719_3_gram34 : Tree 12 := .split 0 0x0 1 6 (159321850168625) box27719_3_gram35 box27719_3_gram40
private theorem box27719_3_gram34_checked : box27719_3_gram34.checkToFrom row27719Orientation.signs (fun _ => false) box27719_3_gram28_right = true :=
  Tree.checkToFrom_split_eq box27719_3_gram34_run box27719_3_gram34_left_eq box27719_3_gram34_right_eq box27719_3_gram35_checked box27719_3_gram40_checked

def box27719_3_gram28 : Tree 12 := .split 0 0x0 0 6 (158156286363844) box27719_3_gram29 box27719_3_gram34
private theorem box27719_3_gram28_checked : box27719_3_gram28.checkToFrom row27719Orientation.signs (fun _ => false) box27719_3_gram6_right = true :=
  Tree.checkToFrom_split_eq box27719_3_gram28_run box27719_3_gram28_left_eq box27719_3_gram28_right_eq box27719_3_gram29_checked box27719_3_gram34_checked

def box27719_3_gram6 : Tree 12 := .split 0 0x0 1 6 (113378073571005) box27719_3_gram7 box27719_3_gram28
private theorem box27719_3_gram6_checked : box27719_3_gram6.checkToFrom row27719Orientation.signs (fun _ => false) box27719_3_gram0_right = true :=
  Tree.checkToFrom_split_eq box27719_3_gram6_run box27719_3_gram6_left_eq box27719_3_gram6_right_eq box27719_3_gram7_checked box27719_3_gram28_checked

def box27719_3_gram0 : Tree 12 := .split 10 0x21303210213032102130321052b663a5a953b041 0 6 (111046945961443) box27719_3_gram1 box27719_3_gram6
private theorem box27719_3_gram0_checked : box27719_3_gram0.checkToFrom row27719Orientation.signs (fun _ => false) box27719_3_start = true :=
  Tree.checkToFrom_split_eq box27719_3_gram0_run box27719_3_gram0_left_eq box27719_3_gram0_right_eq box27719_3_gram1_checked box27719_3_gram6_checked

def box27719_3 : CoherenceTree 12 := .box box27719_3_gram0

theorem box27719_3_checked : box27719_3.withAngles row27719Pattern row27719Orientation.signs row27719Cuts
    (fun _ _ => false) (204896190859312, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27719Pattern) (s := row27719Orientation.signs) (cuts := row27719Cuts)
    (finish := (fun _ _ => false)) (b := (204896190859312, 205265626766245)) (t := box27719_3_gram0)
    box27719_3_start_eq box27719_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
