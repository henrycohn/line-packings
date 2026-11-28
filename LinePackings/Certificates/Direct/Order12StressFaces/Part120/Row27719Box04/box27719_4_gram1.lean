module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27719Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27719Box04.Bounds

/-! # Gram checks for row 27719 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27719_4_gram1_run : box27719_4_gram0_left.bind (run row27719Orientation.signs 0 0x0) = box27719_4_gram0_left :=
  run_from_zero row27719Orientation.signs 0 box27719_4_gram0_left

private def box27719_4_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_4_gram0_left 0 0 1 6 (114066519206825) false).map Grid.toRows)
private def box27719_4_gram1_left : Option (Grid 12) := box27719_4_gram1_leftRows.map Grid.ofRows
private theorem box27719_4_gram1_left_eq : splitChild? row27719Orientation.signs box27719_4_gram0_left 0 0 1 6 (114066519206825) false = box27719_4_gram1_left := by decide +kernel

private def box27719_4_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_4_gram0_left 0 0 1 6 (114066519206825) true).map Grid.toRows)
private def box27719_4_gram1_right : Option (Grid 12) := box27719_4_gram1_rightRows.map Grid.ofRows
private theorem box27719_4_gram1_right_eq : splitChild? row27719Orientation.signs box27719_4_gram0_left 0 0 1 6 (114066519206825) true = box27719_4_gram1_right := by decide +kernel

private def box27719_4_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_4_gram1_left.bind (run row27719Orientation.signs 3 0x608380616310))).map Grid.toRows)
private def box27719_4_gram2_run0 : Option (Grid 12) := box27719_4_gram2_run0Rows.map Grid.ofRows
private theorem box27719_4_gram2_run0_eq : (box27719_4_gram1_left.bind (run row27719Orientation.signs 3 0x608380616310)) = box27719_4_gram2_run0 := by decide +kernel

private theorem box27719_4_gram2_run : box27719_4_gram1_left.bind (run row27719Orientation.signs 3 0x608380616310) = box27719_4_gram2_run0 :=
  box27719_4_gram2_run0_eq

private def box27719_4_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_4_gram2_run0 0 0 1 6 (68282247473649) false).map Grid.toRows)
private def box27719_4_gram2_left : Option (Grid 12) := box27719_4_gram2_leftRows.map Grid.ofRows
private theorem box27719_4_gram2_left_eq : splitChild? row27719Orientation.signs box27719_4_gram2_run0 0 0 1 6 (68282247473649) false = box27719_4_gram2_left := by decide +kernel

private def box27719_4_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_4_gram2_run0 0 0 1 6 (68282247473649) true).map Grid.toRows)
private def box27719_4_gram2_right : Option (Grid 12) := box27719_4_gram2_rightRows.map Grid.ofRows
private theorem box27719_4_gram2_right_eq : splitChild? row27719Orientation.signs box27719_4_gram2_run0 0 0 1 6 (68282247473649) true = box27719_4_gram2_right := by decide +kernel

private def box27719_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_4_gram2_left.bind (run row27719Orientation.signs 10 0x63b9b3a8b3a5ba6596a3a983a386a653ba616310))).map Grid.toRows)
private def box27719_4_gram3_run0 : Option (Grid 12) := box27719_4_gram3_run0Rows.map Grid.ofRows
private theorem box27719_4_gram3_run0_eq : (box27719_4_gram2_left.bind (run row27719Orientation.signs 10 0x63b9b3a8b3a5ba6596a3a983a386a653ba616310)) = box27719_4_gram3_run0 := by decide +kernel

private theorem box27719_4_gram3_run : box27719_4_gram2_left.bind (run row27719Orientation.signs 10 0x63b9b3a8b3a5ba6596a3a983a386a653ba616310) = box27719_4_gram3_run0 :=
  box27719_4_gram3_run0_eq

def box27719_4_gram3 : Tree 12 := .close 10 0x63b9b3a8b3a5ba6596a3a983a386a653ba616310
private theorem box27719_4_gram3_checked : box27719_4_gram3.checkToFrom row27719Orientation.signs (fun _ => false) box27719_4_gram2_left = true :=
  Tree.checkToFrom_close_eq box27719_4_gram3_run (by decide +kernel)

private def box27719_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_4_gram2_right.bind (run row27719Orientation.signs 21 0x61b881b6863063b9b3a8b3a5ba656083a65386b1ba6196506310a386b165a1656083a653806150616310))).map Grid.toRows)
private def box27719_4_gram4_run0 : Option (Grid 12) := box27719_4_gram4_run0Rows.map Grid.ofRows
private theorem box27719_4_gram4_run0_eq : (box27719_4_gram2_right.bind (run row27719Orientation.signs 21 0x61b881b6863063b9b3a8b3a5ba656083a65386b1ba6196506310a386b165a1656083a653806150616310)) = box27719_4_gram4_run0 := by decide +kernel

private theorem box27719_4_gram4_run : box27719_4_gram2_right.bind (run row27719Orientation.signs 21 0x61b881b6863063b9b3a8b3a5ba656083a65386b1ba6196506310a386b165a1656083a653806150616310) = box27719_4_gram4_run0 :=
  box27719_4_gram4_run0_eq

def box27719_4_gram4 : Tree 12 := .close 21 0x61b881b6863063b9b3a8b3a5ba656083a65386b1ba6196506310a386b165a1656083a653806150616310
private theorem box27719_4_gram4_checked : box27719_4_gram4.checkToFrom row27719Orientation.signs (fun _ => false) box27719_4_gram2_right = true :=
  Tree.checkToFrom_close_eq box27719_4_gram4_run (by decide +kernel)

def box27719_4_gram2 : Tree 12 := .split 3 0x608380616310 1 6 (68282247473649) box27719_4_gram3 box27719_4_gram4
private theorem box27719_4_gram2_checked : box27719_4_gram2.checkToFrom row27719Orientation.signs (fun _ => false) box27719_4_gram1_left = true :=
  Tree.checkToFrom_split_eq box27719_4_gram2_run box27719_4_gram2_left_eq box27719_4_gram2_right_eq box27719_4_gram3_checked box27719_4_gram4_checked

private def box27719_4_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_4_gram1_right.bind (run row27719Orientation.signs 32 0xb241b490b2402130321042a7a486b165b06521b4b264b0836083a263a653a47284b164b142b1b321b4908460b2402130642063206120321063b942a7a486a386b16521b4a274b0836083a26384b164b142b140b1b261b321b49021609650b2402130632061206410321063b942a7a486a386b165b065b0836083a263a65384b164b140b1b2615061b321b490216096502130632061206410321063b9a386b165b065b083608350616451b321549021609650213063206120321084b9b16560836381b26180615061b4902160213063206120b2103210b165b06560836381806150616021216021306320612032106021213032102160))).map Grid.toRows)
private def box27719_4_gram5_run0 : Option (Grid 12) := box27719_4_gram5_run0Rows.map Grid.ofRows
private theorem box27719_4_gram5_run0_eq : (box27719_4_gram1_right.bind (run row27719Orientation.signs 32 0xb241b490b2402130321042a7a486b165b06521b4b264b0836083a263a653a47284b164b142b1b321b4908460b2402130642063206120321063b942a7a486a386b16521b4a274b0836083a26384b164b142b140b1b261b321b49021609650b2402130632061206410321063b942a7a486a386b165b065b0836083a263a65384b164b140b1b2615061b321b490216096502130632061206410321063b9a386b165b065b083608350616451b321549021609650213063206120321084b9b16560836381b26180615061b4902160213063206120b2103210b165b06560836381806150616021216021306320612032106021213032102160)) = box27719_4_gram5_run0 := by decide +kernel

private def box27719_4_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_4_gram5_run0.bind (run row27719Orientation.signs 32 0xb241b490b2402130321042a7a486b165b06521b4b264b0836083a263a653a47284b164b142b1b321b4908460b2402130642063206120321063b942a7a486a386b16521b4a274b0836083a26384b164b142b140b1b261b321b49021609650b2402130632061206410321063b942a7a486a386b165b065b0836083a263a65384b164b140b1b2615061b321b490216096502130632061206410321063b9a386b165b065b083608350616451b32154902160965021306320))).map Grid.toRows)
private def box27719_4_gram5_run32 : Option (Grid 12) := box27719_4_gram5_run32Rows.map Grid.ofRows
private theorem box27719_4_gram5_run32_eq : (box27719_4_gram5_run0.bind (run row27719Orientation.signs 32 0xb241b490b2402130321042a7a486b165b06521b4b264b0836083a263a653a47284b164b142b1b321b4908460b2402130642063206120321063b942a7a486a386b16521b4a274b0836083a26384b164b142b140b1b261b321b49021609650b2402130632061206410321063b942a7a486a386b165b065b0836083a263a65384b164b140b1b2615061b321b490216096502130632061206410321063b9a386b165b065b083608350616451b32154902160965021306320)) = box27719_4_gram5_run32 := by decide +kernel

private def box27719_4_gram5_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_4_gram5_run32.bind (run row27719Orientation.signs 32 0xb241b490b2402130321042a7a486b165b06521b4b264b0836083a263a653a47284b164b142b1b321b4908460b2402130642063206120321063b942a7a486a386b16521b4a274b0836083a26384b164b142b140b1b261b321b49021609650b2402130632061206410321063b942a7a486a386b165b065))).map Grid.toRows)
private def box27719_4_gram5_run64 : Option (Grid 12) := box27719_4_gram5_run64Rows.map Grid.ofRows
private theorem box27719_4_gram5_run64_eq : (box27719_4_gram5_run32.bind (run row27719Orientation.signs 32 0xb241b490b2402130321042a7a486b165b06521b4b264b0836083a263a653a47284b164b142b1b321b4908460b2402130642063206120321063b942a7a486a386b16521b4a274b0836083a26384b164b142b140b1b261b321b49021609650b2402130632061206410321063b942a7a486a386b165b065)) = box27719_4_gram5_run64 := by decide +kernel

private def box27719_4_gram5_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_4_gram5_run64.bind (run row27719Orientation.signs 27 0xb241b490b2402130321042a7a486b165b06521b4b264b0836083a263a653a47284b164b142b1b321b4908460b2402130642063206120))).map Grid.toRows)
private def box27719_4_gram5_run96 : Option (Grid 12) := box27719_4_gram5_run96Rows.map Grid.ofRows
private theorem box27719_4_gram5_run96_eq : (box27719_4_gram5_run64.bind (run row27719Orientation.signs 27 0xb241b490b2402130321042a7a486b165b06521b4b264b0836083a263a653a47284b164b142b1b321b4908460b2402130642063206120)) = box27719_4_gram5_run96 := by decide +kernel

private theorem box27719_4_gram5_run : box27719_4_gram1_right.bind (run row27719Orientation.signs 123 0xb241b490b2402130321042a7a486b165b06521b4b264b0836083a263a653a47284b164b142b1b321b4908460b2402130642063206120321063b942a7a486a386b16521b4a274b0836083a26384b164b142b140b1b261b321b49021609650b2402130632061206410321063b942a7a486a386b165b065b0836083a263a65384b164b140b1b2615061b321b490216096502130632061206410321063b9a386b165b065b083608350616451b321549021609650213063206120321084b9b16560836381b26180615061b4902160213063206120b2103210b165b06560836381806150616021216021306320612032106021213032102160) = box27719_4_gram5_run96 :=
  run_from_eq row27719Orientation.signs 32 91 0xb241b490b2402130321042a7a486b165b06521b4b264b0836083a263a653a47284b164b142b1b321b4908460b2402130642063206120321063b942a7a486a386b16521b4a274b0836083a26384b164b142b140b1b261b321b49021609650b2402130632061206410321063b942a7a486a386b165b065b0836083a263a65384b164b140b1b2615061b321b490216096502130632061206410321063b9a386b165b065b083608350616451b321549021609650213063206120321084b9b16560836381b26180615061b4902160213063206120b2103210b165b06560836381806150616021216021306320612032106021213032102160 box27719_4_gram5_run0_eq (run_from_eq row27719Orientation.signs 32 59 0xb241b490b2402130321042a7a486b165b06521b4b264b0836083a263a653a47284b164b142b1b321b4908460b2402130642063206120321063b942a7a486a386b16521b4a274b0836083a26384b164b142b140b1b261b321b49021609650b2402130632061206410321063b942a7a486a386b165b065b0836083a263a65384b164b140b1b2615061b321b490216096502130632061206410321063b9a386b165b065b083608350616451b32154902160965021306320 box27719_4_gram5_run32_eq (run_from_eq row27719Orientation.signs 32 27 0xb241b490b2402130321042a7a486b165b06521b4b264b0836083a263a653a47284b164b142b1b321b4908460b2402130642063206120321063b942a7a486a386b16521b4a274b0836083a26384b164b142b140b1b261b321b49021609650b2402130632061206410321063b942a7a486a386b165b065 box27719_4_gram5_run64_eq (box27719_4_gram5_run96_eq)))

def box27719_4_gram5 : Tree 12 := .close 123 0xb241b490b2402130321042a7a486b165b06521b4b264b0836083a263a653a47284b164b142b1b321b4908460b2402130642063206120321063b942a7a486a386b16521b4a274b0836083a26384b164b142b140b1b261b321b49021609650b2402130632061206410321063b942a7a486a386b165b065b0836083a263a65384b164b140b1b2615061b321b490216096502130632061206410321063b9a386b165b065b083608350616451b321549021609650213063206120321084b9b16560836381b26180615061b4902160213063206120b2103210b165b06560836381806150616021216021306320612032106021213032102160
private theorem box27719_4_gram5_checked : box27719_4_gram5.checkToFrom row27719Orientation.signs (fun _ => false) box27719_4_gram1_right = true :=
  Tree.checkToFrom_close_eq box27719_4_gram5_run (by decide +kernel)

def box27719_4_gram1 : Tree 12 := .split 0 0x0 1 6 (114066519206825) box27719_4_gram2 box27719_4_gram5
theorem box27719_4_gram1_checked : box27719_4_gram1.checkToFrom row27719Orientation.signs (fun _ => false) box27719_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box27719_4_gram1_run box27719_4_gram1_left_eq box27719_4_gram1_right_eq box27719_4_gram2_checked box27719_4_gram5_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
