module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27719Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27719Box05.Bounds

/-! # Gram checks for row 27719 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27719_5_gram1_run : box27719_5_gram0_left.bind (run row27719Orientation.signs 0 0x0) = box27719_5_gram0_left :=
  run_from_zero row27719Orientation.signs 0 box27719_5_gram0_left

private def box27719_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_5_gram0_left 0 0 1 6 (114756288986714) false).map Grid.toRows)
private def box27719_5_gram1_left : Option (Grid 12) := box27719_5_gram1_leftRows.map Grid.ofRows
private theorem box27719_5_gram1_left_eq : splitChild? row27719Orientation.signs box27719_5_gram0_left 0 0 1 6 (114756288986714) false = box27719_5_gram1_left := by decide +kernel

private def box27719_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_5_gram0_left 0 0 1 6 (114756288986714) true).map Grid.toRows)
private def box27719_5_gram1_right : Option (Grid 12) := box27719_5_gram1_rightRows.map Grid.ofRows
private theorem box27719_5_gram1_right_eq : splitChild? row27719Orientation.signs box27719_5_gram0_left 0 0 1 6 (114756288986714) true = box27719_5_gram1_right := by decide +kernel

private def box27719_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_5_gram1_left.bind (run row27719Orientation.signs 7 0xa98360836310a386608380616310))).map Grid.toRows)
private def box27719_5_gram2_run0 : Option (Grid 12) := box27719_5_gram2_run0Rows.map Grid.ofRows
private theorem box27719_5_gram2_run0_eq : (box27719_5_gram1_left.bind (run row27719Orientation.signs 7 0xa98360836310a386608380616310)) = box27719_5_gram2_run0 := by decide +kernel

private theorem box27719_5_gram2_run : box27719_5_gram1_left.bind (run row27719Orientation.signs 7 0xa98360836310a386608380616310) = box27719_5_gram2_run0 :=
  box27719_5_gram2_run0_eq

private def box27719_5_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_5_gram2_run0 0 0 1 6 (69132184190016) false).map Grid.toRows)
private def box27719_5_gram2_left : Option (Grid 12) := box27719_5_gram2_leftRows.map Grid.ofRows
private theorem box27719_5_gram2_left_eq : splitChild? row27719Orientation.signs box27719_5_gram2_run0 0 0 1 6 (69132184190016) false = box27719_5_gram2_left := by decide +kernel

private def box27719_5_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_5_gram2_run0 0 0 1 6 (69132184190016) true).map Grid.toRows)
private def box27719_5_gram2_right : Option (Grid 12) := box27719_5_gram2_rightRows.map Grid.ofRows
private theorem box27719_5_gram2_right_eq : splitChild? row27719Orientation.signs box27719_5_gram2_run0 0 0 1 6 (69132184190016) true = box27719_5_gram2_right := by decide +kernel

private def box27719_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_5_gram2_left.bind (run row27719Orientation.signs 11 0x631063b9b3a8b3a5ba6596a36083a653ba6180616310))).map Grid.toRows)
private def box27719_5_gram3_run0 : Option (Grid 12) := box27719_5_gram3_run0Rows.map Grid.ofRows
private theorem box27719_5_gram3_run0_eq : (box27719_5_gram2_left.bind (run row27719Orientation.signs 11 0x631063b9b3a8b3a5ba6596a36083a653ba6180616310)) = box27719_5_gram3_run0 := by decide +kernel

private theorem box27719_5_gram3_run : box27719_5_gram2_left.bind (run row27719Orientation.signs 11 0x631063b9b3a8b3a5ba6596a36083a653ba6180616310) = box27719_5_gram3_run0 :=
  box27719_5_gram3_run0_eq

def box27719_5_gram3 : Tree 12 := .close 11 0x631063b9b3a8b3a5ba6596a36083a653ba6180616310
private theorem box27719_5_gram3_checked : box27719_5_gram3.checkToFrom row27719Orientation.signs (fun _ => false) box27719_5_gram2_left = true :=
  Tree.checkToFrom_close_eq box27719_5_gram3_run (by decide +kernel)

private def box27719_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_5_gram2_right.bind (run row27719Orientation.signs 17 0x631063b9b3656083965363b9b3a8b3a5ba6586b1ba619650b165a165a65350616310))).map Grid.toRows)
private def box27719_5_gram4_run0 : Option (Grid 12) := box27719_5_gram4_run0Rows.map Grid.ofRows
private theorem box27719_5_gram4_run0_eq : (box27719_5_gram2_right.bind (run row27719Orientation.signs 17 0x631063b9b3656083965363b9b3a8b3a5ba6586b1ba619650b165a165a65350616310)) = box27719_5_gram4_run0 := by decide +kernel

private theorem box27719_5_gram4_run : box27719_5_gram2_right.bind (run row27719Orientation.signs 17 0x631063b9b3656083965363b9b3a8b3a5ba6586b1ba619650b165a165a65350616310) = box27719_5_gram4_run0 :=
  box27719_5_gram4_run0_eq

def box27719_5_gram4 : Tree 12 := .close 17 0x631063b9b3656083965363b9b3a8b3a5ba6586b1ba619650b165a165a65350616310
private theorem box27719_5_gram4_checked : box27719_5_gram4.checkToFrom row27719Orientation.signs (fun _ => false) box27719_5_gram2_right = true :=
  Tree.checkToFrom_close_eq box27719_5_gram4_run (by decide +kernel)

def box27719_5_gram2 : Tree 12 := .split 7 0xa98360836310a386608380616310 1 6 (69132184190016) box27719_5_gram3 box27719_5_gram4
private theorem box27719_5_gram2_checked : box27719_5_gram2.checkToFrom row27719Orientation.signs (fun _ => false) box27719_5_gram1_left = true :=
  Tree.checkToFrom_split_eq box27719_5_gram2_run box27719_5_gram2_left_eq box27719_5_gram2_right_eq box27719_5_gram3_checked box27719_5_gram4_checked

private def box27719_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_5_gram1_right.bind (run row27719Orientation.signs 32 0x42a7a486b165b0656083a26384b164b140b15061b49021602130632061206410321063b9a386b165b065b083608380b140b15061b32121609650213063206120321063b9b165b0656083a653b2615061216096502130632061203210608350612160213063206120321063b960832160965021306320321063b9b16560835061b32121609650213063206120321063b9608363815061b321216096502130632061203210b16560836381b26150616451549021608230213063206120b210321084b9b165b0656083638180615061216021306320612032106021b4902160213061203210b06550616021213032102160))).map Grid.toRows)
private def box27719_5_gram5_run0 : Option (Grid 12) := box27719_5_gram5_run0Rows.map Grid.ofRows
private theorem box27719_5_gram5_run0_eq : (box27719_5_gram1_right.bind (run row27719Orientation.signs 32 0x42a7a486b165b0656083a26384b164b140b15061b49021602130632061206410321063b9a386b165b065b083608380b140b15061b32121609650213063206120321063b9b165b0656083a653b2615061216096502130632061203210608350612160213063206120321063b960832160965021306320321063b9b16560835061b32121609650213063206120321063b9608363815061b321216096502130632061203210b16560836381b26150616451549021608230213063206120b210321084b9b165b0656083638180615061216021306320612032106021b4902160213061203210b06550616021213032102160)) = box27719_5_gram5_run0 := by decide +kernel

private def box27719_5_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_5_gram5_run0.bind (run row27719Orientation.signs 32 0x42a7a486b165b0656083a26384b164b140b15061b49021602130632061206410321063b9a386b165b065b083608380b140b15061b32121609650213063206120321063b9b165b0656083a653b2615061216096502130632061203210608350612160213063206120321063b960832160965021306320321063b9b16560835061b32121609650213063206120321063b9608363815061b321216096502130632061203210b16560836381b26150616451))).map Grid.toRows)
private def box27719_5_gram5_run32 : Option (Grid 12) := box27719_5_gram5_run32Rows.map Grid.ofRows
private theorem box27719_5_gram5_run32_eq : (box27719_5_gram5_run0.bind (run row27719Orientation.signs 32 0x42a7a486b165b0656083a26384b164b140b15061b49021602130632061206410321063b9a386b165b065b083608380b140b15061b32121609650213063206120321063b9b165b0656083a653b2615061216096502130632061203210608350612160213063206120321063b960832160965021306320321063b9b16560835061b32121609650213063206120321063b9608363815061b321216096502130632061203210b16560836381b26150616451)) = box27719_5_gram5_run32 := by decide +kernel

private def box27719_5_gram5_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_5_gram5_run32.bind (run row27719Orientation.signs 32 0x42a7a486b165b0656083a26384b164b140b15061b49021602130632061206410321063b9a386b165b065b083608380b140b15061b32121609650213063206120321063b9b165b0656083a653b2615061216096502130632061203210608350612160213063206120321063b960832160))).map Grid.toRows)
private def box27719_5_gram5_run64 : Option (Grid 12) := box27719_5_gram5_run64Rows.map Grid.ofRows
private theorem box27719_5_gram5_run64_eq : (box27719_5_gram5_run32.bind (run row27719Orientation.signs 32 0x42a7a486b165b0656083a26384b164b140b15061b49021602130632061206410321063b9a386b165b065b083608380b140b15061b32121609650213063206120321063b9b165b0656083a653b2615061216096502130632061203210608350612160213063206120321063b960832160)) = box27719_5_gram5_run64 := by decide +kernel

private def box27719_5_gram5_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_5_gram5_run64.bind (run row27719Orientation.signs 24 0x42a7a486b165b0656083a26384b164b140b15061b49021602130632061206410321063b9a386b165b065b083608380b1))).map Grid.toRows)
private def box27719_5_gram5_run96 : Option (Grid 12) := box27719_5_gram5_run96Rows.map Grid.ofRows
private theorem box27719_5_gram5_run96_eq : (box27719_5_gram5_run64.bind (run row27719Orientation.signs 24 0x42a7a486b165b0656083a26384b164b140b15061b49021602130632061206410321063b9a386b165b065b083608380b1)) = box27719_5_gram5_run96 := by decide +kernel

private theorem box27719_5_gram5_run : box27719_5_gram1_right.bind (run row27719Orientation.signs 120 0x42a7a486b165b0656083a26384b164b140b15061b49021602130632061206410321063b9a386b165b065b083608380b140b15061b32121609650213063206120321063b9b165b0656083a653b2615061216096502130632061203210608350612160213063206120321063b960832160965021306320321063b9b16560835061b32121609650213063206120321063b9608363815061b321216096502130632061203210b16560836381b26150616451549021608230213063206120b210321084b9b165b0656083638180615061216021306320612032106021b4902160213061203210b06550616021213032102160) = box27719_5_gram5_run96 :=
  run_from_eq row27719Orientation.signs 32 88 0x42a7a486b165b0656083a26384b164b140b15061b49021602130632061206410321063b9a386b165b065b083608380b140b15061b32121609650213063206120321063b9b165b0656083a653b2615061216096502130632061203210608350612160213063206120321063b960832160965021306320321063b9b16560835061b32121609650213063206120321063b9608363815061b321216096502130632061203210b16560836381b26150616451549021608230213063206120b210321084b9b165b0656083638180615061216021306320612032106021b4902160213061203210b06550616021213032102160 box27719_5_gram5_run0_eq (run_from_eq row27719Orientation.signs 32 56 0x42a7a486b165b0656083a26384b164b140b15061b49021602130632061206410321063b9a386b165b065b083608380b140b15061b32121609650213063206120321063b9b165b0656083a653b2615061216096502130632061203210608350612160213063206120321063b960832160965021306320321063b9b16560835061b32121609650213063206120321063b9608363815061b321216096502130632061203210b16560836381b26150616451 box27719_5_gram5_run32_eq (run_from_eq row27719Orientation.signs 32 24 0x42a7a486b165b0656083a26384b164b140b15061b49021602130632061206410321063b9a386b165b065b083608380b140b15061b32121609650213063206120321063b9b165b0656083a653b2615061216096502130632061203210608350612160213063206120321063b960832160 box27719_5_gram5_run64_eq (box27719_5_gram5_run96_eq)))

private def box27719_5_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_5_gram5_run96 0 0 0 6 (83943763105235) false).map Grid.toRows)
private def box27719_5_gram5_left : Option (Grid 12) := box27719_5_gram5_leftRows.map Grid.ofRows
private theorem box27719_5_gram5_left_eq : splitChild? row27719Orientation.signs box27719_5_gram5_run96 0 0 0 6 (83943763105235) false = box27719_5_gram5_left := by decide +kernel

private def box27719_5_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_5_gram5_run96 0 0 0 6 (83943763105235) true).map Grid.toRows)
private def box27719_5_gram5_right : Option (Grid 12) := box27719_5_gram5_rightRows.map Grid.ofRows
private theorem box27719_5_gram5_right_eq : splitChild? row27719Orientation.signs box27719_5_gram5_run96 0 0 0 6 (83943763105235) true = box27719_5_gram5_right := by decide +kernel

private def box27719_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_5_gram5_left.bind (run row27719Orientation.signs 11 0xb182813282b1b281b2618231b1608160216061203210))).map Grid.toRows)
private def box27719_5_gram6_run0 : Option (Grid 12) := box27719_5_gram6_run0Rows.map Grid.ofRows
private theorem box27719_5_gram6_run0_eq : (box27719_5_gram5_left.bind (run row27719Orientation.signs 11 0xb182813282b1b281b2618231b1608160216061203210)) = box27719_5_gram6_run0 := by decide +kernel

private theorem box27719_5_gram6_run : box27719_5_gram5_left.bind (run row27719Orientation.signs 11 0xb182813282b1b281b2618231b1608160216061203210) = box27719_5_gram6_run0 :=
  box27719_5_gram6_run0_eq

def box27719_5_gram6 : Tree 12 := .close 11 0xb182813282b1b281b2618231b1608160216061203210
private theorem box27719_5_gram6_checked : box27719_5_gram6.checkToFrom row27719Orientation.signs (fun _ => false) box27719_5_gram5_left = true :=
  Tree.checkToFrom_close_eq box27719_5_gram6_run (by decide +kernel)

private def box27719_5_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_5_gram5_right.bind (run row27719Orientation.signs 24 0x30414031432143502130321042a7a486a274a263a65364b154b142b140b1506154908460216021306420612063103210))).map Grid.toRows)
private def box27719_5_gram7_run0 : Option (Grid 12) := box27719_5_gram7_run0Rows.map Grid.ofRows
private theorem box27719_5_gram7_run0_eq : (box27719_5_gram5_right.bind (run row27719Orientation.signs 24 0x30414031432143502130321042a7a486a274a263a65364b154b142b140b1506154908460216021306420612063103210)) = box27719_5_gram7_run0 := by decide +kernel

private theorem box27719_5_gram7_run : box27719_5_gram5_right.bind (run row27719Orientation.signs 24 0x30414031432143502130321042a7a486a274a263a65364b154b142b140b1506154908460216021306420612063103210) = box27719_5_gram7_run0 :=
  box27719_5_gram7_run0_eq

def box27719_5_gram7 : Tree 12 := .close 24 0x30414031432143502130321042a7a486a274a263a65364b154b142b140b1506154908460216021306420612063103210
private theorem box27719_5_gram7_checked : box27719_5_gram7.checkToFrom row27719Orientation.signs (fun _ => false) box27719_5_gram5_right = true :=
  Tree.checkToFrom_close_eq box27719_5_gram7_run (by decide +kernel)

def box27719_5_gram5 : Tree 12 := .split 120 0x42a7a486b165b0656083a26384b164b140b15061b49021602130632061206410321063b9a386b165b065b083608380b140b15061b32121609650213063206120321063b9b165b0656083a653b2615061216096502130632061203210608350612160213063206120321063b960832160965021306320321063b9b16560835061b32121609650213063206120321063b9608363815061b321216096502130632061203210b16560836381b26150616451549021608230213063206120b210321084b9b165b0656083638180615061216021306320612032106021b4902160213061203210b06550616021213032102160 0 6 (83943763105235) box27719_5_gram6 box27719_5_gram7
private theorem box27719_5_gram5_checked : box27719_5_gram5.checkToFrom row27719Orientation.signs (fun _ => false) box27719_5_gram1_right = true :=
  Tree.checkToFrom_split_eq box27719_5_gram5_run box27719_5_gram5_left_eq box27719_5_gram5_right_eq box27719_5_gram6_checked box27719_5_gram7_checked

def box27719_5_gram1 : Tree 12 := .split 0 0x0 1 6 (114756288986714) box27719_5_gram2 box27719_5_gram5
theorem box27719_5_gram1_checked : box27719_5_gram1.checkToFrom row27719Orientation.signs (fun _ => false) box27719_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box27719_5_gram1_run box27719_5_gram1_left_eq box27719_5_gram1_right_eq box27719_5_gram2_checked box27719_5_gram5_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
