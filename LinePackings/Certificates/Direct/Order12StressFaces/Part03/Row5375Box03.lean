module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part03.Row5375Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part03.Row5375Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 5375 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box5375_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row5375Pattern row5375Cuts (204896190859312, 205265626766245)))).map Grid.toRows)
private def box5375_3_start : Option (Grid 12) := box5375_3_startRows.map Grid.ofRows
private theorem box5375_3_start_eq : (some (angleStart row5375Pattern row5375Cuts (204896190859312, 205265626766245))) = box5375_3_start := by decide +kernel

private def box5375_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_3_start.bind (run row5375Orientation.signs 8 0x326121303210b4a8ba87a194b073516332614031213051203210))).map Grid.toRows)
private def box5375_3_gram0_run0 : Option (Grid 12) := box5375_3_gram0_run0Rows.map Grid.ofRows
private theorem box5375_3_gram0_run0_eq : (box5375_3_start.bind (run row5375Orientation.signs 8 0x326121303210b4a8ba87a194b073516332614031213051203210)) = box5375_3_gram0_run0 := by decide +kernel

private def box5375_3_gram0_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_3_gram0_run0.bind (run row5375Orientation.signs 5 0x326121303210b4a8ba87))).map Grid.toRows)
private def box5375_3_gram0_run8 : Option (Grid 12) := box5375_3_gram0_run8Rows.map Grid.ofRows
private theorem box5375_3_gram0_run8_eq : (box5375_3_gram0_run0.bind (run row5375Orientation.signs 5 0x326121303210b4a8ba87)) = box5375_3_gram0_run8 := by decide +kernel

private theorem box5375_3_gram0_run : box5375_3_start.bind (run row5375Orientation.signs 13 0x326121303210b4a8ba87a194b073516332614031213051203210) = box5375_3_gram0_run8 :=
  run_from_eq row5375Orientation.signs 8 5 0x326121303210b4a8ba87a194b073516332614031213051203210 box5375_3_gram0_run0_eq (box5375_3_gram0_run8_eq)

private def box5375_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_3_gram0_run8 0 0 6 8 (-111046945961444) false).map Grid.toRows)
private def box5375_3_gram0_left : Option (Grid 12) := box5375_3_gram0_leftRows.map Grid.ofRows
private theorem box5375_3_gram0_left_eq : splitChild? row5375Orientation.signs box5375_3_gram0_run8 0 0 6 8 (-111046945961444) false = box5375_3_gram0_left := by decide +kernel

private def box5375_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_3_gram0_run8 0 0 6 8 (-111046945961444) true).map Grid.toRows)
private def box5375_3_gram0_right : Option (Grid 12) := box5375_3_gram0_rightRows.map Grid.ofRows
private theorem box5375_3_gram0_right_eq : splitChild? row5375Orientation.signs box5375_3_gram0_run8 0 0 6 8 (-111046945961444) true = box5375_3_gram0_right := by decide +kernel

private def box5375_3_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_3_gram0_left.bind (run row5375Orientation.signs 8 0x7620b37676b360323210a687b3762130762032106032326121303210326121303210326121303210326121303210))).map Grid.toRows)
private def box5375_3_gram1_run0 : Option (Grid 12) := box5375_3_gram1_run0Rows.map Grid.ofRows
private theorem box5375_3_gram1_run0_eq : (box5375_3_gram0_left.bind (run row5375Orientation.signs 8 0x7620b37676b360323210a687b3762130762032106032326121303210326121303210326121303210326121303210)) = box5375_3_gram1_run0 := by decide +kernel

private def box5375_3_gram1_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_3_gram1_run0.bind (run row5375Orientation.signs 8 0x7620b37676b360323210a687b37621307620321060323261213032103261))).map Grid.toRows)
private def box5375_3_gram1_run8 : Option (Grid 12) := box5375_3_gram1_run8Rows.map Grid.ofRows
private theorem box5375_3_gram1_run8_eq : (box5375_3_gram1_run0.bind (run row5375Orientation.signs 8 0x7620b37676b360323210a687b37621307620321060323261213032103261)) = box5375_3_gram1_run8 := by decide +kernel

private def box5375_3_gram1_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_3_gram1_run8.bind (run row5375Orientation.signs 7 0x7620b37676b360323210a687b376))).map Grid.toRows)
private def box5375_3_gram1_run16 : Option (Grid 12) := box5375_3_gram1_run16Rows.map Grid.ofRows
private theorem box5375_3_gram1_run16_eq : (box5375_3_gram1_run8.bind (run row5375Orientation.signs 7 0x7620b37676b360323210a687b376)) = box5375_3_gram1_run16 := by decide +kernel

private theorem box5375_3_gram1_run : box5375_3_gram0_left.bind (run row5375Orientation.signs 23 0x7620b37676b360323210a687b3762130762032106032326121303210326121303210326121303210326121303210) = box5375_3_gram1_run16 :=
  run_from_eq row5375Orientation.signs 8 15 0x7620b37676b360323210a687b3762130762032106032326121303210326121303210326121303210326121303210 box5375_3_gram1_run0_eq (run_from_eq row5375Orientation.signs 8 7 0x7620b37676b360323210a687b37621307620321060323261213032103261 box5375_3_gram1_run8_eq (box5375_3_gram1_run16_eq))

private def box5375_3_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_3_gram1_run16 0 0 10 11 (-104613580356129) false).map Grid.toRows)
private def box5375_3_gram1_left : Option (Grid 12) := box5375_3_gram1_leftRows.map Grid.ofRows
private theorem box5375_3_gram1_left_eq : splitChild? row5375Orientation.signs box5375_3_gram1_run16 0 0 10 11 (-104613580356129) false = box5375_3_gram1_left := by decide +kernel

private def box5375_3_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_3_gram1_run16 0 0 10 11 (-104613580356129) true).map Grid.toRows)
private def box5375_3_gram1_right : Option (Grid 12) := box5375_3_gram1_rightRows.map Grid.ofRows
private theorem box5375_3_gram1_right_eq : splitChild? row5375Orientation.signs box5375_3_gram1_run16 0 0 10 11 (-104613580356129) true = box5375_3_gram1_right := by decide +kernel

private def box5375_3_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_3_gram1_left.bind (run row5375Orientation.signs 8 0x1043437240724352425132414310421074a8438742a55184817471634031a4b974a854a843b574a5ba84a4b9b4a9b5a8b4a8))).map Grid.toRows)
private def box5375_3_gram2_run0 : Option (Grid 12) := box5375_3_gram2_run0Rows.map Grid.ofRows
private theorem box5375_3_gram2_run0_eq : (box5375_3_gram1_left.bind (run row5375Orientation.signs 8 0x1043437240724352425132414310421074a8438742a55184817471634031a4b974a854a843b574a5ba84a4b9b4a9b5a8b4a8)) = box5375_3_gram2_run0 := by decide +kernel

private def box5375_3_gram2_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_3_gram2_run0.bind (run row5375Orientation.signs 8 0x1043437240724352425132414310421074a8438742a55184817471634031a4b974a8))).map Grid.toRows)
private def box5375_3_gram2_run8 : Option (Grid 12) := box5375_3_gram2_run8Rows.map Grid.ofRows
private theorem box5375_3_gram2_run8_eq : (box5375_3_gram2_run0.bind (run row5375Orientation.signs 8 0x1043437240724352425132414310421074a8438742a55184817471634031a4b974a8)) = box5375_3_gram2_run8 := by decide +kernel

private def box5375_3_gram2_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_3_gram2_run8.bind (run row5375Orientation.signs 8 0x1043437240724352425132414310421074a8))).map Grid.toRows)
private def box5375_3_gram2_run16 : Option (Grid 12) := box5375_3_gram2_run16Rows.map Grid.ofRows
private theorem box5375_3_gram2_run16_eq : (box5375_3_gram2_run8.bind (run row5375Orientation.signs 8 0x1043437240724352425132414310421074a8)) = box5375_3_gram2_run16 := by decide +kernel

private def box5375_3_gram2_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_3_gram2_run16.bind (run row5375Orientation.signs 1 0x1043))).map Grid.toRows)
private def box5375_3_gram2_run24 : Option (Grid 12) := box5375_3_gram2_run24Rows.map Grid.ofRows
private theorem box5375_3_gram2_run24_eq : (box5375_3_gram2_run16.bind (run row5375Orientation.signs 1 0x1043)) = box5375_3_gram2_run24 := by decide +kernel

private theorem box5375_3_gram2_run : box5375_3_gram1_left.bind (run row5375Orientation.signs 25 0x1043437240724352425132414310421074a8438742a55184817471634031a4b974a854a843b574a5ba84a4b9b4a9b5a8b4a8) = box5375_3_gram2_run24 :=
  run_from_eq row5375Orientation.signs 8 17 0x1043437240724352425132414310421074a8438742a55184817471634031a4b974a854a843b574a5ba84a4b9b4a9b5a8b4a8 box5375_3_gram2_run0_eq (run_from_eq row5375Orientation.signs 8 9 0x1043437240724352425132414310421074a8438742a55184817471634031a4b974a8 box5375_3_gram2_run8_eq (run_from_eq row5375Orientation.signs 8 1 0x1043437240724352425132414310421074a8 box5375_3_gram2_run16_eq (box5375_3_gram2_run24_eq)))

def box5375_3_gram2 : Tree 12 := .close 25 0x1043437240724352425132414310421074a8438742a55184817471634031a4b974a854a843b574a5ba84a4b9b4a9b5a8b4a8
private theorem box5375_3_gram2_checked : box5375_3_gram2.checkToFrom row5375Orientation.signs (fun _ => false) box5375_3_gram1_left = true :=
  Tree.checkToFrom_close_eq box5375_3_gram2_run (by decide +kernel)

private def box5375_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_3_gram1_right.bind (run row5375Orientation.signs 8 0x65a7768565a7768564a865a7a6b865b8b5a7))).map Grid.toRows)
private def box5375_3_gram3_run0 : Option (Grid 12) := box5375_3_gram3_run0Rows.map Grid.ofRows
private theorem box5375_3_gram3_run0_eq : (box5375_3_gram1_right.bind (run row5375Orientation.signs 8 0x65a7768565a7768564a865a7a6b865b8b5a7)) = box5375_3_gram3_run0 := by decide +kernel

private def box5375_3_gram3_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_3_gram3_run0.bind (run row5375Orientation.signs 1 0x65a7))).map Grid.toRows)
private def box5375_3_gram3_run8 : Option (Grid 12) := box5375_3_gram3_run8Rows.map Grid.ofRows
private theorem box5375_3_gram3_run8_eq : (box5375_3_gram3_run0.bind (run row5375Orientation.signs 1 0x65a7)) = box5375_3_gram3_run8 := by decide +kernel

private theorem box5375_3_gram3_run : box5375_3_gram1_right.bind (run row5375Orientation.signs 9 0x65a7768565a7768564a865a7a6b865b8b5a7) = box5375_3_gram3_run8 :=
  run_from_eq row5375Orientation.signs 8 1 0x65a7768565a7768564a865a7a6b865b8b5a7 box5375_3_gram3_run0_eq (box5375_3_gram3_run8_eq)

private def box5375_3_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_3_gram3_run8 0 0 6 8 (-158156286363845) false).map Grid.toRows)
private def box5375_3_gram3_left : Option (Grid 12) := box5375_3_gram3_leftRows.map Grid.ofRows
private theorem box5375_3_gram3_left_eq : splitChild? row5375Orientation.signs box5375_3_gram3_run8 0 0 6 8 (-158156286363845) false = box5375_3_gram3_left := by decide +kernel

private def box5375_3_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_3_gram3_run8 0 0 6 8 (-158156286363845) true).map Grid.toRows)
private def box5375_3_gram3_right : Option (Grid 12) := box5375_3_gram3_rightRows.map Grid.ofRows
private theorem box5375_3_gram3_right_eq : splitChild? row5375Orientation.signs box5375_3_gram3_run8 0 0 6 8 (-158156286363845) true = box5375_3_gram3_right := by decide +kernel

private def box5375_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_3_gram3_left.bind (run row5375Orientation.signs 3 0xa6b7a6877685))).map Grid.toRows)
private def box5375_3_gram4_run0 : Option (Grid 12) := box5375_3_gram4_run0Rows.map Grid.ofRows
private theorem box5375_3_gram4_run0_eq : (box5375_3_gram3_left.bind (run row5375Orientation.signs 3 0xa6b7a6877685)) = box5375_3_gram4_run0 := by decide +kernel

private theorem box5375_3_gram4_run : box5375_3_gram3_left.bind (run row5375Orientation.signs 3 0xa6b7a6877685) = box5375_3_gram4_run0 :=
  box5375_3_gram4_run0_eq

def box5375_3_gram4 : Tree 12 := .close 3 0xa6b7a6877685
private theorem box5375_3_gram4_checked : box5375_3_gram4.checkToFrom row5375Orientation.signs (fun _ => false) box5375_3_gram3_left = true :=
  Tree.checkToFrom_close_eq box5375_3_gram4_run (by decide +kernel)

private def box5375_3_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_3_gram3_right.bind (run row5375Orientation.signs 8 0xa075a0655064a06360724031431064b865a87685b46540655062a6b865b864b8b586a685))).map Grid.toRows)
private def box5375_3_gram5_run0 : Option (Grid 12) := box5375_3_gram5_run0Rows.map Grid.ofRows
private theorem box5375_3_gram5_run0_eq : (box5375_3_gram3_right.bind (run row5375Orientation.signs 8 0xa075a0655064a06360724031431064b865a87685b46540655062a6b865b864b8b586a685)) = box5375_3_gram5_run0 := by decide +kernel

private def box5375_3_gram5_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_3_gram5_run0.bind (run row5375Orientation.signs 8 0xa075a0655064a06360724031431064b865a87685))).map Grid.toRows)
private def box5375_3_gram5_run8 : Option (Grid 12) := box5375_3_gram5_run8Rows.map Grid.ofRows
private theorem box5375_3_gram5_run8_eq : (box5375_3_gram5_run0.bind (run row5375Orientation.signs 8 0xa075a0655064a06360724031431064b865a87685)) = box5375_3_gram5_run8 := by decide +kernel

private def box5375_3_gram5_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_3_gram5_run8.bind (run row5375Orientation.signs 2 0xa075a065))).map Grid.toRows)
private def box5375_3_gram5_run16 : Option (Grid 12) := box5375_3_gram5_run16Rows.map Grid.ofRows
private theorem box5375_3_gram5_run16_eq : (box5375_3_gram5_run8.bind (run row5375Orientation.signs 2 0xa075a065)) = box5375_3_gram5_run16 := by decide +kernel

private theorem box5375_3_gram5_run : box5375_3_gram3_right.bind (run row5375Orientation.signs 18 0xa075a0655064a06360724031431064b865a87685b46540655062a6b865b864b8b586a685) = box5375_3_gram5_run16 :=
  run_from_eq row5375Orientation.signs 8 10 0xa075a0655064a06360724031431064b865a87685b46540655062a6b865b864b8b586a685 box5375_3_gram5_run0_eq (run_from_eq row5375Orientation.signs 8 2 0xa075a0655064a06360724031431064b865a87685 box5375_3_gram5_run8_eq (box5375_3_gram5_run16_eq))

def box5375_3_gram5 : Tree 12 := .close 18 0xa075a0655064a06360724031431064b865a87685b46540655062a6b865b864b8b586a685
private theorem box5375_3_gram5_checked : box5375_3_gram5.checkToFrom row5375Orientation.signs (fun _ => false) box5375_3_gram3_right = true :=
  Tree.checkToFrom_close_eq box5375_3_gram5_run (by decide +kernel)

def box5375_3_gram3 : Tree 12 := .split 9 0x65a7768565a7768564a865a7a6b865b8b5a7 6 8 (-158156286363845) box5375_3_gram4 box5375_3_gram5
private theorem box5375_3_gram3_checked : box5375_3_gram3.checkToFrom row5375Orientation.signs (fun _ => false) box5375_3_gram1_right = true :=
  Tree.checkToFrom_split_eq box5375_3_gram3_run box5375_3_gram3_left_eq box5375_3_gram3_right_eq box5375_3_gram4_checked box5375_3_gram5_checked

def box5375_3_gram1 : Tree 12 := .split 23 0x7620b37676b360323210a687b3762130762032106032326121303210326121303210326121303210326121303210 10 11 (-104613580356129) box5375_3_gram2 box5375_3_gram3
private theorem box5375_3_gram1_checked : box5375_3_gram1.checkToFrom row5375Orientation.signs (fun _ => false) box5375_3_gram0_left = true :=
  Tree.checkToFrom_split_eq box5375_3_gram1_run box5375_3_gram1_left_eq box5375_3_gram1_right_eq box5375_3_gram2_checked box5375_3_gram3_checked

private def box5375_3_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_3_gram0_right.bind (run row5375Orientation.signs 8 0x7620b37676b365725062603276203210b3767163603221307620321076b3603232612130321032612130321032612130326121303210))).map Grid.toRows)
private def box5375_3_gram6_run0 : Option (Grid 12) := box5375_3_gram6_run0Rows.map Grid.ofRows
private theorem box5375_3_gram6_run0_eq : (box5375_3_gram0_right.bind (run row5375Orientation.signs 8 0x7620b37676b365725062603276203210b3767163603221307620321076b3603232612130321032612130321032612130326121303210)) = box5375_3_gram6_run0 := by decide +kernel

private def box5375_3_gram6_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_3_gram6_run0.bind (run row5375Orientation.signs 8 0x7620b37676b365725062603276203210b3767163603221307620321076b36032326121303210))).map Grid.toRows)
private def box5375_3_gram6_run8 : Option (Grid 12) := box5375_3_gram6_run8Rows.map Grid.ofRows
private theorem box5375_3_gram6_run8_eq : (box5375_3_gram6_run0.bind (run row5375Orientation.signs 8 0x7620b37676b365725062603276203210b3767163603221307620321076b36032326121303210)) = box5375_3_gram6_run8 := by decide +kernel

private def box5375_3_gram6_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_3_gram6_run8.bind (run row5375Orientation.signs 8 0x7620b37676b365725062603276203210b37671636032))).map Grid.toRows)
private def box5375_3_gram6_run16 : Option (Grid 12) := box5375_3_gram6_run16Rows.map Grid.ofRows
private theorem box5375_3_gram6_run16_eq : (box5375_3_gram6_run8.bind (run row5375Orientation.signs 8 0x7620b37676b365725062603276203210b37671636032)) = box5375_3_gram6_run16 := by decide +kernel

private def box5375_3_gram6_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_3_gram6_run16.bind (run row5375Orientation.signs 3 0x7620b37676b3))).map Grid.toRows)
private def box5375_3_gram6_run24 : Option (Grid 12) := box5375_3_gram6_run24Rows.map Grid.ofRows
private theorem box5375_3_gram6_run24_eq : (box5375_3_gram6_run16.bind (run row5375Orientation.signs 3 0x7620b37676b3)) = box5375_3_gram6_run24 := by decide +kernel

private theorem box5375_3_gram6_run : box5375_3_gram0_right.bind (run row5375Orientation.signs 27 0x7620b37676b365725062603276203210b3767163603221307620321076b3603232612130321032612130321032612130326121303210) = box5375_3_gram6_run24 :=
  run_from_eq row5375Orientation.signs 8 19 0x7620b37676b365725062603276203210b3767163603221307620321076b3603232612130321032612130321032612130326121303210 box5375_3_gram6_run0_eq (run_from_eq row5375Orientation.signs 8 11 0x7620b37676b365725062603276203210b3767163603221307620321076b36032326121303210 box5375_3_gram6_run8_eq (run_from_eq row5375Orientation.signs 8 3 0x7620b37676b365725062603276203210b37671636032 box5375_3_gram6_run16_eq (box5375_3_gram6_run24_eq)))

private def box5375_3_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_3_gram6_run24 0 0 10 11 (-104613580356129) false).map Grid.toRows)
private def box5375_3_gram6_left : Option (Grid 12) := box5375_3_gram6_leftRows.map Grid.ofRows
private theorem box5375_3_gram6_left_eq : splitChild? row5375Orientation.signs box5375_3_gram6_run24 0 0 10 11 (-104613580356129) false = box5375_3_gram6_left := by decide +kernel

private def box5375_3_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_3_gram6_run24 0 0 10 11 (-104613580356129) true).map Grid.toRows)
private def box5375_3_gram6_right : Option (Grid 12) := box5375_3_gram6_rightRows.map Grid.ofRows
private theorem box5375_3_gram6_right_eq : splitChild? row5375Orientation.signs box5375_3_gram6_run24 0 0 10 11 (-104613580356129) true = box5375_3_gram6_right := by decide +kernel

private def box5375_3_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_3_gram6_left.bind (run row5375Orientation.signs 8 0x1043437240724352425132414310421074a854a843874275518481744031a4b974a854a843b574a5ba84a4b9b4a9b5a8b4a8))).map Grid.toRows)
private def box5375_3_gram7_run0 : Option (Grid 12) := box5375_3_gram7_run0Rows.map Grid.ofRows
private theorem box5375_3_gram7_run0_eq : (box5375_3_gram6_left.bind (run row5375Orientation.signs 8 0x1043437240724352425132414310421074a854a843874275518481744031a4b974a854a843b574a5ba84a4b9b4a9b5a8b4a8)) = box5375_3_gram7_run0 := by decide +kernel

private def box5375_3_gram7_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_3_gram7_run0.bind (run row5375Orientation.signs 8 0x1043437240724352425132414310421074a854a843874275518481744031a4b974a8))).map Grid.toRows)
private def box5375_3_gram7_run8 : Option (Grid 12) := box5375_3_gram7_run8Rows.map Grid.ofRows
private theorem box5375_3_gram7_run8_eq : (box5375_3_gram7_run0.bind (run row5375Orientation.signs 8 0x1043437240724352425132414310421074a854a843874275518481744031a4b974a8)) = box5375_3_gram7_run8 := by decide +kernel

private def box5375_3_gram7_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_3_gram7_run8.bind (run row5375Orientation.signs 8 0x1043437240724352425132414310421074a8))).map Grid.toRows)
private def box5375_3_gram7_run16 : Option (Grid 12) := box5375_3_gram7_run16Rows.map Grid.ofRows
private theorem box5375_3_gram7_run16_eq : (box5375_3_gram7_run8.bind (run row5375Orientation.signs 8 0x1043437240724352425132414310421074a8)) = box5375_3_gram7_run16 := by decide +kernel

private def box5375_3_gram7_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_3_gram7_run16.bind (run row5375Orientation.signs 1 0x1043))).map Grid.toRows)
private def box5375_3_gram7_run24 : Option (Grid 12) := box5375_3_gram7_run24Rows.map Grid.ofRows
private theorem box5375_3_gram7_run24_eq : (box5375_3_gram7_run16.bind (run row5375Orientation.signs 1 0x1043)) = box5375_3_gram7_run24 := by decide +kernel

private theorem box5375_3_gram7_run : box5375_3_gram6_left.bind (run row5375Orientation.signs 25 0x1043437240724352425132414310421074a854a843874275518481744031a4b974a854a843b574a5ba84a4b9b4a9b5a8b4a8) = box5375_3_gram7_run24 :=
  run_from_eq row5375Orientation.signs 8 17 0x1043437240724352425132414310421074a854a843874275518481744031a4b974a854a843b574a5ba84a4b9b4a9b5a8b4a8 box5375_3_gram7_run0_eq (run_from_eq row5375Orientation.signs 8 9 0x1043437240724352425132414310421074a854a843874275518481744031a4b974a8 box5375_3_gram7_run8_eq (run_from_eq row5375Orientation.signs 8 1 0x1043437240724352425132414310421074a8 box5375_3_gram7_run16_eq (box5375_3_gram7_run24_eq)))

def box5375_3_gram7 : Tree 12 := .close 25 0x1043437240724352425132414310421074a854a843874275518481744031a4b974a854a843b574a5ba84a4b9b4a9b5a8b4a8
private theorem box5375_3_gram7_checked : box5375_3_gram7.checkToFrom row5375Orientation.signs (fun _ => false) box5375_3_gram6_left = true :=
  Tree.checkToFrom_close_eq box5375_3_gram7_run (by decide +kernel)

private theorem box5375_3_gram8_run : box5375_3_gram6_right.bind (run row5375Orientation.signs 0 0x0) = box5375_3_gram6_right :=
  run_from_zero row5375Orientation.signs 0 box5375_3_gram6_right

private def box5375_3_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_3_gram6_right 0 0 6 8 (-63937605559043) false).map Grid.toRows)
private def box5375_3_gram8_left : Option (Grid 12) := box5375_3_gram8_leftRows.map Grid.ofRows
private theorem box5375_3_gram8_left_eq : splitChild? row5375Orientation.signs box5375_3_gram6_right 0 0 6 8 (-63937605559043) false = box5375_3_gram8_left := by decide +kernel

private def box5375_3_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_3_gram6_right 0 0 6 8 (-63937605559043) true).map Grid.toRows)
private def box5375_3_gram8_right : Option (Grid 12) := box5375_3_gram8_rightRows.map Grid.ofRows
private theorem box5375_3_gram8_right_eq : splitChild? row5375Orientation.signs box5375_3_gram6_right 0 0 6 8 (-63937605559043) true = box5375_3_gram8_right := by decide +kernel

private def box5375_3_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_3_gram8_left.bind (run row5375Orientation.signs 1 0xa687))).map Grid.toRows)
private def box5375_3_gram9_run0 : Option (Grid 12) := box5375_3_gram9_run0Rows.map Grid.ofRows
private theorem box5375_3_gram9_run0_eq : (box5375_3_gram8_left.bind (run row5375Orientation.signs 1 0xa687)) = box5375_3_gram9_run0 := by decide +kernel

private theorem box5375_3_gram9_run : box5375_3_gram8_left.bind (run row5375Orientation.signs 1 0xa687) = box5375_3_gram9_run0 :=
  box5375_3_gram9_run0_eq

private def box5375_3_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_3_gram9_run0 0 0 10 11 (-60720922756386) false).map Grid.toRows)
private def box5375_3_gram9_left : Option (Grid 12) := box5375_3_gram9_leftRows.map Grid.ofRows
private theorem box5375_3_gram9_left_eq : splitChild? row5375Orientation.signs box5375_3_gram9_run0 0 0 10 11 (-60720922756386) false = box5375_3_gram9_left := by decide +kernel

private def box5375_3_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_3_gram9_run0 0 0 10 11 (-60720922756386) true).map Grid.toRows)
private def box5375_3_gram9_right : Option (Grid 12) := box5375_3_gram9_rightRows.map Grid.ofRows
private theorem box5375_3_gram9_right_eq : splitChild? row5375Orientation.signs box5375_3_gram9_run0 0 0 10 11 (-60720922756386) true = box5375_3_gram9_right := by decide +kernel

private def box5375_3_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_3_gram9_left.bind (run row5375Orientation.signs 8 0xb075b084b453405343515341803183705187b08781a68075a154a173715380625130a6b8a3b783b782b5a68551625062a4b965b8b7a8b5a8b4a8b5a7))).map Grid.toRows)
private def box5375_3_gram10_run0 : Option (Grid 12) := box5375_3_gram10_run0Rows.map Grid.ofRows
private theorem box5375_3_gram10_run0_eq : (box5375_3_gram9_left.bind (run row5375Orientation.signs 8 0xb075b084b453405343515341803183705187b08781a68075a154a173715380625130a6b8a3b783b782b5a68551625062a4b965b8b7a8b5a8b4a8b5a7)) = box5375_3_gram10_run0 := by decide +kernel

private def box5375_3_gram10_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_3_gram10_run0.bind (run row5375Orientation.signs 8 0xb075b084b453405343515341803183705187b08781a68075a154a173715380625130a6b8a3b783b782b5a685))).map Grid.toRows)
private def box5375_3_gram10_run8 : Option (Grid 12) := box5375_3_gram10_run8Rows.map Grid.ofRows
private theorem box5375_3_gram10_run8_eq : (box5375_3_gram10_run0.bind (run row5375Orientation.signs 8 0xb075b084b453405343515341803183705187b08781a68075a154a173715380625130a6b8a3b783b782b5a685)) = box5375_3_gram10_run8 := by decide +kernel

private def box5375_3_gram10_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_3_gram10_run8.bind (run row5375Orientation.signs 8 0xb075b084b453405343515341803183705187b08781a68075a154a173))).map Grid.toRows)
private def box5375_3_gram10_run16 : Option (Grid 12) := box5375_3_gram10_run16Rows.map Grid.ofRows
private theorem box5375_3_gram10_run16_eq : (box5375_3_gram10_run8.bind (run row5375Orientation.signs 8 0xb075b084b453405343515341803183705187b08781a68075a154a173)) = box5375_3_gram10_run16 := by decide +kernel

private def box5375_3_gram10_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_3_gram10_run16.bind (run row5375Orientation.signs 6 0xb075b084b453405343515341))).map Grid.toRows)
private def box5375_3_gram10_run24 : Option (Grid 12) := box5375_3_gram10_run24Rows.map Grid.ofRows
private theorem box5375_3_gram10_run24_eq : (box5375_3_gram10_run16.bind (run row5375Orientation.signs 6 0xb075b084b453405343515341)) = box5375_3_gram10_run24 := by decide +kernel

private theorem box5375_3_gram10_run : box5375_3_gram9_left.bind (run row5375Orientation.signs 30 0xb075b084b453405343515341803183705187b08781a68075a154a173715380625130a6b8a3b783b782b5a68551625062a4b965b8b7a8b5a8b4a8b5a7) = box5375_3_gram10_run24 :=
  run_from_eq row5375Orientation.signs 8 22 0xb075b084b453405343515341803183705187b08781a68075a154a173715380625130a6b8a3b783b782b5a68551625062a4b965b8b7a8b5a8b4a8b5a7 box5375_3_gram10_run0_eq (run_from_eq row5375Orientation.signs 8 14 0xb075b084b453405343515341803183705187b08781a68075a154a173715380625130a6b8a3b783b782b5a685 box5375_3_gram10_run8_eq (run_from_eq row5375Orientation.signs 8 6 0xb075b084b453405343515341803183705187b08781a68075a154a173 box5375_3_gram10_run16_eq (box5375_3_gram10_run24_eq)))

def box5375_3_gram10 : Tree 12 := .close 30 0xb075b084b453405343515341803183705187b08781a68075a154a173715380625130a6b8a3b783b782b5a68551625062a4b965b8b7a8b5a8b4a8b5a7
private theorem box5375_3_gram10_checked : box5375_3_gram10.checkToFrom row5375Orientation.signs (fun _ => false) box5375_3_gram9_left = true :=
  Tree.checkToFrom_close_eq box5375_3_gram10_run (by decide +kernel)

private def box5375_3_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_3_gram9_right.bind (run row5375Orientation.signs 8 0x315051305310518781a6a685a153715351625062605265b8b5a8a3b7b5a7))).map Grid.toRows)
private def box5375_3_gram11_run0 : Option (Grid 12) := box5375_3_gram11_run0Rows.map Grid.ofRows
private theorem box5375_3_gram11_run0_eq : (box5375_3_gram9_right.bind (run row5375Orientation.signs 8 0x315051305310518781a6a685a153715351625062605265b8b5a8a3b7b5a7)) = box5375_3_gram11_run0 := by decide +kernel

private def box5375_3_gram11_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_3_gram11_run0.bind (run row5375Orientation.signs 7 0x315051305310518781a6a685a153))).map Grid.toRows)
private def box5375_3_gram11_run8 : Option (Grid 12) := box5375_3_gram11_run8Rows.map Grid.ofRows
private theorem box5375_3_gram11_run8_eq : (box5375_3_gram11_run0.bind (run row5375Orientation.signs 7 0x315051305310518781a6a685a153)) = box5375_3_gram11_run8 := by decide +kernel

private theorem box5375_3_gram11_run : box5375_3_gram9_right.bind (run row5375Orientation.signs 15 0x315051305310518781a6a685a153715351625062605265b8b5a8a3b7b5a7) = box5375_3_gram11_run8 :=
  run_from_eq row5375Orientation.signs 8 7 0x315051305310518781a6a685a153715351625062605265b8b5a8a3b7b5a7 box5375_3_gram11_run0_eq (box5375_3_gram11_run8_eq)

def box5375_3_gram11 : Tree 12 := .close 15 0x315051305310518781a6a685a153715351625062605265b8b5a8a3b7b5a7
private theorem box5375_3_gram11_checked : box5375_3_gram11.checkToFrom row5375Orientation.signs (fun _ => false) box5375_3_gram9_right = true :=
  Tree.checkToFrom_close_eq box5375_3_gram11_run (by decide +kernel)

def box5375_3_gram9 : Tree 12 := .split 1 0xa687 10 11 (-60720922756386) box5375_3_gram10 box5375_3_gram11
private theorem box5375_3_gram9_checked : box5375_3_gram9.checkToFrom row5375Orientation.signs (fun _ => false) box5375_3_gram8_left = true :=
  Tree.checkToFrom_split_eq box5375_3_gram9_run box5375_3_gram9_left_eq box5375_3_gram9_right_eq box5375_3_gram10_checked box5375_3_gram11_checked

private def box5375_3_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_3_gram8_right.bind (run row5375Orientation.signs 1 0x8261))).map Grid.toRows)
private def box5375_3_gram12_run0 : Option (Grid 12) := box5375_3_gram12_run0Rows.map Grid.ofRows
private theorem box5375_3_gram12_run0_eq : (box5375_3_gram8_right.bind (run row5375Orientation.signs 1 0x8261)) = box5375_3_gram12_run0 := by decide +kernel

private theorem box5375_3_gram12_run : box5375_3_gram8_right.bind (run row5375Orientation.signs 1 0x8261) = box5375_3_gram12_run0 :=
  box5375_3_gram12_run0_eq

private def box5375_3_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_3_gram12_run0 0 0 10 11 (-60720922756386) false).map Grid.toRows)
private def box5375_3_gram12_left : Option (Grid 12) := box5375_3_gram12_leftRows.map Grid.ofRows
private theorem box5375_3_gram12_left_eq : splitChild? row5375Orientation.signs box5375_3_gram12_run0 0 0 10 11 (-60720922756386) false = box5375_3_gram12_left := by decide +kernel

private def box5375_3_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_3_gram12_run0 0 0 10 11 (-60720922756386) true).map Grid.toRows)
private def box5375_3_gram12_right : Option (Grid 12) := box5375_3_gram12_rightRows.map Grid.ofRows
private theorem box5375_3_gram12_right_eq : splitChild? row5375Orientation.signs box5375_3_gram12_run0 0 0 10 11 (-60720922756386) true = box5375_3_gram12_right := by decide +kernel

private def box5375_3_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_3_gram12_left.bind (run row5375Orientation.signs 8 0x816296b782b597baa4b9b7a8b5a8b4a8b5a7))).map Grid.toRows)
private def box5375_3_gram13_run0 : Option (Grid 12) := box5375_3_gram13_run0Rows.map Grid.ofRows
private theorem box5375_3_gram13_run0_eq : (box5375_3_gram12_left.bind (run row5375Orientation.signs 8 0x816296b782b597baa4b9b7a8b5a8b4a8b5a7)) = box5375_3_gram13_run0 := by decide +kernel

private def box5375_3_gram13_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_3_gram13_run0.bind (run row5375Orientation.signs 1 0x8162))).map Grid.toRows)
private def box5375_3_gram13_run8 : Option (Grid 12) := box5375_3_gram13_run8Rows.map Grid.ofRows
private theorem box5375_3_gram13_run8_eq : (box5375_3_gram13_run0.bind (run row5375Orientation.signs 1 0x8162)) = box5375_3_gram13_run8 := by decide +kernel

private theorem box5375_3_gram13_run : box5375_3_gram12_left.bind (run row5375Orientation.signs 9 0x816296b782b597baa4b9b7a8b5a8b4a8b5a7) = box5375_3_gram13_run8 :=
  run_from_eq row5375Orientation.signs 8 1 0x816296b782b597baa4b9b7a8b5a8b4a8b5a7 box5375_3_gram13_run0_eq (box5375_3_gram13_run8_eq)

private def box5375_3_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_3_gram13_run8 0 0 6 8 (-40382935357843) false).map Grid.toRows)
private def box5375_3_gram13_left : Option (Grid 12) := box5375_3_gram13_leftRows.map Grid.ofRows
private theorem box5375_3_gram13_left_eq : splitChild? row5375Orientation.signs box5375_3_gram13_run8 0 0 6 8 (-40382935357843) false = box5375_3_gram13_left := by decide +kernel

private def box5375_3_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_3_gram13_run8 0 0 6 8 (-40382935357843) true).map Grid.toRows)
private def box5375_3_gram13_right : Option (Grid 12) := box5375_3_gram13_rightRows.map Grid.ofRows
private theorem box5375_3_gram13_right_eq : splitChild? row5375Orientation.signs box5375_3_gram13_run8 0 0 6 8 (-40382935357843) true = box5375_3_gram13_right := by decide +kernel

private def box5375_3_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_3_gram13_left.bind (run row5375Orientation.signs 8 0x512091b750b7b184b1628162b0628265516365b8b186b28581628261))).map Grid.toRows)
private def box5375_3_gram14_run0 : Option (Grid 12) := box5375_3_gram14_run0Rows.map Grid.ofRows
private theorem box5375_3_gram14_run0_eq : (box5375_3_gram13_left.bind (run row5375Orientation.signs 8 0x512091b750b7b184b1628162b0628265516365b8b186b28581628261)) = box5375_3_gram14_run0 := by decide +kernel

private def box5375_3_gram14_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_3_gram14_run0.bind (run row5375Orientation.signs 6 0x512091b750b7b184b1628162))).map Grid.toRows)
private def box5375_3_gram14_run8 : Option (Grid 12) := box5375_3_gram14_run8Rows.map Grid.ofRows
private theorem box5375_3_gram14_run8_eq : (box5375_3_gram14_run0.bind (run row5375Orientation.signs 6 0x512091b750b7b184b1628162)) = box5375_3_gram14_run8 := by decide +kernel

private theorem box5375_3_gram14_run : box5375_3_gram13_left.bind (run row5375Orientation.signs 14 0x512091b750b7b184b1628162b0628265516365b8b186b28581628261) = box5375_3_gram14_run8 :=
  run_from_eq row5375Orientation.signs 8 6 0x512091b750b7b184b1628162b0628265516365b8b186b28581628261 box5375_3_gram14_run0_eq (box5375_3_gram14_run8_eq)

private def box5375_3_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_3_gram14_run8 0 0 10 11 (-82667251556258) false).map Grid.toRows)
private def box5375_3_gram14_left : Option (Grid 12) := box5375_3_gram14_leftRows.map Grid.ofRows
private theorem box5375_3_gram14_left_eq : splitChild? row5375Orientation.signs box5375_3_gram14_run8 0 0 10 11 (-82667251556258) false = box5375_3_gram14_left := by decide +kernel

private def box5375_3_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_3_gram14_run8 0 0 10 11 (-82667251556258) true).map Grid.toRows)
private def box5375_3_gram14_right : Option (Grid 12) := box5375_3_gram14_rightRows.map Grid.ofRows
private theorem box5375_3_gram14_right_eq : splitChild? row5375Orientation.signs box5375_3_gram14_run8 0 0 10 11 (-82667251556258) true = box5375_3_gram14_right := by decide +kernel

private def box5375_3_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_3_gram14_left.bind (run row5375Orientation.signs 4 0x312021b6b184b4a8))).map Grid.toRows)
private def box5375_3_gram15_run0 : Option (Grid 12) := box5375_3_gram15_run0Rows.map Grid.ofRows
private theorem box5375_3_gram15_run0_eq : (box5375_3_gram14_left.bind (run row5375Orientation.signs 4 0x312021b6b184b4a8)) = box5375_3_gram15_run0 := by decide +kernel

private theorem box5375_3_gram15_run : box5375_3_gram14_left.bind (run row5375Orientation.signs 4 0x312021b6b184b4a8) = box5375_3_gram15_run0 :=
  box5375_3_gram15_run0_eq

def box5375_3_gram15 : Tree 12 := .close 4 0x312021b6b184b4a8
private theorem box5375_3_gram15_checked : box5375_3_gram15.checkToFrom row5375Orientation.signs (fun _ => false) box5375_3_gram14_left = true :=
  Tree.checkToFrom_close_eq box5375_3_gram15_run (by decide +kernel)

private def box5375_3_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_3_gram14_right.bind (run row5375Orientation.signs 7 0xb1949154516295ba65b8b5a8b4a8))).map Grid.toRows)
private def box5375_3_gram16_run0 : Option (Grid 12) := box5375_3_gram16_run0Rows.map Grid.ofRows
private theorem box5375_3_gram16_run0_eq : (box5375_3_gram14_right.bind (run row5375Orientation.signs 7 0xb1949154516295ba65b8b5a8b4a8)) = box5375_3_gram16_run0 := by decide +kernel

private theorem box5375_3_gram16_run : box5375_3_gram14_right.bind (run row5375Orientation.signs 7 0xb1949154516295ba65b8b5a8b4a8) = box5375_3_gram16_run0 :=
  box5375_3_gram16_run0_eq

def box5375_3_gram16 : Tree 12 := .close 7 0xb1949154516295ba65b8b5a8b4a8
private theorem box5375_3_gram16_checked : box5375_3_gram16.checkToFrom row5375Orientation.signs (fun _ => false) box5375_3_gram14_right = true :=
  Tree.checkToFrom_close_eq box5375_3_gram16_run (by decide +kernel)

def box5375_3_gram14 : Tree 12 := .split 14 0x512091b750b7b184b1628162b0628265516365b8b186b28581628261 10 11 (-82667251556258) box5375_3_gram15 box5375_3_gram16
private theorem box5375_3_gram14_checked : box5375_3_gram14.checkToFrom row5375Orientation.signs (fun _ => false) box5375_3_gram13_left = true :=
  Tree.checkToFrom_split_eq box5375_3_gram14_run box5375_3_gram14_left_eq box5375_3_gram14_right_eq box5375_3_gram15_checked box5375_3_gram16_checked

private def box5375_3_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_3_gram13_right.bind (run row5375Orientation.signs 8 0xb1a9a1b6a186b1949184a154a1739172b1628162514242512130512042b8a3b792b732b750b7a687b37676858265b072b062a6b865b898b692b6b286b186a6858261))).map Grid.toRows)
private def box5375_3_gram17_run0 : Option (Grid 12) := box5375_3_gram17_run0Rows.map Grid.ofRows
private theorem box5375_3_gram17_run0_eq : (box5375_3_gram13_right.bind (run row5375Orientation.signs 8 0xb1a9a1b6a186b1949184a154a1739172b1628162514242512130512042b8a3b792b732b750b7a687b37676858265b072b062a6b865b898b692b6b286b186a6858261)) = box5375_3_gram17_run0 := by decide +kernel

private def box5375_3_gram17_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_3_gram17_run0.bind (run row5375Orientation.signs 8 0xb1a9a1b6a186b1949184a154a1739172b1628162514242512130512042b8a3b792b732b750b7a687b37676858265b072b062))).map Grid.toRows)
private def box5375_3_gram17_run8 : Option (Grid 12) := box5375_3_gram17_run8Rows.map Grid.ofRows
private theorem box5375_3_gram17_run8_eq : (box5375_3_gram17_run0.bind (run row5375Orientation.signs 8 0xb1a9a1b6a186b1949184a154a1739172b1628162514242512130512042b8a3b792b732b750b7a687b37676858265b072b062)) = box5375_3_gram17_run8 := by decide +kernel

private def box5375_3_gram17_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_3_gram17_run8.bind (run row5375Orientation.signs 8 0xb1a9a1b6a186b1949184a154a1739172b1628162514242512130512042b8a3b792b7))).map Grid.toRows)
private def box5375_3_gram17_run16 : Option (Grid 12) := box5375_3_gram17_run16Rows.map Grid.ofRows
private theorem box5375_3_gram17_run16_eq : (box5375_3_gram17_run8.bind (run row5375Orientation.signs 8 0xb1a9a1b6a186b1949184a154a1739172b1628162514242512130512042b8a3b792b7)) = box5375_3_gram17_run16 := by decide +kernel

private def box5375_3_gram17_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_3_gram17_run16.bind (run row5375Orientation.signs 8 0xb1a9a1b6a186b1949184a154a1739172b162))).map Grid.toRows)
private def box5375_3_gram17_run24 : Option (Grid 12) := box5375_3_gram17_run24Rows.map Grid.ofRows
private theorem box5375_3_gram17_run24_eq : (box5375_3_gram17_run16.bind (run row5375Orientation.signs 8 0xb1a9a1b6a186b1949184a154a1739172b162)) = box5375_3_gram17_run24 := by decide +kernel

private def box5375_3_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_3_gram17_run24.bind (run row5375Orientation.signs 1 0xb1a9))).map Grid.toRows)
private def box5375_3_gram17_run32 : Option (Grid 12) := box5375_3_gram17_run32Rows.map Grid.ofRows
private theorem box5375_3_gram17_run32_eq : (box5375_3_gram17_run24.bind (run row5375Orientation.signs 1 0xb1a9)) = box5375_3_gram17_run32 := by decide +kernel

private theorem box5375_3_gram17_run : box5375_3_gram13_right.bind (run row5375Orientation.signs 33 0xb1a9a1b6a186b1949184a154a1739172b1628162514242512130512042b8a3b792b732b750b7a687b37676858265b072b062a6b865b898b692b6b286b186a6858261) = box5375_3_gram17_run32 :=
  run_from_eq row5375Orientation.signs 8 25 0xb1a9a1b6a186b1949184a154a1739172b1628162514242512130512042b8a3b792b732b750b7a687b37676858265b072b062a6b865b898b692b6b286b186a6858261 box5375_3_gram17_run0_eq (run_from_eq row5375Orientation.signs 8 17 0xb1a9a1b6a186b1949184a154a1739172b1628162514242512130512042b8a3b792b732b750b7a687b37676858265b072b062 box5375_3_gram17_run8_eq (run_from_eq row5375Orientation.signs 8 9 0xb1a9a1b6a186b1949184a154a1739172b1628162514242512130512042b8a3b792b7 box5375_3_gram17_run16_eq (run_from_eq row5375Orientation.signs 8 1 0xb1a9a1b6a186b1949184a154a1739172b162 box5375_3_gram17_run24_eq (box5375_3_gram17_run32_eq))))

def box5375_3_gram17 : Tree 12 := .close 33 0xb1a9a1b6a186b1949184a154a1739172b1628162514242512130512042b8a3b792b732b750b7a687b37676858265b072b062a6b865b898b692b6b286b186a6858261
private theorem box5375_3_gram17_checked : box5375_3_gram17.checkToFrom row5375Orientation.signs (fun _ => false) box5375_3_gram13_right = true :=
  Tree.checkToFrom_close_eq box5375_3_gram17_run (by decide +kernel)

def box5375_3_gram13 : Tree 12 := .split 9 0x816296b782b597baa4b9b7a8b5a8b4a8b5a7 6 8 (-40382935357843) box5375_3_gram14 box5375_3_gram17
private theorem box5375_3_gram13_checked : box5375_3_gram13.checkToFrom row5375Orientation.signs (fun _ => false) box5375_3_gram12_left = true :=
  Tree.checkToFrom_split_eq box5375_3_gram13_run box5375_3_gram13_left_eq box5375_3_gram13_right_eq box5375_3_gram14_checked box5375_3_gram17_checked

private def box5375_3_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_3_gram12_right.bind (run row5375Orientation.signs 8 0x321021b6b184816282b5b495b285b5a8b5a7))).map Grid.toRows)
private def box5375_3_gram18_run0 : Option (Grid 12) := box5375_3_gram18_run0Rows.map Grid.ofRows
private theorem box5375_3_gram18_run0_eq : (box5375_3_gram12_right.bind (run row5375Orientation.signs 8 0x321021b6b184816282b5b495b285b5a8b5a7)) = box5375_3_gram18_run0 := by decide +kernel

private def box5375_3_gram18_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_3_gram18_run0.bind (run row5375Orientation.signs 1 0x3210))).map Grid.toRows)
private def box5375_3_gram18_run8 : Option (Grid 12) := box5375_3_gram18_run8Rows.map Grid.ofRows
private theorem box5375_3_gram18_run8_eq : (box5375_3_gram18_run0.bind (run row5375Orientation.signs 1 0x3210)) = box5375_3_gram18_run8 := by decide +kernel

private theorem box5375_3_gram18_run : box5375_3_gram12_right.bind (run row5375Orientation.signs 9 0x321021b6b184816282b5b495b285b5a8b5a7) = box5375_3_gram18_run8 :=
  run_from_eq row5375Orientation.signs 8 1 0x321021b6b184816282b5b495b285b5a8b5a7 box5375_3_gram18_run0_eq (box5375_3_gram18_run8_eq)

def box5375_3_gram18 : Tree 12 := .close 9 0x321021b6b184816282b5b495b285b5a8b5a7
private theorem box5375_3_gram18_checked : box5375_3_gram18.checkToFrom row5375Orientation.signs (fun _ => false) box5375_3_gram12_right = true :=
  Tree.checkToFrom_close_eq box5375_3_gram18_run (by decide +kernel)

def box5375_3_gram12 : Tree 12 := .split 1 0x8261 10 11 (-60720922756386) box5375_3_gram13 box5375_3_gram18
private theorem box5375_3_gram12_checked : box5375_3_gram12.checkToFrom row5375Orientation.signs (fun _ => false) box5375_3_gram8_right = true :=
  Tree.checkToFrom_split_eq box5375_3_gram12_run box5375_3_gram12_left_eq box5375_3_gram12_right_eq box5375_3_gram13_checked box5375_3_gram18_checked

def box5375_3_gram8 : Tree 12 := .split 0 0x0 6 8 (-63937605559043) box5375_3_gram9 box5375_3_gram12
private theorem box5375_3_gram8_checked : box5375_3_gram8.checkToFrom row5375Orientation.signs (fun _ => false) box5375_3_gram6_right = true :=
  Tree.checkToFrom_split_eq box5375_3_gram8_run box5375_3_gram8_left_eq box5375_3_gram8_right_eq box5375_3_gram9_checked box5375_3_gram12_checked

def box5375_3_gram6 : Tree 12 := .split 27 0x7620b37676b365725062603276203210b3767163603221307620321076b3603232612130321032612130321032612130326121303210 10 11 (-104613580356129) box5375_3_gram7 box5375_3_gram8
private theorem box5375_3_gram6_checked : box5375_3_gram6.checkToFrom row5375Orientation.signs (fun _ => false) box5375_3_gram0_right = true :=
  Tree.checkToFrom_split_eq box5375_3_gram6_run box5375_3_gram6_left_eq box5375_3_gram6_right_eq box5375_3_gram7_checked box5375_3_gram8_checked

def box5375_3_gram0 : Tree 12 := .split 13 0x326121303210b4a8ba87a194b073516332614031213051203210 6 8 (-111046945961444) box5375_3_gram1 box5375_3_gram6
private theorem box5375_3_gram0_checked : box5375_3_gram0.checkToFrom row5375Orientation.signs (fun _ => false) box5375_3_start = true :=
  Tree.checkToFrom_split_eq box5375_3_gram0_run box5375_3_gram0_left_eq box5375_3_gram0_right_eq box5375_3_gram1_checked box5375_3_gram6_checked

def box5375_3 : CoherenceTree 12 := .box box5375_3_gram0

theorem box5375_3_checked : box5375_3.withAngles row5375Pattern row5375Orientation.signs row5375Cuts
    (fun _ _ => false) (204896190859312, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row5375Pattern) (s := row5375Orientation.signs) (cuts := row5375Cuts)
    (finish := (fun _ _ => false)) (b := (204896190859312, 205265626766245)) (t := box5375_3_gram0)
    box5375_3_start_eq box5375_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
