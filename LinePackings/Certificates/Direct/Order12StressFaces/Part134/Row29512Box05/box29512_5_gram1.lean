module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29512Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29512Box05.Bounds

/-! # Gram checks for row 29512 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box29512_5_gram1_run : box29512_5_gram0_left.bind (run row29512Orientation.signs 0 0x0) = box29512_5_gram0_left :=
  run_from_zero row29512Orientation.signs 0 box29512_5_gram0_left

private def box29512_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_5_gram0_left 0 0 0 8 (114756288986714) false).map Grid.toRows)
private def box29512_5_gram1_left : Option (Grid 12) := box29512_5_gram1_leftRows.map Grid.ofRows
private theorem box29512_5_gram1_left_eq : splitChild? row29512Orientation.signs box29512_5_gram0_left 0 0 0 8 (114756288986714) false = box29512_5_gram1_left := by decide +kernel

private def box29512_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_5_gram0_left 0 0 0 8 (114756288986714) true).map Grid.toRows)
private def box29512_5_gram1_right : Option (Grid 12) := box29512_5_gram1_rightRows.map Grid.ofRows
private theorem box29512_5_gram1_right_eq : splitChild? row29512Orientation.signs box29512_5_gram0_left 0 0 0 8 (114756288986714) true = box29512_5_gram1_right := by decide +kernel

private theorem box29512_5_gram2_run : box29512_5_gram1_left.bind (run row29512Orientation.signs 0 0x0) = box29512_5_gram1_left :=
  run_from_zero row29512Orientation.signs 0 box29512_5_gram1_left

private def box29512_5_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_5_gram1_left 0 0 4 8 (-159249262494504) false).map Grid.toRows)
private def box29512_5_gram2_left : Option (Grid 12) := box29512_5_gram2_leftRows.map Grid.ofRows
private theorem box29512_5_gram2_left_eq : splitChild? row29512Orientation.signs box29512_5_gram1_left 0 0 4 8 (-159249262494504) false = box29512_5_gram2_left := by decide +kernel

private def box29512_5_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_5_gram1_left 0 0 4 8 (-159249262494504) true).map Grid.toRows)
private def box29512_5_gram2_right : Option (Grid 12) := box29512_5_gram2_rightRows.map Grid.ofRows
private theorem box29512_5_gram2_right_eq : splitChild? row29512Orientation.signs box29512_5_gram1_left 0 0 4 8 (-159249262494504) true = box29512_5_gram2_right := by decide +kernel

private def box29512_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_5_gram2_left.bind (run row29512Orientation.signs 14 0x80a4a083a053805353415041541054a885a35083834085a380438340))).map Grid.toRows)
private def box29512_5_gram3_run0 : Option (Grid 12) := box29512_5_gram3_run0Rows.map Grid.ofRows
private theorem box29512_5_gram3_run0_eq : (box29512_5_gram2_left.bind (run row29512Orientation.signs 14 0x80a4a083a053805353415041541054a885a35083834085a380438340)) = box29512_5_gram3_run0 := by decide +kernel

private theorem box29512_5_gram3_run : box29512_5_gram2_left.bind (run row29512Orientation.signs 14 0x80a4a083a053805353415041541054a885a35083834085a380438340) = box29512_5_gram3_run0 :=
  box29512_5_gram3_run0_eq

def box29512_5_gram3 : Tree 12 := .close 14 0x80a4a083a053805353415041541054a885a35083834085a380438340
private theorem box29512_5_gram3_checked : box29512_5_gram3.checkToFrom row29512Orientation.signs (fun _ => false) box29512_5_gram2_left = true :=
  Tree.checkToFrom_close_eq box29512_5_gram3_run (by decide +kernel)

private def box29512_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_5_gram2_right.bind (run row29512Orientation.signs 5 0x8470874087a4a740a084))).map Grid.toRows)
private def box29512_5_gram4_run0 : Option (Grid 12) := box29512_5_gram4_run0Rows.map Grid.ofRows
private theorem box29512_5_gram4_run0_eq : (box29512_5_gram2_right.bind (run row29512Orientation.signs 5 0x8470874087a4a740a084)) = box29512_5_gram4_run0 := by decide +kernel

private theorem box29512_5_gram4_run : box29512_5_gram2_right.bind (run row29512Orientation.signs 5 0x8470874087a4a740a084) = box29512_5_gram4_run0 :=
  box29512_5_gram4_run0_eq

def box29512_5_gram4 : Tree 12 := .close 5 0x8470874087a4a740a084
private theorem box29512_5_gram4_checked : box29512_5_gram4.checkToFrom row29512Orientation.signs (fun _ => false) box29512_5_gram2_right = true :=
  Tree.checkToFrom_close_eq box29512_5_gram4_run (by decide +kernel)

def box29512_5_gram2 : Tree 12 := .split 0 0x0 4 8 (-159249262494504) box29512_5_gram3 box29512_5_gram4
private theorem box29512_5_gram2_checked : box29512_5_gram2.checkToFrom row29512Orientation.signs (fun _ => false) box29512_5_gram1_left = true :=
  Tree.checkToFrom_split_eq box29512_5_gram2_run box29512_5_gram2_left_eq box29512_5_gram2_right_eq box29512_5_gram3_checked box29512_5_gram4_checked

private theorem box29512_5_gram5_run : box29512_5_gram1_right.bind (run row29512Orientation.signs 0 0x0) = box29512_5_gram1_right :=
  run_from_zero row29512Orientation.signs 0 box29512_5_gram1_right

private def box29512_5_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_5_gram1_right 0 0 4 8 (-159249262494504) false).map Grid.toRows)
private def box29512_5_gram5_left : Option (Grid 12) := box29512_5_gram5_leftRows.map Grid.ofRows
private theorem box29512_5_gram5_left_eq : splitChild? row29512Orientation.signs box29512_5_gram1_right 0 0 4 8 (-159249262494504) false = box29512_5_gram5_left := by decide +kernel

private def box29512_5_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_5_gram1_right 0 0 4 8 (-159249262494504) true).map Grid.toRows)
private def box29512_5_gram5_right : Option (Grid 12) := box29512_5_gram5_rightRows.map Grid.ofRows
private theorem box29512_5_gram5_right_eq : splitChild? row29512Orientation.signs box29512_5_gram1_right 0 0 4 8 (-159249262494504) true = box29512_5_gram5_right := by decide +kernel

private def box29512_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_5_gram5_left.bind (run row29512Orientation.signs 32 0x95b795b675b6b5969683b5839583b8729781758196718761756195419740714086b976b954a896b763b7b3856385618581a48194837485a3978394837082b8728672a1328032879176819671876132709740734071408374a283a2537082978176818761618581a48194a17485a394835283618390837632803263858194a784837485a3639887a4837494828740))).map Grid.toRows)
private def box29512_5_gram6_run0 : Option (Grid 12) := box29512_5_gram6_run0Rows.map Grid.ofRows
private theorem box29512_5_gram6_run0_eq : (box29512_5_gram5_left.bind (run row29512Orientation.signs 32 0x95b795b675b6b5969683b5839583b8729781758196718761756195419740714086b976b954a896b763b7b3856385618581a48194837485a3978394837082b8728672a1328032879176819671876132709740734071408374a283a2537082978176818761618581a48194a17485a394835283618390837632803263858194a784837485a3639887a4837494828740)) = box29512_5_gram6_run0 := by decide +kernel

private def box29512_5_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_5_gram6_run0.bind (run row29512Orientation.signs 32 0x95b795b675b6b5969683b5839583b8729781758196718761756195419740714086b976b954a896b763b7b3856385618581a48194837485a3978394837082b8728672a13280328791768196718761))).map Grid.toRows)
private def box29512_5_gram6_run32 : Option (Grid 12) := box29512_5_gram6_run32Rows.map Grid.ofRows
private theorem box29512_5_gram6_run32_eq : (box29512_5_gram6_run0.bind (run row29512Orientation.signs 32 0x95b795b675b6b5969683b5839583b8729781758196718761756195419740714086b976b954a896b763b7b3856385618581a48194837485a3978394837082b8728672a13280328791768196718761)) = box29512_5_gram6_run32 := by decide +kernel

private def box29512_5_gram6_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_5_gram6_run32.bind (run row29512Orientation.signs 7 0x95b795b675b6b5969683b5839583))).map Grid.toRows)
private def box29512_5_gram6_run64 : Option (Grid 12) := box29512_5_gram6_run64Rows.map Grid.ofRows
private theorem box29512_5_gram6_run64_eq : (box29512_5_gram6_run32.bind (run row29512Orientation.signs 7 0x95b795b675b6b5969683b5839583)) = box29512_5_gram6_run64 := by decide +kernel

private theorem box29512_5_gram6_run : box29512_5_gram5_left.bind (run row29512Orientation.signs 71 0x95b795b675b6b5969683b5839583b8729781758196718761756195419740714086b976b954a896b763b7b3856385618581a48194837485a3978394837082b8728672a1328032879176819671876132709740734071408374a283a2537082978176818761618581a48194a17485a394835283618390837632803263858194a784837485a3639887a4837494828740) = box29512_5_gram6_run64 :=
  run_from_eq row29512Orientation.signs 32 39 0x95b795b675b6b5969683b5839583b8729781758196718761756195419740714086b976b954a896b763b7b3856385618581a48194837485a3978394837082b8728672a1328032879176819671876132709740734071408374a283a2537082978176818761618581a48194a17485a394835283618390837632803263858194a784837485a3639887a4837494828740 box29512_5_gram6_run0_eq (run_from_eq row29512Orientation.signs 32 7 0x95b795b675b6b5969683b5839583b8729781758196718761756195419740714086b976b954a896b763b7b3856385618581a48194837485a3978394837082b8728672a13280328791768196718761 box29512_5_gram6_run32_eq (box29512_5_gram6_run64_eq))

def box29512_5_gram6 : Tree 12 := .close 71 0x95b795b675b6b5969683b5839583b8729781758196718761756195419740714086b976b954a896b763b7b3856385618581a48194837485a3978394837082b8728672a1328032879176819671876132709740734071408374a283a2537082978176818761618581a48194a17485a394835283618390837632803263858194a784837485a3639887a4837494828740
private theorem box29512_5_gram6_checked : box29512_5_gram6.checkToFrom row29512Orientation.signs (fun _ => false) box29512_5_gram5_left = true :=
  Tree.checkToFrom_close_eq box29512_5_gram6_run (by decide +kernel)

private theorem box29512_5_gram7_run : box29512_5_gram5_right.bind (run row29512Orientation.signs 0 0x0) = box29512_5_gram5_right :=
  run_from_zero row29512Orientation.signs 0 box29512_5_gram5_right

private def box29512_5_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_5_gram5_right 0 0 0 8 (160380393783412) false).map Grid.toRows)
private def box29512_5_gram7_left : Option (Grid 12) := box29512_5_gram7_leftRows.map Grid.ofRows
private theorem box29512_5_gram7_left_eq : splitChild? row29512Orientation.signs box29512_5_gram5_right 0 0 0 8 (160380393783412) false = box29512_5_gram7_left := by decide +kernel

private def box29512_5_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_5_gram5_right 0 0 0 8 (160380393783412) true).map Grid.toRows)
private def box29512_5_gram7_right : Option (Grid 12) := box29512_5_gram7_rightRows.map Grid.ofRows
private theorem box29512_5_gram7_right_eq : splitChild? row29512Orientation.signs box29512_5_gram5_right 0 0 0 8 (160380393783412) true = box29512_5_gram7_right := by decide +kernel

private theorem box29512_5_gram8_run : box29512_5_gram7_left.bind (run row29512Orientation.signs 0 0x0) = box29512_5_gram7_left :=
  run_from_zero row29512Orientation.signs 0 box29512_5_gram7_left

private def box29512_5_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_5_gram7_left 0 0 4 8 (-135871644451701) false).map Grid.toRows)
private def box29512_5_gram8_left : Option (Grid 12) := box29512_5_gram8_leftRows.map Grid.ofRows
private theorem box29512_5_gram8_left_eq : splitChild? row29512Orientation.signs box29512_5_gram7_left 0 0 4 8 (-135871644451701) false = box29512_5_gram8_left := by decide +kernel

private def box29512_5_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_5_gram7_left 0 0 4 8 (-135871644451701) true).map Grid.toRows)
private def box29512_5_gram8_right : Option (Grid 12) := box29512_5_gram8_rightRows.map Grid.ofRows
private theorem box29512_5_gram8_right_eq : splitChild? row29512Orientation.signs box29512_5_gram7_left 0 0 4 8 (-135871644451701) true = box29512_5_gram8_right := by decide +kernel

private def box29512_5_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_5_gram8_left.bind (run row29512Orientation.signs 10 0x81a4a132213085a3a2833280837487a485a4a284))).map Grid.toRows)
private def box29512_5_gram9_run0 : Option (Grid 12) := box29512_5_gram9_run0Rows.map Grid.ofRows
private theorem box29512_5_gram9_run0_eq : (box29512_5_gram8_left.bind (run row29512Orientation.signs 10 0x81a4a132213085a3a2833280837487a485a4a284)) = box29512_5_gram9_run0 := by decide +kernel

private theorem box29512_5_gram9_run : box29512_5_gram8_left.bind (run row29512Orientation.signs 10 0x81a4a132213085a3a2833280837487a485a4a284) = box29512_5_gram9_run0 :=
  box29512_5_gram9_run0_eq

private def box29512_5_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_5_gram9_run0 0 0 0 8 (137568341385063) false).map Grid.toRows)
private def box29512_5_gram9_left : Option (Grid 12) := box29512_5_gram9_leftRows.map Grid.ofRows
private theorem box29512_5_gram9_left_eq : splitChild? row29512Orientation.signs box29512_5_gram9_run0 0 0 0 8 (137568341385063) false = box29512_5_gram9_left := by decide +kernel

private def box29512_5_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_5_gram9_run0 0 0 0 8 (137568341385063) true).map Grid.toRows)
private def box29512_5_gram9_right : Option (Grid 12) := box29512_5_gram9_rightRows.map Grid.ofRows
private theorem box29512_5_gram9_right_eq : splitChild? row29512Orientation.signs box29512_5_gram9_run0 0 0 0 8 (137568341385063) true = box29512_5_gram9_right := by decide +kernel

private def box29512_5_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_5_gram9_left.bind (run row29512Orientation.signs 4 0x3081834181408130))).map Grid.toRows)
private def box29512_5_gram10_run0 : Option (Grid 12) := box29512_5_gram10_run0Rows.map Grid.ofRows
private theorem box29512_5_gram10_run0_eq : (box29512_5_gram9_left.bind (run row29512Orientation.signs 4 0x3081834181408130)) = box29512_5_gram10_run0 := by decide +kernel

private theorem box29512_5_gram10_run : box29512_5_gram9_left.bind (run row29512Orientation.signs 4 0x3081834181408130) = box29512_5_gram10_run0 :=
  box29512_5_gram10_run0_eq

def box29512_5_gram10 : Tree 12 := .close 4 0x3081834181408130
private theorem box29512_5_gram10_checked : box29512_5_gram10.checkToFrom row29512Orientation.signs (fun _ => false) box29512_5_gram9_left = true :=
  Tree.checkToFrom_close_eq box29512_5_gram10_run (by decide +kernel)

private def box29512_5_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_5_gram9_right.bind (run row29512Orientation.signs 22 0x6310618463746074604370826472768164816381876164516351618581a4a15485a354814280834081408130))).map Grid.toRows)
private def box29512_5_gram11_run0 : Option (Grid 12) := box29512_5_gram11_run0Rows.map Grid.ofRows
private theorem box29512_5_gram11_run0_eq : (box29512_5_gram9_right.bind (run row29512Orientation.signs 22 0x6310618463746074604370826472768164816381876164516351618581a4a15485a354814280834081408130)) = box29512_5_gram11_run0 := by decide +kernel

private theorem box29512_5_gram11_run : box29512_5_gram9_right.bind (run row29512Orientation.signs 22 0x6310618463746074604370826472768164816381876164516351618581a4a15485a354814280834081408130) = box29512_5_gram11_run0 :=
  box29512_5_gram11_run0_eq

def box29512_5_gram11 : Tree 12 := .close 22 0x6310618463746074604370826472768164816381876164516351618581a4a15485a354814280834081408130
private theorem box29512_5_gram11_checked : box29512_5_gram11.checkToFrom row29512Orientation.signs (fun _ => false) box29512_5_gram9_right = true :=
  Tree.checkToFrom_close_eq box29512_5_gram11_run (by decide +kernel)

def box29512_5_gram9 : Tree 12 := .split 10 0x81a4a132213085a3a2833280837487a485a4a284 0 8 (137568341385063) box29512_5_gram10 box29512_5_gram11
private theorem box29512_5_gram9_checked : box29512_5_gram9.checkToFrom row29512Orientation.signs (fun _ => false) box29512_5_gram8_left = true :=
  Tree.checkToFrom_split_eq box29512_5_gram9_run box29512_5_gram9_left_eq box29512_5_gram9_right_eq box29512_5_gram10_checked box29512_5_gram11_checked

private def box29512_5_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_5_gram8_right.bind (run row29512Orientation.signs 1 0xa284))).map Grid.toRows)
private def box29512_5_gram12_run0 : Option (Grid 12) := box29512_5_gram12_run0Rows.map Grid.ofRows
private theorem box29512_5_gram12_run0_eq : (box29512_5_gram8_right.bind (run row29512Orientation.signs 1 0xa284)) = box29512_5_gram12_run0 := by decide +kernel

private theorem box29512_5_gram12_run : box29512_5_gram8_right.bind (run row29512Orientation.signs 1 0xa284) = box29512_5_gram12_run0 :=
  box29512_5_gram12_run0_eq

private def box29512_5_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_5_gram12_run0 0 0 0 8 (137568341385063) false).map Grid.toRows)
private def box29512_5_gram12_left : Option (Grid 12) := box29512_5_gram12_leftRows.map Grid.ofRows
private theorem box29512_5_gram12_left_eq : splitChild? row29512Orientation.signs box29512_5_gram12_run0 0 0 0 8 (137568341385063) false = box29512_5_gram12_left := by decide +kernel

private def box29512_5_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_5_gram12_run0 0 0 0 8 (137568341385063) true).map Grid.toRows)
private def box29512_5_gram12_right : Option (Grid 12) := box29512_5_gram12_rightRows.map Grid.ofRows
private theorem box29512_5_gram12_right_eq : splitChild? row29512Orientation.signs box29512_5_gram12_run0 0 0 0 8 (137568341385063) true = box29512_5_gram12_right := by decide +kernel

private def box29512_5_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_5_gram12_left.bind (run row29512Orientation.signs 7 0xa274a283a7804280328087408340))).map Grid.toRows)
private def box29512_5_gram13_run0 : Option (Grid 12) := box29512_5_gram13_run0Rows.map Grid.ofRows
private theorem box29512_5_gram13_run0_eq : (box29512_5_gram12_left.bind (run row29512Orientation.signs 7 0xa274a283a7804280328087408340)) = box29512_5_gram13_run0 := by decide +kernel

private theorem box29512_5_gram13_run : box29512_5_gram12_left.bind (run row29512Orientation.signs 7 0xa274a283a7804280328087408340) = box29512_5_gram13_run0 :=
  box29512_5_gram13_run0_eq

def box29512_5_gram13 : Tree 12 := .close 7 0xa274a283a7804280328087408340
private theorem box29512_5_gram13_checked : box29512_5_gram13.checkToFrom row29512Orientation.signs (fun _ => false) box29512_5_gram12_left = true :=
  Tree.checkToFrom_close_eq box29512_5_gram13_run (by decide +kernel)

private def box29512_5_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_5_gram12_right.bind (run row29512Orientation.signs 6 0x84a0a087a784874087424280))).map Grid.toRows)
private def box29512_5_gram14_run0 : Option (Grid 12) := box29512_5_gram14_run0Rows.map Grid.ofRows
private theorem box29512_5_gram14_run0_eq : (box29512_5_gram12_right.bind (run row29512Orientation.signs 6 0x84a0a087a784874087424280)) = box29512_5_gram14_run0 := by decide +kernel

private theorem box29512_5_gram14_run : box29512_5_gram12_right.bind (run row29512Orientation.signs 6 0x84a0a087a784874087424280) = box29512_5_gram14_run0 :=
  box29512_5_gram14_run0_eq

def box29512_5_gram14 : Tree 12 := .close 6 0x84a0a087a784874087424280
private theorem box29512_5_gram14_checked : box29512_5_gram14.checkToFrom row29512Orientation.signs (fun _ => false) box29512_5_gram12_right = true :=
  Tree.checkToFrom_close_eq box29512_5_gram14_run (by decide +kernel)

def box29512_5_gram12 : Tree 12 := .split 1 0xa284 0 8 (137568341385063) box29512_5_gram13 box29512_5_gram14
private theorem box29512_5_gram12_checked : box29512_5_gram12.checkToFrom row29512Orientation.signs (fun _ => false) box29512_5_gram8_right = true :=
  Tree.checkToFrom_split_eq box29512_5_gram12_run box29512_5_gram12_left_eq box29512_5_gram12_right_eq box29512_5_gram13_checked box29512_5_gram14_checked

def box29512_5_gram8 : Tree 12 := .split 0 0x0 4 8 (-135871644451701) box29512_5_gram9 box29512_5_gram12
private theorem box29512_5_gram8_checked : box29512_5_gram8.checkToFrom row29512Orientation.signs (fun _ => false) box29512_5_gram7_left = true :=
  Tree.checkToFrom_split_eq box29512_5_gram8_run box29512_5_gram8_left_eq box29512_5_gram8_right_eq box29512_5_gram9_checked box29512_5_gram12_checked

private def box29512_5_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_5_gram7_right.bind (run row29512Orientation.signs 1 0x8320))).map Grid.toRows)
private def box29512_5_gram15_run0 : Option (Grid 12) := box29512_5_gram15_run0Rows.map Grid.ofRows
private theorem box29512_5_gram15_run0_eq : (box29512_5_gram7_right.bind (run row29512Orientation.signs 1 0x8320)) = box29512_5_gram15_run0 := by decide +kernel

private theorem box29512_5_gram15_run : box29512_5_gram7_right.bind (run row29512Orientation.signs 1 0x8320) = box29512_5_gram15_run0 :=
  box29512_5_gram15_run0_eq

private def box29512_5_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_5_gram15_run0 0 0 4 8 (-135871644451701) false).map Grid.toRows)
private def box29512_5_gram15_left : Option (Grid 12) := box29512_5_gram15_leftRows.map Grid.ofRows
private theorem box29512_5_gram15_left_eq : splitChild? row29512Orientation.signs box29512_5_gram15_run0 0 0 4 8 (-135871644451701) false = box29512_5_gram15_left := by decide +kernel

private def box29512_5_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_5_gram15_run0 0 0 4 8 (-135871644451701) true).map Grid.toRows)
private def box29512_5_gram15_right : Option (Grid 12) := box29512_5_gram15_rightRows.map Grid.ofRows
private theorem box29512_5_gram15_right_eq : splitChild? row29512Orientation.signs box29512_5_gram15_run0 0 0 4 8 (-135871644451701) true = box29512_5_gram15_right := by decide +kernel

private def box29512_5_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_5_gram15_left.bind (run row29512Orientation.signs 3 0x85a4a2849084))).map Grid.toRows)
private def box29512_5_gram16_run0 : Option (Grid 12) := box29512_5_gram16_run0Rows.map Grid.ofRows
private theorem box29512_5_gram16_run0_eq : (box29512_5_gram15_left.bind (run row29512Orientation.signs 3 0x85a4a2849084)) = box29512_5_gram16_run0 := by decide +kernel

private theorem box29512_5_gram16_run : box29512_5_gram15_left.bind (run row29512Orientation.signs 3 0x85a4a2849084) = box29512_5_gram16_run0 :=
  box29512_5_gram16_run0_eq

private def box29512_5_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_5_gram16_run0 0 0 0 8 (183192446181761) false).map Grid.toRows)
private def box29512_5_gram16_left : Option (Grid 12) := box29512_5_gram16_leftRows.map Grid.ofRows
private theorem box29512_5_gram16_left_eq : splitChild? row29512Orientation.signs box29512_5_gram16_run0 0 0 0 8 (183192446181761) false = box29512_5_gram16_left := by decide +kernel

private def box29512_5_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_5_gram16_run0 0 0 0 8 (183192446181761) true).map Grid.toRows)
private def box29512_5_gram16_right : Option (Grid 12) := box29512_5_gram16_rightRows.map Grid.ofRows
private theorem box29512_5_gram16_right_eq : splitChild? row29512Orientation.signs box29512_5_gram16_run0 0 0 0 8 (183192446181761) true = box29512_5_gram16_right := by decide +kernel

private def box29512_5_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_5_gram16_left.bind (run row29512Orientation.signs 16 0x87919740b165968176819481618581a4a13281302130632085a3a28332808340))).map Grid.toRows)
private def box29512_5_gram17_run0 : Option (Grid 12) := box29512_5_gram17_run0Rows.map Grid.ofRows
private theorem box29512_5_gram17_run0_eq : (box29512_5_gram16_left.bind (run row29512Orientation.signs 16 0x87919740b165968176819481618581a4a13281302130632085a3a28332808340)) = box29512_5_gram17_run0 := by decide +kernel

private theorem box29512_5_gram17_run : box29512_5_gram16_left.bind (run row29512Orientation.signs 16 0x87919740b165968176819481618581a4a13281302130632085a3a28332808340) = box29512_5_gram17_run0 :=
  box29512_5_gram17_run0_eq

private def box29512_5_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_5_gram17_run0 0 0 4 8 (-147560453473103) false).map Grid.toRows)
private def box29512_5_gram17_left : Option (Grid 12) := box29512_5_gram17_leftRows.map Grid.ofRows
private theorem box29512_5_gram17_left_eq : splitChild? row29512Orientation.signs box29512_5_gram17_run0 0 0 4 8 (-147560453473103) false = box29512_5_gram17_left := by decide +kernel

private def box29512_5_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_5_gram17_run0 0 0 4 8 (-147560453473103) true).map Grid.toRows)
private def box29512_5_gram17_right : Option (Grid 12) := box29512_5_gram17_rightRows.map Grid.ofRows
private theorem box29512_5_gram17_right_eq : splitChild? row29512Orientation.signs box29512_5_gram17_run0 0 0 4 8 (-147560453473103) true = box29512_5_gram17_right := by decide +kernel

private def box29512_5_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_5_gram17_left.bind (run row29512Orientation.signs 32 0x706460936473708260826381967186716431872176219740734071402130321063b996b76485b38563856185837485a321837082867264726172716264328791978176819481548163815381b8719671876197407340814071409430213054a8b186618581a481949084837485a321837082978176819481b87142314280328087408340))).map Grid.toRows)
private def box29512_5_gram18_run0 : Option (Grid 12) := box29512_5_gram18_run0Rows.map Grid.ofRows
private theorem box29512_5_gram18_run0_eq : (box29512_5_gram17_left.bind (run row29512Orientation.signs 32 0x706460936473708260826381967186716431872176219740734071402130321063b996b76485b38563856185837485a321837082867264726172716264328791978176819481548163815381b8719671876197407340814071409430213054a8b186618581a481949084837485a321837082978176819481b87142314280328087408340)) = box29512_5_gram18_run0 := by decide +kernel

private def box29512_5_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_5_gram18_run0.bind (run row29512Orientation.signs 32 0x706460936473708260826381967186716431872176219740734071402130321063b996b76485b38563856185837485a32183708286726472617271626432879197817681))).map Grid.toRows)
private def box29512_5_gram18_run32 : Option (Grid 12) := box29512_5_gram18_run32Rows.map Grid.ofRows
private theorem box29512_5_gram18_run32_eq : (box29512_5_gram18_run0.bind (run row29512Orientation.signs 32 0x706460936473708260826381967186716431872176219740734071402130321063b996b76485b38563856185837485a32183708286726472617271626432879197817681)) = box29512_5_gram18_run32 := by decide +kernel

private def box29512_5_gram18_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_5_gram18_run32.bind (run row29512Orientation.signs 2 0x70646093))).map Grid.toRows)
private def box29512_5_gram18_run64 : Option (Grid 12) := box29512_5_gram18_run64Rows.map Grid.ofRows
private theorem box29512_5_gram18_run64_eq : (box29512_5_gram18_run32.bind (run row29512Orientation.signs 2 0x70646093)) = box29512_5_gram18_run64 := by decide +kernel

private theorem box29512_5_gram18_run : box29512_5_gram17_left.bind (run row29512Orientation.signs 66 0x706460936473708260826381967186716431872176219740734071402130321063b996b76485b38563856185837485a321837082867264726172716264328791978176819481548163815381b8719671876197407340814071409430213054a8b186618581a481949084837485a321837082978176819481b87142314280328087408340) = box29512_5_gram18_run64 :=
  run_from_eq row29512Orientation.signs 32 34 0x706460936473708260826381967186716431872176219740734071402130321063b996b76485b38563856185837485a321837082867264726172716264328791978176819481548163815381b8719671876197407340814071409430213054a8b186618581a481949084837485a321837082978176819481b87142314280328087408340 box29512_5_gram18_run0_eq (run_from_eq row29512Orientation.signs 32 2 0x706460936473708260826381967186716431872176219740734071402130321063b996b76485b38563856185837485a32183708286726472617271626432879197817681 box29512_5_gram18_run32_eq (box29512_5_gram18_run64_eq))

def box29512_5_gram18 : Tree 12 := .close 66 0x706460936473708260826381967186716431872176219740734071402130321063b996b76485b38563856185837485a321837082867264726172716264328791978176819481548163815381b8719671876197407340814071409430213054a8b186618581a481949084837485a321837082978176819481b87142314280328087408340
private theorem box29512_5_gram18_checked : box29512_5_gram18.checkToFrom row29512Orientation.signs (fun _ => false) box29512_5_gram17_left = true :=
  Tree.checkToFrom_close_eq box29512_5_gram18_run (by decide +kernel)

private def box29512_5_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_5_gram17_right.bind (run row29512Orientation.signs 32 0x30656374607470826472768164816381538186715071876150418721427073407140618585a32183708286727562879187616451a341974071402130618581a4a18452a370829481548187614280328083408140))).map Grid.toRows)
private def box29512_5_gram19_run0 : Option (Grid 12) := box29512_5_gram19_run0Rows.map Grid.ofRows
private theorem box29512_5_gram19_run0_eq : (box29512_5_gram17_right.bind (run row29512Orientation.signs 32 0x30656374607470826472768164816381538186715071876150418721427073407140618585a32183708286727562879187616451a341974071402130618581a4a18452a370829481548187614280328083408140)) = box29512_5_gram19_run0 := by decide +kernel

private def box29512_5_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_5_gram19_run0.bind (run row29512Orientation.signs 10 0x3065637460747082647276816481638153818671))).map Grid.toRows)
private def box29512_5_gram19_run32 : Option (Grid 12) := box29512_5_gram19_run32Rows.map Grid.ofRows
private theorem box29512_5_gram19_run32_eq : (box29512_5_gram19_run0.bind (run row29512Orientation.signs 10 0x3065637460747082647276816481638153818671)) = box29512_5_gram19_run32 := by decide +kernel

private theorem box29512_5_gram19_run : box29512_5_gram17_right.bind (run row29512Orientation.signs 42 0x30656374607470826472768164816381538186715071876150418721427073407140618585a32183708286727562879187616451a341974071402130618581a4a18452a370829481548187614280328083408140) = box29512_5_gram19_run32 :=
  run_from_eq row29512Orientation.signs 32 10 0x30656374607470826472768164816381538186715071876150418721427073407140618585a32183708286727562879187616451a341974071402130618581a4a18452a370829481548187614280328083408140 box29512_5_gram19_run0_eq (box29512_5_gram19_run32_eq)

def box29512_5_gram19 : Tree 12 := .close 42 0x30656374607470826472768164816381538186715071876150418721427073407140618585a32183708286727562879187616451a341974071402130618581a4a18452a370829481548187614280328083408140
private theorem box29512_5_gram19_checked : box29512_5_gram19.checkToFrom row29512Orientation.signs (fun _ => false) box29512_5_gram17_right = true :=
  Tree.checkToFrom_close_eq box29512_5_gram19_run (by decide +kernel)

def box29512_5_gram17 : Tree 12 := .split 16 0x87919740b165968176819481618581a4a13281302130632085a3a28332808340 4 8 (-147560453473103) box29512_5_gram18 box29512_5_gram19
private theorem box29512_5_gram17_checked : box29512_5_gram17.checkToFrom row29512Orientation.signs (fun _ => false) box29512_5_gram16_left = true :=
  Tree.checkToFrom_split_eq box29512_5_gram17_run box29512_5_gram17_left_eq box29512_5_gram17_right_eq box29512_5_gram18_checked box29512_5_gram19_checked

private def box29512_5_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_5_gram16_right.bind (run row29512Orientation.signs 32 0x87618721762171402130321061858165216585a352a3a283708286726172538187618721762183407140813021303210618585a3218370826172803287917681538132808340813021306185819485a3803287913280974083409430913090848032948132808740834081408320))).map Grid.toRows)
private def box29512_5_gram20_run0 : Option (Grid 12) := box29512_5_gram20_run0Rows.map Grid.ofRows
private theorem box29512_5_gram20_run0_eq : (box29512_5_gram16_right.bind (run row29512Orientation.signs 32 0x87618721762171402130321061858165216585a352a3a283708286726172538187618721762183407140813021303210618585a3218370826172803287917681538132808340813021306185819485a3803287913280974083409430913090848032948132808740834081408320)) = box29512_5_gram20_run0 := by decide +kernel

private def box29512_5_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_5_gram20_run0.bind (run row29512Orientation.signs 23 0x87618721762171402130321061858165216585a352a3a28370828672617253818761872176218340714081302130))).map Grid.toRows)
private def box29512_5_gram20_run32 : Option (Grid 12) := box29512_5_gram20_run32Rows.map Grid.ofRows
private theorem box29512_5_gram20_run32_eq : (box29512_5_gram20_run0.bind (run row29512Orientation.signs 23 0x87618721762171402130321061858165216585a352a3a28370828672617253818761872176218340714081302130)) = box29512_5_gram20_run32 := by decide +kernel

private theorem box29512_5_gram20_run : box29512_5_gram16_right.bind (run row29512Orientation.signs 55 0x87618721762171402130321061858165216585a352a3a283708286726172538187618721762183407140813021303210618585a3218370826172803287917681538132808340813021306185819485a3803287913280974083409430913090848032948132808740834081408320) = box29512_5_gram20_run32 :=
  run_from_eq row29512Orientation.signs 32 23 0x87618721762171402130321061858165216585a352a3a283708286726172538187618721762183407140813021303210618585a3218370826172803287917681538132808340813021306185819485a3803287913280974083409430913090848032948132808740834081408320 box29512_5_gram20_run0_eq (box29512_5_gram20_run32_eq)

def box29512_5_gram20 : Tree 12 := .close 55 0x87618721762171402130321061858165216585a352a3a283708286726172538187618721762183407140813021303210618585a3218370826172803287917681538132808340813021306185819485a3803287913280974083409430913090848032948132808740834081408320
private theorem box29512_5_gram20_checked : box29512_5_gram20.checkToFrom row29512Orientation.signs (fun _ => false) box29512_5_gram16_right = true :=
  Tree.checkToFrom_close_eq box29512_5_gram20_run (by decide +kernel)

def box29512_5_gram16 : Tree 12 := .split 3 0x85a4a2849084 0 8 (183192446181761) box29512_5_gram17 box29512_5_gram20
private theorem box29512_5_gram16_checked : box29512_5_gram16.checkToFrom row29512Orientation.signs (fun _ => false) box29512_5_gram15_left = true :=
  Tree.checkToFrom_split_eq box29512_5_gram16_run box29512_5_gram16_left_eq box29512_5_gram16_right_eq box29512_5_gram17_checked box29512_5_gram20_checked

private def box29512_5_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_5_gram15_right.bind (run row29512Orientation.signs 1 0x8374))).map Grid.toRows)
private def box29512_5_gram21_run0 : Option (Grid 12) := box29512_5_gram21_run0Rows.map Grid.ofRows
private theorem box29512_5_gram21_run0_eq : (box29512_5_gram15_right.bind (run row29512Orientation.signs 1 0x8374)) = box29512_5_gram21_run0 := by decide +kernel

private theorem box29512_5_gram21_run : box29512_5_gram15_right.bind (run row29512Orientation.signs 1 0x8374) = box29512_5_gram21_run0 :=
  box29512_5_gram21_run0_eq

private def box29512_5_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_5_gram21_run0 0 0 0 8 (183192446181761) false).map Grid.toRows)
private def box29512_5_gram21_left : Option (Grid 12) := box29512_5_gram21_leftRows.map Grid.ofRows
private theorem box29512_5_gram21_left_eq : splitChild? row29512Orientation.signs box29512_5_gram21_run0 0 0 0 8 (183192446181761) false = box29512_5_gram21_left := by decide +kernel

private def box29512_5_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_5_gram21_run0 0 0 0 8 (183192446181761) true).map Grid.toRows)
private def box29512_5_gram21_right : Option (Grid 12) := box29512_5_gram21_rightRows.map Grid.ofRows
private theorem box29512_5_gram21_right_eq : splitChild? row29512Orientation.signs box29512_5_gram21_run0 0 0 0 8 (183192446181761) true = box29512_5_gram21_right := by decide +kernel

private def box29512_5_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_5_gram21_left.bind (run row29512Orientation.signs 17 0x87a4a740a34085a4a084a04181a4a184a132a2832130a28442803280834081408130))).map Grid.toRows)
private def box29512_5_gram22_run0 : Option (Grid 12) := box29512_5_gram22_run0Rows.map Grid.ofRows
private theorem box29512_5_gram22_run0_eq : (box29512_5_gram21_left.bind (run row29512Orientation.signs 17 0x87a4a740a34085a4a084a04181a4a184a132a2832130a28442803280834081408130)) = box29512_5_gram22_run0 := by decide +kernel

private theorem box29512_5_gram22_run : box29512_5_gram21_left.bind (run row29512Orientation.signs 17 0x87a4a740a34085a4a084a04181a4a184a132a2832130a28442803280834081408130) = box29512_5_gram22_run0 :=
  box29512_5_gram22_run0_eq

private def box29512_5_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_5_gram22_run0 0 0 4 8 (-124182835430300) false).map Grid.toRows)
private def box29512_5_gram22_left : Option (Grid 12) := box29512_5_gram22_leftRows.map Grid.ofRows
private theorem box29512_5_gram22_left_eq : splitChild? row29512Orientation.signs box29512_5_gram22_run0 0 0 4 8 (-124182835430300) false = box29512_5_gram22_left := by decide +kernel

private def box29512_5_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_5_gram22_run0 0 0 4 8 (-124182835430300) true).map Grid.toRows)
private def box29512_5_gram22_right : Option (Grid 12) := box29512_5_gram22_rightRows.map Grid.ofRows
private theorem box29512_5_gram22_right_eq : splitChild? row29512Orientation.signs box29512_5_gram22_run0 0 0 4 8 (-124182835430300) true = box29512_5_gram22_right := by decide +kernel

private def box29512_5_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_5_gram22_left.bind (run row29512Orientation.signs 16 0x8674647264818671876142a06187618581a485a3a28364727681874083408140))).map Grid.toRows)
private def box29512_5_gram23_run0 : Option (Grid 12) := box29512_5_gram23_run0Rows.map Grid.ofRows
private theorem box29512_5_gram23_run0_eq : (box29512_5_gram22_left.bind (run row29512Orientation.signs 16 0x8674647264818671876142a06187618581a485a3a28364727681874083408140)) = box29512_5_gram23_run0 := by decide +kernel

private theorem box29512_5_gram23_run : box29512_5_gram22_left.bind (run row29512Orientation.signs 16 0x8674647264818671876142a06187618581a485a3a28364727681874083408140) = box29512_5_gram23_run0 :=
  box29512_5_gram23_run0_eq

def box29512_5_gram23 : Tree 12 := .close 16 0x8674647264818671876142a06187618581a485a3a28364727681874083408140
private theorem box29512_5_gram23_checked : box29512_5_gram23.checkToFrom row29512Orientation.signs (fun _ => false) box29512_5_gram22_left = true :=
  Tree.checkToFrom_close_eq box29512_5_gram23_run (by decide +kernel)

private def box29512_5_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_5_gram22_right.bind (run row29512Orientation.signs 10 0xa165a6727681a740a1406187a084a28387408340))).map Grid.toRows)
private def box29512_5_gram24_run0 : Option (Grid 12) := box29512_5_gram24_run0Rows.map Grid.ofRows
private theorem box29512_5_gram24_run0_eq : (box29512_5_gram22_right.bind (run row29512Orientation.signs 10 0xa165a6727681a740a1406187a084a28387408340)) = box29512_5_gram24_run0 := by decide +kernel

private theorem box29512_5_gram24_run : box29512_5_gram22_right.bind (run row29512Orientation.signs 10 0xa165a6727681a740a1406187a084a28387408340) = box29512_5_gram24_run0 :=
  box29512_5_gram24_run0_eq

def box29512_5_gram24 : Tree 12 := .close 10 0xa165a6727681a740a1406187a084a28387408340
private theorem box29512_5_gram24_checked : box29512_5_gram24.checkToFrom row29512Orientation.signs (fun _ => false) box29512_5_gram22_right = true :=
  Tree.checkToFrom_close_eq box29512_5_gram24_run (by decide +kernel)

def box29512_5_gram22 : Tree 12 := .split 17 0x87a4a740a34085a4a084a04181a4a184a132a2832130a28442803280834081408130 4 8 (-124182835430300) box29512_5_gram23 box29512_5_gram24
private theorem box29512_5_gram22_checked : box29512_5_gram22.checkToFrom row29512Orientation.signs (fun _ => false) box29512_5_gram21_left = true :=
  Tree.checkToFrom_split_eq box29512_5_gram22_run box29512_5_gram22_left_eq box29512_5_gram22_right_eq box29512_5_gram23_checked box29512_5_gram24_checked

private def box29512_5_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_5_gram21_right.bind (run row29512Orientation.signs 6 0xa28481302130328083408320))).map Grid.toRows)
private def box29512_5_gram25_run0 : Option (Grid 12) := box29512_5_gram25_run0Rows.map Grid.ofRows
private theorem box29512_5_gram25_run0_eq : (box29512_5_gram21_right.bind (run row29512Orientation.signs 6 0xa28481302130328083408320)) = box29512_5_gram25_run0 := by decide +kernel

private theorem box29512_5_gram25_run : box29512_5_gram21_right.bind (run row29512Orientation.signs 6 0xa28481302130328083408320) = box29512_5_gram25_run0 :=
  box29512_5_gram25_run0_eq

private def box29512_5_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_5_gram25_run0 0 0 4 8 (-124182835430300) false).map Grid.toRows)
private def box29512_5_gram25_left : Option (Grid 12) := box29512_5_gram25_leftRows.map Grid.ofRows
private theorem box29512_5_gram25_left_eq : splitChild? row29512Orientation.signs box29512_5_gram25_run0 0 0 4 8 (-124182835430300) false = box29512_5_gram25_left := by decide +kernel

private def box29512_5_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_5_gram25_run0 0 0 4 8 (-124182835430300) true).map Grid.toRows)
private def box29512_5_gram25_right : Option (Grid 12) := box29512_5_gram25_rightRows.map Grid.ofRows
private theorem box29512_5_gram25_right_eq : splitChild? row29512Orientation.signs box29512_5_gram25_run0 0 0 4 8 (-124182835430300) true = box29512_5_gram25_right := by decide +kernel

private def box29512_5_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_5_gram25_left.bind (run row29512Orientation.signs 11 0x618561a5a18485a3a13285a48194a283948183408140))).map Grid.toRows)
private def box29512_5_gram26_run0 : Option (Grid 12) := box29512_5_gram26_run0Rows.map Grid.ofRows
private theorem box29512_5_gram26_run0_eq : (box29512_5_gram25_left.bind (run row29512Orientation.signs 11 0x618561a5a18485a3a13285a48194a283948183408140)) = box29512_5_gram26_run0 := by decide +kernel

private theorem box29512_5_gram26_run : box29512_5_gram25_left.bind (run row29512Orientation.signs 11 0x618561a5a18485a3a13285a48194a283948183408140) = box29512_5_gram26_run0 :=
  box29512_5_gram26_run0_eq

private def box29512_5_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_5_gram26_run0 0 0 0 8 (194598472380935) false).map Grid.toRows)
private def box29512_5_gram26_left : Option (Grid 12) := box29512_5_gram26_leftRows.map Grid.ofRows
private theorem box29512_5_gram26_left_eq : splitChild? row29512Orientation.signs box29512_5_gram26_run0 0 0 0 8 (194598472380935) false = box29512_5_gram26_left := by decide +kernel

private def box29512_5_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_5_gram26_run0 0 0 0 8 (194598472380935) true).map Grid.toRows)
private def box29512_5_gram26_right : Option (Grid 12) := box29512_5_gram26_rightRows.map Grid.ofRows
private theorem box29512_5_gram26_right_eq : splitChild? row29512Orientation.signs box29512_5_gram26_run0 0 0 0 8 (194598472380935) true = box29512_5_gram26_right := by decide +kernel

private def box29512_5_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_5_gram26_left.bind (run row29512Orientation.signs 24 0xa165a684867261727681648187616451872121306185a18485a321836472874276815481538142803280834081408130))).map Grid.toRows)
private def box29512_5_gram27_run0 : Option (Grid 12) := box29512_5_gram27_run0Rows.map Grid.ofRows
private theorem box29512_5_gram27_run0_eq : (box29512_5_gram26_left.bind (run row29512Orientation.signs 24 0xa165a684867261727681648187616451872121306185a18485a321836472874276815481538142803280834081408130)) = box29512_5_gram27_run0 := by decide +kernel

private theorem box29512_5_gram27_run : box29512_5_gram26_left.bind (run row29512Orientation.signs 24 0xa165a684867261727681648187616451872121306185a18485a321836472874276815481538142803280834081408130) = box29512_5_gram27_run0 :=
  box29512_5_gram27_run0_eq

def box29512_5_gram27 : Tree 12 := .close 24 0xa165a684867261727681648187616451872121306185a18485a321836472874276815481538142803280834081408130
private theorem box29512_5_gram27_checked : box29512_5_gram27.checkToFrom row29512Orientation.signs (fun _ => false) box29512_5_gram26_left = true :=
  Tree.checkToFrom_close_eq box29512_5_gram27_run (by decide +kernel)

private def box29512_5_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_5_gram26_right.bind (run row29512Orientation.signs 18 0xa165a1848143a67261727681a74081302130a784a084a283218387433280834081408320))).map Grid.toRows)
private def box29512_5_gram28_run0 : Option (Grid 12) := box29512_5_gram28_run0Rows.map Grid.ofRows
private theorem box29512_5_gram28_run0_eq : (box29512_5_gram26_right.bind (run row29512Orientation.signs 18 0xa165a1848143a67261727681a74081302130a784a084a283218387433280834081408320)) = box29512_5_gram28_run0 := by decide +kernel

private theorem box29512_5_gram28_run : box29512_5_gram26_right.bind (run row29512Orientation.signs 18 0xa165a1848143a67261727681a74081302130a784a084a283218387433280834081408320) = box29512_5_gram28_run0 :=
  box29512_5_gram28_run0_eq

def box29512_5_gram28 : Tree 12 := .close 18 0xa165a1848143a67261727681a74081302130a784a084a283218387433280834081408320
private theorem box29512_5_gram28_checked : box29512_5_gram28.checkToFrom row29512Orientation.signs (fun _ => false) box29512_5_gram26_right = true :=
  Tree.checkToFrom_close_eq box29512_5_gram28_run (by decide +kernel)

def box29512_5_gram26 : Tree 12 := .split 11 0x618561a5a18485a3a13285a48194a283948183408140 0 8 (194598472380935) box29512_5_gram27 box29512_5_gram28
private theorem box29512_5_gram26_checked : box29512_5_gram26.checkToFrom row29512Orientation.signs (fun _ => false) box29512_5_gram25_left = true :=
  Tree.checkToFrom_split_eq box29512_5_gram26_run box29512_5_gram26_left_eq box29512_5_gram26_right_eq box29512_5_gram27_checked box29512_5_gram28_checked

private def box29512_5_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_5_gram25_right.bind (run row29512Orientation.signs 9 0x87a4a740a04161a5a184a132a283a2848140))).map Grid.toRows)
private def box29512_5_gram29_run0 : Option (Grid 12) := box29512_5_gram29_run0Rows.map Grid.ofRows
private theorem box29512_5_gram29_run0_eq : (box29512_5_gram25_right.bind (run row29512Orientation.signs 9 0x87a4a740a04161a5a184a132a283a2848140)) = box29512_5_gram29_run0 := by decide +kernel

private theorem box29512_5_gram29_run : box29512_5_gram25_right.bind (run row29512Orientation.signs 9 0x87a4a740a04161a5a184a132a283a2848140) = box29512_5_gram29_run0 :=
  box29512_5_gram29_run0_eq

private def box29512_5_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_5_gram29_run0 0 0 0 8 (194598472380935) false).map Grid.toRows)
private def box29512_5_gram29_left : Option (Grid 12) := box29512_5_gram29_leftRows.map Grid.ofRows
private theorem box29512_5_gram29_left_eq : splitChild? row29512Orientation.signs box29512_5_gram29_run0 0 0 0 8 (194598472380935) false = box29512_5_gram29_left := by decide +kernel

private def box29512_5_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_5_gram29_run0 0 0 0 8 (194598472380935) true).map Grid.toRows)
private def box29512_5_gram29_right : Option (Grid 12) := box29512_5_gram29_rightRows.map Grid.ofRows
private theorem box29512_5_gram29_right_eq : splitChild? row29512Orientation.signs box29512_5_gram29_run0 0 0 0 8 (194598472380935) true = box29512_5_gram29_right := by decide +kernel

private def box29512_5_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_5_gram29_left.bind (run row29512Orientation.signs 19 0x817661a5a1656184a6726481a651a740a1406187a284a084a283647276814280874083408140))).map Grid.toRows)
private def box29512_5_gram30_run0 : Option (Grid 12) := box29512_5_gram30_run0Rows.map Grid.ofRows
private theorem box29512_5_gram30_run0_eq : (box29512_5_gram29_left.bind (run row29512Orientation.signs 19 0x817661a5a1656184a6726481a651a740a1406187a284a084a283647276814280874083408140)) = box29512_5_gram30_run0 := by decide +kernel

private theorem box29512_5_gram30_run : box29512_5_gram29_left.bind (run row29512Orientation.signs 19 0x817661a5a1656184a6726481a651a740a1406187a284a084a283647276814280874083408140) = box29512_5_gram30_run0 :=
  box29512_5_gram30_run0_eq

def box29512_5_gram30 : Tree 12 := .close 19 0x817661a5a1656184a6726481a651a740a1406187a284a084a283647276814280874083408140
private theorem box29512_5_gram30_checked : box29512_5_gram30.checkToFrom row29512Orientation.signs (fun _ => false) box29512_5_gram29_left = true :=
  Tree.checkToFrom_close_eq box29512_5_gram30_run (by decide +kernel)

private def box29512_5_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_5_gram29_right.bind (run row29512Orientation.signs 32 0x817661a5a165a684867276816481867187617140648761a5a1657082a67286726172768164818721a740714061a5a7847082a672617276818721a740a1402130a685a084a283218332808740834081408320))).map Grid.toRows)
private def box29512_5_gram31_run0 : Option (Grid 12) := box29512_5_gram31_run0Rows.map Grid.ofRows
private theorem box29512_5_gram31_run0_eq : (box29512_5_gram29_right.bind (run row29512Orientation.signs 32 0x817661a5a165a684867276816481867187617140648761a5a1657082a67286726172768164818721a740714061a5a7847082a672617276818721a740a1402130a685a084a283218332808740834081408320)) = box29512_5_gram31_run0 := by decide +kernel

private def box29512_5_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_5_gram31_run0.bind (run row29512Orientation.signs 9 0x817661a5a165a68486727681648186718761))).map Grid.toRows)
private def box29512_5_gram31_run32 : Option (Grid 12) := box29512_5_gram31_run32Rows.map Grid.ofRows
private theorem box29512_5_gram31_run32_eq : (box29512_5_gram31_run0.bind (run row29512Orientation.signs 9 0x817661a5a165a68486727681648186718761)) = box29512_5_gram31_run32 := by decide +kernel

private theorem box29512_5_gram31_run : box29512_5_gram29_right.bind (run row29512Orientation.signs 41 0x817661a5a165a684867276816481867187617140648761a5a1657082a67286726172768164818721a740714061a5a7847082a672617276818721a740a1402130a685a084a283218332808740834081408320) = box29512_5_gram31_run32 :=
  run_from_eq row29512Orientation.signs 32 9 0x817661a5a165a684867276816481867187617140648761a5a1657082a67286726172768164818721a740714061a5a7847082a672617276818721a740a1402130a685a084a283218332808740834081408320 box29512_5_gram31_run0_eq (box29512_5_gram31_run32_eq)

def box29512_5_gram31 : Tree 12 := .close 41 0x817661a5a165a684867276816481867187617140648761a5a1657082a67286726172768164818721a740714061a5a7847082a672617276818721a740a1402130a685a084a283218332808740834081408320
private theorem box29512_5_gram31_checked : box29512_5_gram31.checkToFrom row29512Orientation.signs (fun _ => false) box29512_5_gram29_right = true :=
  Tree.checkToFrom_close_eq box29512_5_gram31_run (by decide +kernel)

def box29512_5_gram29 : Tree 12 := .split 9 0x87a4a740a04161a5a184a132a283a2848140 0 8 (194598472380935) box29512_5_gram30 box29512_5_gram31
private theorem box29512_5_gram29_checked : box29512_5_gram29.checkToFrom row29512Orientation.signs (fun _ => false) box29512_5_gram25_right = true :=
  Tree.checkToFrom_split_eq box29512_5_gram29_run box29512_5_gram29_left_eq box29512_5_gram29_right_eq box29512_5_gram30_checked box29512_5_gram31_checked

def box29512_5_gram25 : Tree 12 := .split 6 0xa28481302130328083408320 4 8 (-124182835430300) box29512_5_gram26 box29512_5_gram29
private theorem box29512_5_gram25_checked : box29512_5_gram25.checkToFrom row29512Orientation.signs (fun _ => false) box29512_5_gram21_right = true :=
  Tree.checkToFrom_split_eq box29512_5_gram25_run box29512_5_gram25_left_eq box29512_5_gram25_right_eq box29512_5_gram26_checked box29512_5_gram29_checked

def box29512_5_gram21 : Tree 12 := .split 1 0x8374 0 8 (183192446181761) box29512_5_gram22 box29512_5_gram25
private theorem box29512_5_gram21_checked : box29512_5_gram21.checkToFrom row29512Orientation.signs (fun _ => false) box29512_5_gram15_right = true :=
  Tree.checkToFrom_split_eq box29512_5_gram21_run box29512_5_gram21_left_eq box29512_5_gram21_right_eq box29512_5_gram22_checked box29512_5_gram25_checked

def box29512_5_gram15 : Tree 12 := .split 1 0x8320 4 8 (-135871644451701) box29512_5_gram16 box29512_5_gram21
private theorem box29512_5_gram15_checked : box29512_5_gram15.checkToFrom row29512Orientation.signs (fun _ => false) box29512_5_gram7_right = true :=
  Tree.checkToFrom_split_eq box29512_5_gram15_run box29512_5_gram15_left_eq box29512_5_gram15_right_eq box29512_5_gram16_checked box29512_5_gram21_checked

def box29512_5_gram7 : Tree 12 := .split 0 0x0 0 8 (160380393783412) box29512_5_gram8 box29512_5_gram15
private theorem box29512_5_gram7_checked : box29512_5_gram7.checkToFrom row29512Orientation.signs (fun _ => false) box29512_5_gram5_right = true :=
  Tree.checkToFrom_split_eq box29512_5_gram7_run box29512_5_gram7_left_eq box29512_5_gram7_right_eq box29512_5_gram8_checked box29512_5_gram15_checked

def box29512_5_gram5 : Tree 12 := .split 0 0x0 4 8 (-159249262494504) box29512_5_gram6 box29512_5_gram7
private theorem box29512_5_gram5_checked : box29512_5_gram5.checkToFrom row29512Orientation.signs (fun _ => false) box29512_5_gram1_right = true :=
  Tree.checkToFrom_split_eq box29512_5_gram5_run box29512_5_gram5_left_eq box29512_5_gram5_right_eq box29512_5_gram6_checked box29512_5_gram7_checked

def box29512_5_gram1 : Tree 12 := .split 0 0x0 0 8 (114756288986714) box29512_5_gram2 box29512_5_gram5
theorem box29512_5_gram1_checked : box29512_5_gram1.checkToFrom row29512Orientation.signs (fun _ => false) box29512_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box29512_5_gram1_run box29512_5_gram1_left_eq box29512_5_gram1_right_eq box29512_5_gram2_checked box29512_5_gram5_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
