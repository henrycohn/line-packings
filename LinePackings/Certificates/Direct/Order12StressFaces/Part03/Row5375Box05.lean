module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part03.Row5375Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part03.Row5375Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 5375 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box5375_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row5375Pattern row5375Cuts (205635062673177, 206004498580110)))).map Grid.toRows)
private def box5375_5_start : Option (Grid 12) := box5375_5_startRows.map Grid.ofRows
private theorem box5375_5_start_eq : (some (angleStart row5375Pattern row5375Cuts (205635062673177, 206004498580110))) = box5375_5_start := by decide +kernel

private def box5375_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_5_start.bind (run row5375Orientation.signs 8 0x3261213032612130321032612130321074a8ba87516332614031213051203210))).map Grid.toRows)
private def box5375_5_gram0_run0 : Option (Grid 12) := box5375_5_gram0_run0Rows.map Grid.ofRows
private theorem box5375_5_gram0_run0_eq : (box5375_5_start.bind (run row5375Orientation.signs 8 0x3261213032612130321032612130321074a8ba87516332614031213051203210)) = box5375_5_gram0_run0 := by decide +kernel

private def box5375_5_gram0_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_5_gram0_run0.bind (run row5375Orientation.signs 8 0x32612130326121303210326121303210))).map Grid.toRows)
private def box5375_5_gram0_run8 : Option (Grid 12) := box5375_5_gram0_run8Rows.map Grid.ofRows
private theorem box5375_5_gram0_run8_eq : (box5375_5_gram0_run0.bind (run row5375Orientation.signs 8 0x32612130326121303210326121303210)) = box5375_5_gram0_run8 := by decide +kernel

private theorem box5375_5_gram0_run : box5375_5_start.bind (run row5375Orientation.signs 16 0x3261213032612130321032612130321074a8ba87516332614031213051203210) = box5375_5_gram0_run8 :=
  run_from_eq row5375Orientation.signs 8 8 0x3261213032612130321032612130321074a8ba87516332614031213051203210 box5375_5_gram0_run0_eq (box5375_5_gram0_run8_eq)

private def box5375_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_5_gram0_run8 0 0 6 8 (-112494026408898) false).map Grid.toRows)
private def box5375_5_gram0_left : Option (Grid 12) := box5375_5_gram0_leftRows.map Grid.ofRows
private theorem box5375_5_gram0_left_eq : splitChild? row5375Orientation.signs box5375_5_gram0_run8 0 0 6 8 (-112494026408898) false = box5375_5_gram0_left := by decide +kernel

private def box5375_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_5_gram0_run8 0 0 6 8 (-112494026408898) true).map Grid.toRows)
private def box5375_5_gram0_right : Option (Grid 12) := box5375_5_gram0_rightRows.map Grid.ofRows
private theorem box5375_5_gram0_right_eq : splitChild? row5375Orientation.signs box5375_5_gram0_run8 0 0 6 8 (-112494026408898) true = box5375_5_gram0_right := by decide +kernel

private def box5375_5_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_5_gram0_left.bind (run row5375Orientation.signs 8 0x21303210326121303210a68783b632612130762032106032326121303210326121303210))).map Grid.toRows)
private def box5375_5_gram1_run0 : Option (Grid 12) := box5375_5_gram1_run0Rows.map Grid.ofRows
private theorem box5375_5_gram1_run0_eq : (box5375_5_gram0_left.bind (run row5375Orientation.signs 8 0x21303210326121303210a68783b632612130762032106032326121303210326121303210)) = box5375_5_gram1_run0 := by decide +kernel

private def box5375_5_gram1_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_5_gram1_run0.bind (run row5375Orientation.signs 8 0x21303210326121303210a68783b6326121307620))).map Grid.toRows)
private def box5375_5_gram1_run8 : Option (Grid 12) := box5375_5_gram1_run8Rows.map Grid.ofRows
private theorem box5375_5_gram1_run8_eq : (box5375_5_gram1_run0.bind (run row5375Orientation.signs 8 0x21303210326121303210a68783b6326121307620)) = box5375_5_gram1_run8 := by decide +kernel

private def box5375_5_gram1_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_5_gram1_run8.bind (run row5375Orientation.signs 2 0x21303210))).map Grid.toRows)
private def box5375_5_gram1_run16 : Option (Grid 12) := box5375_5_gram1_run16Rows.map Grid.ofRows
private theorem box5375_5_gram1_run16_eq : (box5375_5_gram1_run8.bind (run row5375Orientation.signs 2 0x21303210)) = box5375_5_gram1_run16 := by decide +kernel

private theorem box5375_5_gram1_run : box5375_5_gram0_left.bind (run row5375Orientation.signs 18 0x21303210326121303210a68783b632612130762032106032326121303210326121303210) = box5375_5_gram1_run16 :=
  run_from_eq row5375Orientation.signs 8 10 0x21303210326121303210a68783b632612130762032106032326121303210326121303210 box5375_5_gram1_run0_eq (run_from_eq row5375Orientation.signs 8 2 0x21303210326121303210a68783b6326121307620 box5375_5_gram1_run8_eq (box5375_5_gram1_run16_eq))

private def box5375_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_5_gram1_run16 0 0 10 11 (-104271133122323) false).map Grid.toRows)
private def box5375_5_gram1_left : Option (Grid 12) := box5375_5_gram1_leftRows.map Grid.ofRows
private theorem box5375_5_gram1_left_eq : splitChild? row5375Orientation.signs box5375_5_gram1_run16 0 0 10 11 (-104271133122323) false = box5375_5_gram1_left := by decide +kernel

private def box5375_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_5_gram1_run16 0 0 10 11 (-104271133122323) true).map Grid.toRows)
private def box5375_5_gram1_right : Option (Grid 12) := box5375_5_gram1_rightRows.map Grid.ofRows
private theorem box5375_5_gram1_right_eq : splitChild? row5375Orientation.signs box5375_5_gram1_run16 0 0 10 11 (-104271133122323) true = box5375_5_gram1_right := by decide +kernel

private def box5375_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_5_gram1_left.bind (run row5375Orientation.signs 8 0x427072404230432042a832a782a5a354a25443524251324140314310421074a854a8438742a55184817471634031a4b976b874a854a843a8a3b783a774a5ba84a4b9b7a9b4a9b4a8a3b7))).map Grid.toRows)
private def box5375_5_gram2_run0 : Option (Grid 12) := box5375_5_gram2_run0Rows.map Grid.ofRows
private theorem box5375_5_gram2_run0_eq : (box5375_5_gram1_left.bind (run row5375Orientation.signs 8 0x427072404230432042a832a782a5a354a25443524251324140314310421074a854a8438742a55184817471634031a4b976b874a854a843a8a3b783a774a5ba84a4b9b7a9b4a9b4a8a3b7)) = box5375_5_gram2_run0 := by decide +kernel

private def box5375_5_gram2_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_5_gram2_run0.bind (run row5375Orientation.signs 8 0x427072404230432042a832a782a5a354a25443524251324140314310421074a854a8438742a55184817471634031a4b976b874a854a843a8a3b7))).map Grid.toRows)
private def box5375_5_gram2_run8 : Option (Grid 12) := box5375_5_gram2_run8Rows.map Grid.ofRows
private theorem box5375_5_gram2_run8_eq : (box5375_5_gram2_run0.bind (run row5375Orientation.signs 8 0x427072404230432042a832a782a5a354a25443524251324140314310421074a854a8438742a55184817471634031a4b976b874a854a843a8a3b7)) = box5375_5_gram2_run8 := by decide +kernel

private def box5375_5_gram2_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_5_gram2_run8.bind (run row5375Orientation.signs 8 0x427072404230432042a832a782a5a354a25443524251324140314310421074a854a8438742a551848174))).map Grid.toRows)
private def box5375_5_gram2_run16 : Option (Grid 12) := box5375_5_gram2_run16Rows.map Grid.ofRows
private theorem box5375_5_gram2_run16_eq : (box5375_5_gram2_run8.bind (run row5375Orientation.signs 8 0x427072404230432042a832a782a5a354a25443524251324140314310421074a854a8438742a551848174)) = box5375_5_gram2_run16 := by decide +kernel

private def box5375_5_gram2_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_5_gram2_run16.bind (run row5375Orientation.signs 8 0x427072404230432042a832a782a5a354a2544352425132414031))).map Grid.toRows)
private def box5375_5_gram2_run24 : Option (Grid 12) := box5375_5_gram2_run24Rows.map Grid.ofRows
private theorem box5375_5_gram2_run24_eq : (box5375_5_gram2_run16.bind (run row5375Orientation.signs 8 0x427072404230432042a832a782a5a354a2544352425132414031)) = box5375_5_gram2_run24 := by decide +kernel

private def box5375_5_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_5_gram2_run24.bind (run row5375Orientation.signs 5 0x427072404230432042a8))).map Grid.toRows)
private def box5375_5_gram2_run32 : Option (Grid 12) := box5375_5_gram2_run32Rows.map Grid.ofRows
private theorem box5375_5_gram2_run32_eq : (box5375_5_gram2_run24.bind (run row5375Orientation.signs 5 0x427072404230432042a8)) = box5375_5_gram2_run32 := by decide +kernel

private theorem box5375_5_gram2_run : box5375_5_gram1_left.bind (run row5375Orientation.signs 37 0x427072404230432042a832a782a5a354a25443524251324140314310421074a854a8438742a55184817471634031a4b976b874a854a843a8a3b783a774a5ba84a4b9b7a9b4a9b4a8a3b7) = box5375_5_gram2_run32 :=
  run_from_eq row5375Orientation.signs 8 29 0x427072404230432042a832a782a5a354a25443524251324140314310421074a854a8438742a55184817471634031a4b976b874a854a843a8a3b783a774a5ba84a4b9b7a9b4a9b4a8a3b7 box5375_5_gram2_run0_eq (run_from_eq row5375Orientation.signs 8 21 0x427072404230432042a832a782a5a354a25443524251324140314310421074a854a8438742a55184817471634031a4b976b874a854a843a8a3b7 box5375_5_gram2_run8_eq (run_from_eq row5375Orientation.signs 8 13 0x427072404230432042a832a782a5a354a25443524251324140314310421074a854a8438742a551848174 box5375_5_gram2_run16_eq (run_from_eq row5375Orientation.signs 8 5 0x427072404230432042a832a782a5a354a2544352425132414031 box5375_5_gram2_run24_eq (box5375_5_gram2_run32_eq))))

def box5375_5_gram2 : Tree 12 := .close 37 0x427072404230432042a832a782a5a354a25443524251324140314310421074a854a8438742a55184817471634031a4b976b874a854a843a8a3b783a774a5ba84a4b9b7a9b4a9b4a8a3b7
private theorem box5375_5_gram2_checked : box5375_5_gram2.checkToFrom row5375Orientation.signs (fun _ => false) box5375_5_gram1_left = true :=
  Tree.checkToFrom_close_eq box5375_5_gram2_run (by decide +kernel)

private def box5375_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_5_gram1_right.bind (run row5375Orientation.signs 2 0x65b8b5a7))).map Grid.toRows)
private def box5375_5_gram3_run0 : Option (Grid 12) := box5375_5_gram3_run0Rows.map Grid.ofRows
private theorem box5375_5_gram3_run0_eq : (box5375_5_gram1_right.bind (run row5375Orientation.signs 2 0x65b8b5a7)) = box5375_5_gram3_run0 := by decide +kernel

private theorem box5375_5_gram3_run : box5375_5_gram1_right.bind (run row5375Orientation.signs 2 0x65b8b5a7) = box5375_5_gram3_run0 :=
  box5375_5_gram3_run0_eq

private def box5375_5_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_5_gram3_run0 0 0 6 8 (-159249262494504) false).map Grid.toRows)
private def box5375_5_gram3_left : Option (Grid 12) := box5375_5_gram3_leftRows.map Grid.ofRows
private theorem box5375_5_gram3_left_eq : splitChild? row5375Orientation.signs box5375_5_gram3_run0 0 0 6 8 (-159249262494504) false = box5375_5_gram3_left := by decide +kernel

private def box5375_5_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_5_gram3_run0 0 0 6 8 (-159249262494504) true).map Grid.toRows)
private def box5375_5_gram3_right : Option (Grid 12) := box5375_5_gram3_rightRows.map Grid.ofRows
private theorem box5375_5_gram3_right_eq : splitChild? row5375Orientation.signs box5375_5_gram3_run0 0 0 6 8 (-159249262494504) true = box5375_5_gram3_right := by decide +kernel

private def box5375_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_5_gram3_left.bind (run row5375Orientation.signs 6 0x2063607276a8a6b7a6877685))).map Grid.toRows)
private def box5375_5_gram4_run0 : Option (Grid 12) := box5375_5_gram4_run0Rows.map Grid.ofRows
private theorem box5375_5_gram4_run0_eq : (box5375_5_gram3_left.bind (run row5375Orientation.signs 6 0x2063607276a8a6b7a6877685)) = box5375_5_gram4_run0 := by decide +kernel

private theorem box5375_5_gram4_run : box5375_5_gram3_left.bind (run row5375Orientation.signs 6 0x2063607276a8a6b7a6877685) = box5375_5_gram4_run0 :=
  box5375_5_gram4_run0_eq

def box5375_5_gram4 : Tree 12 := .close 6 0x2063607276a8a6b7a6877685
private theorem box5375_5_gram4_checked : box5375_5_gram4.checkToFrom row5375Orientation.signs (fun _ => false) box5375_5_gram3_left = true :=
  Tree.checkToFrom_close_eq box5375_5_gram4_run (by decide +kernel)

private def box5375_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_5_gram3_right.bind (run row5375Orientation.signs 2 0x65a77685))).map Grid.toRows)
private def box5375_5_gram5_run0 : Option (Grid 12) := box5375_5_gram5_run0Rows.map Grid.ofRows
private theorem box5375_5_gram5_run0_eq : (box5375_5_gram3_right.bind (run row5375Orientation.signs 2 0x65a77685)) = box5375_5_gram5_run0 := by decide +kernel

private theorem box5375_5_gram5_run : box5375_5_gram3_right.bind (run row5375Orientation.signs 2 0x65a77685) = box5375_5_gram5_run0 :=
  box5375_5_gram5_run0_eq

private def box5375_5_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_5_gram5_run0 0 0 10 11 (-61627343680005) false).map Grid.toRows)
private def box5375_5_gram5_left : Option (Grid 12) := box5375_5_gram5_leftRows.map Grid.ofRows
private theorem box5375_5_gram5_left_eq : splitChild? row5375Orientation.signs box5375_5_gram5_run0 0 0 10 11 (-61627343680005) false = box5375_5_gram5_left := by decide +kernel

private def box5375_5_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_5_gram5_run0 0 0 10 11 (-61627343680005) true).map Grid.toRows)
private def box5375_5_gram5_right : Option (Grid 12) := box5375_5_gram5_rightRows.map Grid.ofRows
private theorem box5375_5_gram5_right_eq : splitChild? row5375Orientation.signs box5375_5_gram5_run0 0 0 10 11 (-61627343680005) true = box5375_5_gram5_right := by decide +kernel

private def box5375_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_5_gram5_left.bind (run row5375Orientation.signs 8 0xa075a065a0635062a652605265b8b5a8a3b7b5a7b37676b8b7a8))).map Grid.toRows)
private def box5375_5_gram6_run0 : Option (Grid 12) := box5375_5_gram6_run0Rows.map Grid.ofRows
private theorem box5375_5_gram6_run0_eq : (box5375_5_gram5_left.bind (run row5375Orientation.signs 8 0xa075a065a0635062a652605265b8b5a8a3b7b5a7b37676b8b7a8)) = box5375_5_gram6_run0 := by decide +kernel

private def box5375_5_gram6_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_5_gram6_run0.bind (run row5375Orientation.signs 5 0xa075a065a0635062a652))).map Grid.toRows)
private def box5375_5_gram6_run8 : Option (Grid 12) := box5375_5_gram6_run8Rows.map Grid.ofRows
private theorem box5375_5_gram6_run8_eq : (box5375_5_gram6_run0.bind (run row5375Orientation.signs 5 0xa075a065a0635062a652)) = box5375_5_gram6_run8 := by decide +kernel

private theorem box5375_5_gram6_run : box5375_5_gram5_left.bind (run row5375Orientation.signs 13 0xa075a065a0635062a652605265b8b5a8a3b7b5a7b37676b8b7a8) = box5375_5_gram6_run8 :=
  run_from_eq row5375Orientation.signs 8 5 0xa075a065a0635062a652605265b8b5a8a3b7b5a7b37676b8b7a8 box5375_5_gram6_run0_eq (box5375_5_gram6_run8_eq)

def box5375_5_gram6 : Tree 12 := .close 13 0xa075a065a0635062a652605265b8b5a8a3b7b5a7b37676b8b7a8
private theorem box5375_5_gram6_checked : box5375_5_gram6.checkToFrom row5375Orientation.signs (fun _ => false) box5375_5_gram5_left = true :=
  Tree.checkToFrom_close_eq box5375_5_gram6_run (by decide +kernel)

private def box5375_5_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_5_gram5_right.bind (run row5375Orientation.signs 3 0x65b8b5a8b5a7))).map Grid.toRows)
private def box5375_5_gram7_run0 : Option (Grid 12) := box5375_5_gram7_run0Rows.map Grid.ofRows
private theorem box5375_5_gram7_run0_eq : (box5375_5_gram5_right.bind (run row5375Orientation.signs 3 0x65b8b5a8b5a7)) = box5375_5_gram7_run0 := by decide +kernel

private theorem box5375_5_gram7_run : box5375_5_gram5_right.bind (run row5375Orientation.signs 3 0x65b8b5a8b5a7) = box5375_5_gram7_run0 :=
  box5375_5_gram7_run0_eq

def box5375_5_gram7 : Tree 12 := .close 3 0x65b8b5a8b5a7
private theorem box5375_5_gram7_checked : box5375_5_gram7.checkToFrom row5375Orientation.signs (fun _ => false) box5375_5_gram5_right = true :=
  Tree.checkToFrom_close_eq box5375_5_gram7_run (by decide +kernel)

def box5375_5_gram5 : Tree 12 := .split 2 0x65a77685 10 11 (-61627343680005) box5375_5_gram6 box5375_5_gram7
private theorem box5375_5_gram5_checked : box5375_5_gram5.checkToFrom row5375Orientation.signs (fun _ => false) box5375_5_gram3_right = true :=
  Tree.checkToFrom_split_eq box5375_5_gram5_run box5375_5_gram5_left_eq box5375_5_gram5_right_eq box5375_5_gram6_checked box5375_5_gram7_checked

def box5375_5_gram3 : Tree 12 := .split 2 0x65b8b5a7 6 8 (-159249262494504) box5375_5_gram4 box5375_5_gram5
private theorem box5375_5_gram3_checked : box5375_5_gram3.checkToFrom row5375Orientation.signs (fun _ => false) box5375_5_gram1_right = true :=
  Tree.checkToFrom_split_eq box5375_5_gram3_run box5375_5_gram3_left_eq box5375_5_gram3_right_eq box5375_5_gram4_checked box5375_5_gram5_checked

def box5375_5_gram1 : Tree 12 := .split 18 0x21303210326121303210a68783b632612130762032106032326121303210326121303210 10 11 (-104271133122323) box5375_5_gram2 box5375_5_gram3
private theorem box5375_5_gram1_checked : box5375_5_gram1.checkToFrom row5375Orientation.signs (fun _ => false) box5375_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box5375_5_gram1_run box5375_5_gram1_left_eq box5375_5_gram1_right_eq box5375_5_gram2_checked box5375_5_gram3_checked

private def box5375_5_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_5_gram0_right.bind (run row5375Orientation.signs 8 0x6572762060323210b37676b35062213076203210b3766032326121303210))).map Grid.toRows)
private def box5375_5_gram8_run0 : Option (Grid 12) := box5375_5_gram8_run0Rows.map Grid.ofRows
private theorem box5375_5_gram8_run0_eq : (box5375_5_gram0_right.bind (run row5375Orientation.signs 8 0x6572762060323210b37676b35062213076203210b3766032326121303210)) = box5375_5_gram8_run0 := by decide +kernel

private def box5375_5_gram8_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_5_gram8_run0.bind (run row5375Orientation.signs 7 0x6572762060323210b37676b35062))).map Grid.toRows)
private def box5375_5_gram8_run8 : Option (Grid 12) := box5375_5_gram8_run8Rows.map Grid.ofRows
private theorem box5375_5_gram8_run8_eq : (box5375_5_gram8_run0.bind (run row5375Orientation.signs 7 0x6572762060323210b37676b35062)) = box5375_5_gram8_run8 := by decide +kernel

private theorem box5375_5_gram8_run : box5375_5_gram0_right.bind (run row5375Orientation.signs 15 0x6572762060323210b37676b35062213076203210b3766032326121303210) = box5375_5_gram8_run8 :=
  run_from_eq row5375Orientation.signs 8 7 0x6572762060323210b37676b35062213076203210b3766032326121303210 box5375_5_gram8_run0_eq (box5375_5_gram8_run8_eq)

private def box5375_5_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_5_gram8_run8 0 0 10 11 (-104271133122323) false).map Grid.toRows)
private def box5375_5_gram8_left : Option (Grid 12) := box5375_5_gram8_leftRows.map Grid.ofRows
private theorem box5375_5_gram8_left_eq : splitChild? row5375Orientation.signs box5375_5_gram8_run8 0 0 10 11 (-104271133122323) false = box5375_5_gram8_left := by decide +kernel

private def box5375_5_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_5_gram8_run8 0 0 10 11 (-104271133122323) true).map Grid.toRows)
private def box5375_5_gram8_right : Option (Grid 12) := box5375_5_gram8_rightRows.map Grid.ofRows
private theorem box5375_5_gram8_right_eq : splitChild? row5375Orientation.signs box5375_5_gram8_run8 0 0 10 11 (-104271133122323) true = box5375_5_gram8_right := by decide +kernel

private def box5375_5_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_5_gram8_left.bind (run row5375Orientation.signs 8 0x54314387518751b6b184718481545142425174a854a8427551848174a4b974a854a874a5ba84a4b9b4a965b8b5a8b4a8))).map Grid.toRows)
private def box5375_5_gram9_run0 : Option (Grid 12) := box5375_5_gram9_run0Rows.map Grid.ofRows
private theorem box5375_5_gram9_run0_eq : (box5375_5_gram8_left.bind (run row5375Orientation.signs 8 0x54314387518751b6b184718481545142425174a854a8427551848174a4b974a854a874a5ba84a4b9b4a965b8b5a8b4a8)) = box5375_5_gram9_run0 := by decide +kernel

private def box5375_5_gram9_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_5_gram9_run0.bind (run row5375Orientation.signs 8 0x54314387518751b6b184718481545142425174a854a8427551848174a4b974a8))).map Grid.toRows)
private def box5375_5_gram9_run8 : Option (Grid 12) := box5375_5_gram9_run8Rows.map Grid.ofRows
private theorem box5375_5_gram9_run8_eq : (box5375_5_gram9_run0.bind (run row5375Orientation.signs 8 0x54314387518751b6b184718481545142425174a854a8427551848174a4b974a8)) = box5375_5_gram9_run8 := by decide +kernel

private def box5375_5_gram9_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_5_gram9_run8.bind (run row5375Orientation.signs 8 0x54314387518751b6b184718481545142))).map Grid.toRows)
private def box5375_5_gram9_run16 : Option (Grid 12) := box5375_5_gram9_run16Rows.map Grid.ofRows
private theorem box5375_5_gram9_run16_eq : (box5375_5_gram9_run8.bind (run row5375Orientation.signs 8 0x54314387518751b6b184718481545142)) = box5375_5_gram9_run16 := by decide +kernel

private theorem box5375_5_gram9_run : box5375_5_gram8_left.bind (run row5375Orientation.signs 24 0x54314387518751b6b184718481545142425174a854a8427551848174a4b974a854a874a5ba84a4b9b4a965b8b5a8b4a8) = box5375_5_gram9_run16 :=
  run_from_eq row5375Orientation.signs 8 16 0x54314387518751b6b184718481545142425174a854a8427551848174a4b974a854a874a5ba84a4b9b4a965b8b5a8b4a8 box5375_5_gram9_run0_eq (run_from_eq row5375Orientation.signs 8 8 0x54314387518751b6b184718481545142425174a854a8427551848174a4b974a8 box5375_5_gram9_run8_eq (box5375_5_gram9_run16_eq))

def box5375_5_gram9 : Tree 12 := .close 24 0x54314387518751b6b184718481545142425174a854a8427551848174a4b974a854a874a5ba84a4b9b4a965b8b5a8b4a8
private theorem box5375_5_gram9_checked : box5375_5_gram9.checkToFrom row5375Orientation.signs (fun _ => false) box5375_5_gram8_left = true :=
  Tree.checkToFrom_close_eq box5375_5_gram9_run (by decide +kernel)

private theorem box5375_5_gram10_run : box5375_5_gram8_right.bind (run row5375Orientation.signs 0 0x0) = box5375_5_gram8_right :=
  run_from_zero row5375Orientation.signs 0 box5375_5_gram8_right

private def box5375_5_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_5_gram8_right 0 0 6 8 (-65738790323292) false).map Grid.toRows)
private def box5375_5_gram10_left : Option (Grid 12) := box5375_5_gram10_leftRows.map Grid.ofRows
private theorem box5375_5_gram10_left_eq : splitChild? row5375Orientation.signs box5375_5_gram8_right 0 0 6 8 (-65738790323292) false = box5375_5_gram10_left := by decide +kernel

private def box5375_5_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_5_gram8_right 0 0 6 8 (-65738790323292) true).map Grid.toRows)
private def box5375_5_gram10_right : Option (Grid 12) := box5375_5_gram10_rightRows.map Grid.ofRows
private theorem box5375_5_gram10_right_eq : splitChild? row5375Orientation.signs box5375_5_gram8_right 0 0 6 8 (-65738790323292) true = box5375_5_gram10_right := by decide +kernel

private theorem box5375_5_gram11_run : box5375_5_gram10_left.bind (run row5375Orientation.signs 0 0x0) = box5375_5_gram10_left :=
  run_from_zero row5375Orientation.signs 0 box5375_5_gram10_left

private def box5375_5_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_5_gram10_left 0 0 10 11 (-61627343680005) false).map Grid.toRows)
private def box5375_5_gram11_left : Option (Grid 12) := box5375_5_gram11_leftRows.map Grid.ofRows
private theorem box5375_5_gram11_left_eq : splitChild? row5375Orientation.signs box5375_5_gram10_left 0 0 10 11 (-61627343680005) false = box5375_5_gram11_left := by decide +kernel

private def box5375_5_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_5_gram10_left 0 0 10 11 (-61627343680005) true).map Grid.toRows)
private def box5375_5_gram11_right : Option (Grid 12) := box5375_5_gram11_rightRows.map Grid.ofRows
private theorem box5375_5_gram11_right_eq : splitChild? row5375Orientation.signs box5375_5_gram10_left 0 0 10 11 (-61627343680005) true = box5375_5_gram11_right := by decide +kernel

private def box5375_5_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_5_gram11_left.bind (run row5375Orientation.signs 8 0x5310518771858175518781a6a154a173a3b7518781a6b376a15476a8a17371535130a6b8a6855162506265b8b5a865a8a6b7a3b7b5a7a4b9b7a8b4a8))).map Grid.toRows)
private def box5375_5_gram12_run0 : Option (Grid 12) := box5375_5_gram12_run0Rows.map Grid.ofRows
private theorem box5375_5_gram12_run0_eq : (box5375_5_gram11_left.bind (run row5375Orientation.signs 8 0x5310518771858175518781a6a154a173a3b7518781a6b376a15476a8a17371535130a6b8a6855162506265b8b5a865a8a6b7a3b7b5a7a4b9b7a8b4a8)) = box5375_5_gram12_run0 := by decide +kernel

private def box5375_5_gram12_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_5_gram12_run0.bind (run row5375Orientation.signs 8 0x5310518771858175518781a6a154a173a3b7518781a6b376a15476a8a17371535130a6b8a6855162506265b8))).map Grid.toRows)
private def box5375_5_gram12_run8 : Option (Grid 12) := box5375_5_gram12_run8Rows.map Grid.ofRows
private theorem box5375_5_gram12_run8_eq : (box5375_5_gram12_run0.bind (run row5375Orientation.signs 8 0x5310518771858175518781a6a154a173a3b7518781a6b376a15476a8a17371535130a6b8a6855162506265b8)) = box5375_5_gram12_run8 := by decide +kernel

private def box5375_5_gram12_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_5_gram12_run8.bind (run row5375Orientation.signs 8 0x5310518771858175518781a6a154a173a3b7518781a6b376a15476a8))).map Grid.toRows)
private def box5375_5_gram12_run16 : Option (Grid 12) := box5375_5_gram12_run16Rows.map Grid.ofRows
private theorem box5375_5_gram12_run16_eq : (box5375_5_gram12_run8.bind (run row5375Orientation.signs 8 0x5310518771858175518781a6a154a173a3b7518781a6b376a15476a8)) = box5375_5_gram12_run16 := by decide +kernel

private def box5375_5_gram12_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_5_gram12_run16.bind (run row5375Orientation.signs 6 0x5310518771858175518781a6))).map Grid.toRows)
private def box5375_5_gram12_run24 : Option (Grid 12) := box5375_5_gram12_run24Rows.map Grid.ofRows
private theorem box5375_5_gram12_run24_eq : (box5375_5_gram12_run16.bind (run row5375Orientation.signs 6 0x5310518771858175518781a6)) = box5375_5_gram12_run24 := by decide +kernel

private theorem box5375_5_gram12_run : box5375_5_gram11_left.bind (run row5375Orientation.signs 30 0x5310518771858175518781a6a154a173a3b7518781a6b376a15476a8a17371535130a6b8a6855162506265b8b5a865a8a6b7a3b7b5a7a4b9b7a8b4a8) = box5375_5_gram12_run24 :=
  run_from_eq row5375Orientation.signs 8 22 0x5310518771858175518781a6a154a173a3b7518781a6b376a15476a8a17371535130a6b8a6855162506265b8b5a865a8a6b7a3b7b5a7a4b9b7a8b4a8 box5375_5_gram12_run0_eq (run_from_eq row5375Orientation.signs 8 14 0x5310518771858175518781a6a154a173a3b7518781a6b376a15476a8a17371535130a6b8a6855162506265b8 box5375_5_gram12_run8_eq (run_from_eq row5375Orientation.signs 8 6 0x5310518771858175518781a6a154a173a3b7518781a6b376a15476a8 box5375_5_gram12_run16_eq (box5375_5_gram12_run24_eq)))

def box5375_5_gram12 : Tree 12 := .close 30 0x5310518771858175518781a6a154a173a3b7518781a6b376a15476a8a17371535130a6b8a6855162506265b8b5a865a8a6b7a3b7b5a7a4b9b7a8b4a8
private theorem box5375_5_gram12_checked : box5375_5_gram12.checkToFrom row5375Orientation.signs (fun _ => false) box5375_5_gram11_left = true :=
  Tree.checkToFrom_close_eq box5375_5_gram12_run (by decide +kernel)

private def box5375_5_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_5_gram11_right.bind (run row5375Orientation.signs 8 0x4370745043505430431054b8b49540755062605265b8b5a8b5a7))).map Grid.toRows)
private def box5375_5_gram13_run0 : Option (Grid 12) := box5375_5_gram13_run0Rows.map Grid.ofRows
private theorem box5375_5_gram13_run0_eq : (box5375_5_gram11_right.bind (run row5375Orientation.signs 8 0x4370745043505430431054b8b49540755062605265b8b5a8b5a7)) = box5375_5_gram13_run0 := by decide +kernel

private def box5375_5_gram13_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_5_gram13_run0.bind (run row5375Orientation.signs 5 0x43707450435054304310))).map Grid.toRows)
private def box5375_5_gram13_run8 : Option (Grid 12) := box5375_5_gram13_run8Rows.map Grid.ofRows
private theorem box5375_5_gram13_run8_eq : (box5375_5_gram13_run0.bind (run row5375Orientation.signs 5 0x43707450435054304310)) = box5375_5_gram13_run8 := by decide +kernel

private theorem box5375_5_gram13_run : box5375_5_gram11_right.bind (run row5375Orientation.signs 13 0x4370745043505430431054b8b49540755062605265b8b5a8b5a7) = box5375_5_gram13_run8 :=
  run_from_eq row5375Orientation.signs 8 5 0x4370745043505430431054b8b49540755062605265b8b5a8b5a7 box5375_5_gram13_run0_eq (box5375_5_gram13_run8_eq)

def box5375_5_gram13 : Tree 12 := .close 13 0x4370745043505430431054b8b49540755062605265b8b5a8b5a7
private theorem box5375_5_gram13_checked : box5375_5_gram13.checkToFrom row5375Orientation.signs (fun _ => false) box5375_5_gram11_right = true :=
  Tree.checkToFrom_close_eq box5375_5_gram13_run (by decide +kernel)

def box5375_5_gram11 : Tree 12 := .split 0 0x0 10 11 (-61627343680005) box5375_5_gram12 box5375_5_gram13
private theorem box5375_5_gram11_checked : box5375_5_gram11.checkToFrom row5375Orientation.signs (fun _ => false) box5375_5_gram10_left = true :=
  Tree.checkToFrom_split_eq box5375_5_gram11_run box5375_5_gram11_left_eq box5375_5_gram11_right_eq box5375_5_gram12_checked box5375_5_gram13_checked

private def box5375_5_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_5_gram10_right.bind (run row5375Orientation.signs 1 0x8261))).map Grid.toRows)
private def box5375_5_gram14_run0 : Option (Grid 12) := box5375_5_gram14_run0Rows.map Grid.ofRows
private theorem box5375_5_gram14_run0_eq : (box5375_5_gram10_right.bind (run row5375Orientation.signs 1 0x8261)) = box5375_5_gram14_run0 := by decide +kernel

private theorem box5375_5_gram14_run : box5375_5_gram10_right.bind (run row5375Orientation.signs 1 0x8261) = box5375_5_gram14_run0 :=
  box5375_5_gram14_run0_eq

private def box5375_5_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_5_gram14_run0 0 0 10 11 (-61627343680005) false).map Grid.toRows)
private def box5375_5_gram14_left : Option (Grid 12) := box5375_5_gram14_leftRows.map Grid.ofRows
private theorem box5375_5_gram14_left_eq : splitChild? row5375Orientation.signs box5375_5_gram14_run0 0 0 10 11 (-61627343680005) false = box5375_5_gram14_left := by decide +kernel

private def box5375_5_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_5_gram14_run0 0 0 10 11 (-61627343680005) true).map Grid.toRows)
private def box5375_5_gram14_right : Option (Grid 12) := box5375_5_gram14_rightRows.map Grid.ofRows
private theorem box5375_5_gram14_right_eq : splitChild? row5375Orientation.signs box5375_5_gram14_run0 0 0 10 11 (-61627343680005) true = box5375_5_gram14_right := by decide +kernel

private def box5375_5_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_5_gram14_left.bind (run row5375Orientation.signs 5 0xb5a8b5a797bab7a8b4a8))).map Grid.toRows)
private def box5375_5_gram15_run0 : Option (Grid 12) := box5375_5_gram15_run0Rows.map Grid.ofRows
private theorem box5375_5_gram15_run0_eq : (box5375_5_gram14_left.bind (run row5375Orientation.signs 5 0xb5a8b5a797bab7a8b4a8)) = box5375_5_gram15_run0 := by decide +kernel

private theorem box5375_5_gram15_run : box5375_5_gram14_left.bind (run row5375Orientation.signs 5 0xb5a8b5a797bab7a8b4a8) = box5375_5_gram15_run0 :=
  box5375_5_gram15_run0_eq

private def box5375_5_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_5_gram15_run0 0 0 6 8 (-42361172280489) false).map Grid.toRows)
private def box5375_5_gram15_left : Option (Grid 12) := box5375_5_gram15_leftRows.map Grid.ofRows
private theorem box5375_5_gram15_left_eq : splitChild? row5375Orientation.signs box5375_5_gram15_run0 0 0 6 8 (-42361172280489) false = box5375_5_gram15_left := by decide +kernel

private def box5375_5_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_5_gram15_run0 0 0 6 8 (-42361172280489) true).map Grid.toRows)
private def box5375_5_gram15_right : Option (Grid 12) := box5375_5_gram15_rightRows.map Grid.ofRows
private theorem box5375_5_gram15_right_eq : splitChild? row5375Orientation.signs box5375_5_gram15_run0 0 0 6 8 (-42361172280489) true = box5375_5_gram15_right := by decide +kernel

private def box5375_5_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_5_gram15_left.bind (run row5375Orientation.signs 8 0x96b7b37676b376a85163b062a6b865b8b286a6858261))).map Grid.toRows)
private def box5375_5_gram16_run0 : Option (Grid 12) := box5375_5_gram16_run0Rows.map Grid.ofRows
private theorem box5375_5_gram16_run0_eq : (box5375_5_gram15_left.bind (run row5375Orientation.signs 8 0x96b7b37676b376a85163b062a6b865b8b286a6858261)) = box5375_5_gram16_run0 := by decide +kernel

private def box5375_5_gram16_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_5_gram16_run0.bind (run row5375Orientation.signs 3 0x96b7b37676b3))).map Grid.toRows)
private def box5375_5_gram16_run8 : Option (Grid 12) := box5375_5_gram16_run8Rows.map Grid.ofRows
private theorem box5375_5_gram16_run8_eq : (box5375_5_gram16_run0.bind (run row5375Orientation.signs 3 0x96b7b37676b3)) = box5375_5_gram16_run8 := by decide +kernel

private theorem box5375_5_gram16_run : box5375_5_gram15_left.bind (run row5375Orientation.signs 11 0x96b7b37676b376a85163b062a6b865b8b286a6858261) = box5375_5_gram16_run8 :=
  run_from_eq row5375Orientation.signs 8 3 0x96b7b37676b376a85163b062a6b865b8b286a6858261 box5375_5_gram16_run0_eq (box5375_5_gram16_run8_eq)

private def box5375_5_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_5_gram16_run8 0 0 10 11 (-82949238401164) false).map Grid.toRows)
private def box5375_5_gram16_left : Option (Grid 12) := box5375_5_gram16_leftRows.map Grid.ofRows
private theorem box5375_5_gram16_left_eq : splitChild? row5375Orientation.signs box5375_5_gram16_run8 0 0 10 11 (-82949238401164) false = box5375_5_gram16_left := by decide +kernel

private def box5375_5_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_5_gram16_run8 0 0 10 11 (-82949238401164) true).map Grid.toRows)
private def box5375_5_gram16_right : Option (Grid 12) := box5375_5_gram16_rightRows.map Grid.ofRows
private theorem box5375_5_gram16_right_eq : splitChild? row5375Orientation.signs box5375_5_gram16_run8 0 0 10 11 (-82949238401164) true = box5375_5_gram16_right := by decide +kernel

private def box5375_5_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_5_gram16_left.bind (run row5375Orientation.signs 8 0x8174816461546473816251424251512064b842b876a8b4a874a854a850b782b574a5b072a4b9a6b865b8b7a8b5a8b4a8))).map Grid.toRows)
private def box5375_5_gram17_run0 : Option (Grid 12) := box5375_5_gram17_run0Rows.map Grid.ofRows
private theorem box5375_5_gram17_run0_eq : (box5375_5_gram16_left.bind (run row5375Orientation.signs 8 0x8174816461546473816251424251512064b842b876a8b4a874a854a850b782b574a5b072a4b9a6b865b8b7a8b5a8b4a8)) = box5375_5_gram17_run0 := by decide +kernel

private def box5375_5_gram17_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_5_gram17_run0.bind (run row5375Orientation.signs 8 0x8174816461546473816251424251512064b842b876a8b4a874a854a850b782b5))).map Grid.toRows)
private def box5375_5_gram17_run8 : Option (Grid 12) := box5375_5_gram17_run8Rows.map Grid.ofRows
private theorem box5375_5_gram17_run8_eq : (box5375_5_gram17_run0.bind (run row5375Orientation.signs 8 0x8174816461546473816251424251512064b842b876a8b4a874a854a850b782b5)) = box5375_5_gram17_run8 := by decide +kernel

private def box5375_5_gram17_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_5_gram17_run8.bind (run row5375Orientation.signs 8 0x81748164615464738162514242515120))).map Grid.toRows)
private def box5375_5_gram17_run16 : Option (Grid 12) := box5375_5_gram17_run16Rows.map Grid.ofRows
private theorem box5375_5_gram17_run16_eq : (box5375_5_gram17_run8.bind (run row5375Orientation.signs 8 0x81748164615464738162514242515120)) = box5375_5_gram17_run16 := by decide +kernel

private theorem box5375_5_gram17_run : box5375_5_gram16_left.bind (run row5375Orientation.signs 24 0x8174816461546473816251424251512064b842b876a8b4a874a854a850b782b574a5b072a4b9a6b865b8b7a8b5a8b4a8) = box5375_5_gram17_run16 :=
  run_from_eq row5375Orientation.signs 8 16 0x8174816461546473816251424251512064b842b876a8b4a874a854a850b782b574a5b072a4b9a6b865b8b7a8b5a8b4a8 box5375_5_gram17_run0_eq (run_from_eq row5375Orientation.signs 8 8 0x8174816461546473816251424251512064b842b876a8b4a874a854a850b782b5 box5375_5_gram17_run8_eq (box5375_5_gram17_run16_eq))

def box5375_5_gram17 : Tree 12 := .close 24 0x8174816461546473816251424251512064b842b876a8b4a874a854a850b782b574a5b072a4b9a6b865b8b7a8b5a8b4a8
private theorem box5375_5_gram17_checked : box5375_5_gram17.checkToFrom row5375Orientation.signs (fun _ => false) box5375_5_gram16_left = true :=
  Tree.checkToFrom_close_eq box5375_5_gram17_run (by decide +kernel)

private def box5375_5_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_5_gram16_right.bind (run row5375Orientation.signs 8 0xa196a18691869176987591548154a173a1537153516298ba97ba96ba95baa6b865b854b8b7a8b5a8a3b7))).map Grid.toRows)
private def box5375_5_gram18_run0 : Option (Grid 12) := box5375_5_gram18_run0Rows.map Grid.ofRows
private theorem box5375_5_gram18_run0_eq : (box5375_5_gram16_right.bind (run row5375Orientation.signs 8 0xa196a18691869176987591548154a173a1537153516298ba97ba96ba95baa6b865b854b8b7a8b5a8a3b7)) = box5375_5_gram18_run0 := by decide +kernel

private def box5375_5_gram18_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_5_gram18_run0.bind (run row5375Orientation.signs 8 0xa196a18691869176987591548154a173a1537153516298ba97ba))).map Grid.toRows)
private def box5375_5_gram18_run8 : Option (Grid 12) := box5375_5_gram18_run8Rows.map Grid.ofRows
private theorem box5375_5_gram18_run8_eq : (box5375_5_gram18_run0.bind (run row5375Orientation.signs 8 0xa196a18691869176987591548154a173a1537153516298ba97ba)) = box5375_5_gram18_run8 := by decide +kernel

private def box5375_5_gram18_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_5_gram18_run8.bind (run row5375Orientation.signs 5 0xa196a186918691769875))).map Grid.toRows)
private def box5375_5_gram18_run16 : Option (Grid 12) := box5375_5_gram18_run16Rows.map Grid.ofRows
private theorem box5375_5_gram18_run16_eq : (box5375_5_gram18_run8.bind (run row5375Orientation.signs 5 0xa196a186918691769875)) = box5375_5_gram18_run16 := by decide +kernel

private theorem box5375_5_gram18_run : box5375_5_gram16_right.bind (run row5375Orientation.signs 21 0xa196a18691869176987591548154a173a1537153516298ba97ba96ba95baa6b865b854b8b7a8b5a8a3b7) = box5375_5_gram18_run16 :=
  run_from_eq row5375Orientation.signs 8 13 0xa196a18691869176987591548154a173a1537153516298ba97ba96ba95baa6b865b854b8b7a8b5a8a3b7 box5375_5_gram18_run0_eq (run_from_eq row5375Orientation.signs 8 5 0xa196a18691869176987591548154a173a1537153516298ba97ba box5375_5_gram18_run8_eq (box5375_5_gram18_run16_eq))

def box5375_5_gram18 : Tree 12 := .close 21 0xa196a18691869176987591548154a173a1537153516298ba97ba96ba95baa6b865b854b8b7a8b5a8a3b7
private theorem box5375_5_gram18_checked : box5375_5_gram18.checkToFrom row5375Orientation.signs (fun _ => false) box5375_5_gram16_right = true :=
  Tree.checkToFrom_close_eq box5375_5_gram18_run (by decide +kernel)

def box5375_5_gram16 : Tree 12 := .split 11 0x96b7b37676b376a85163b062a6b865b8b286a6858261 10 11 (-82949238401164) box5375_5_gram17 box5375_5_gram18
private theorem box5375_5_gram16_checked : box5375_5_gram16.checkToFrom row5375Orientation.signs (fun _ => false) box5375_5_gram15_left = true :=
  Tree.checkToFrom_split_eq box5375_5_gram16_run box5375_5_gram16_left_eq box5375_5_gram16_right_eq box5375_5_gram17_checked box5375_5_gram18_checked

private def box5375_5_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_5_gram15_right.bind (run row5375Orientation.signs 8 0x21b6b194b1849184917281622130321092b732b798b692b6b286b37676b38261213096ba76a896b732b7a687b37676858265a6b865b8b286a6858261))).map Grid.toRows)
private def box5375_5_gram19_run0 : Option (Grid 12) := box5375_5_gram19_run0Rows.map Grid.ofRows
private theorem box5375_5_gram19_run0_eq : (box5375_5_gram15_right.bind (run row5375Orientation.signs 8 0x21b6b194b1849184917281622130321092b732b798b692b6b286b37676b38261213096ba76a896b732b7a687b37676858265a6b865b8b286a6858261)) = box5375_5_gram19_run0 := by decide +kernel

private def box5375_5_gram19_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_5_gram19_run0.bind (run row5375Orientation.signs 8 0x21b6b194b1849184917281622130321092b732b798b692b6b286b37676b38261213096ba76a896b732b7a687))).map Grid.toRows)
private def box5375_5_gram19_run8 : Option (Grid 12) := box5375_5_gram19_run8Rows.map Grid.ofRows
private theorem box5375_5_gram19_run8_eq : (box5375_5_gram19_run0.bind (run row5375Orientation.signs 8 0x21b6b194b1849184917281622130321092b732b798b692b6b286b37676b38261213096ba76a896b732b7a687)) = box5375_5_gram19_run8 := by decide +kernel

private def box5375_5_gram19_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_5_gram19_run8.bind (run row5375Orientation.signs 8 0x21b6b194b1849184917281622130321092b732b798b692b6b286b376))).map Grid.toRows)
private def box5375_5_gram19_run16 : Option (Grid 12) := box5375_5_gram19_run16Rows.map Grid.ofRows
private theorem box5375_5_gram19_run16_eq : (box5375_5_gram19_run8.bind (run row5375Orientation.signs 8 0x21b6b194b1849184917281622130321092b732b798b692b6b286b376)) = box5375_5_gram19_run16 := by decide +kernel

private def box5375_5_gram19_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_5_gram19_run16.bind (run row5375Orientation.signs 6 0x21b6b194b184918491728162))).map Grid.toRows)
private def box5375_5_gram19_run24 : Option (Grid 12) := box5375_5_gram19_run24Rows.map Grid.ofRows
private theorem box5375_5_gram19_run24_eq : (box5375_5_gram19_run16.bind (run row5375Orientation.signs 6 0x21b6b194b184918491728162)) = box5375_5_gram19_run24 := by decide +kernel

private theorem box5375_5_gram19_run : box5375_5_gram15_right.bind (run row5375Orientation.signs 30 0x21b6b194b1849184917281622130321092b732b798b692b6b286b37676b38261213096ba76a896b732b7a687b37676858265a6b865b8b286a6858261) = box5375_5_gram19_run24 :=
  run_from_eq row5375Orientation.signs 8 22 0x21b6b194b1849184917281622130321092b732b798b692b6b286b37676b38261213096ba76a896b732b7a687b37676858265a6b865b8b286a6858261 box5375_5_gram19_run0_eq (run_from_eq row5375Orientation.signs 8 14 0x21b6b194b1849184917281622130321092b732b798b692b6b286b37676b38261213096ba76a896b732b7a687 box5375_5_gram19_run8_eq (run_from_eq row5375Orientation.signs 8 6 0x21b6b194b1849184917281622130321092b732b798b692b6b286b376 box5375_5_gram19_run16_eq (box5375_5_gram19_run24_eq)))

def box5375_5_gram19 : Tree 12 := .close 30 0x21b6b194b1849184917281622130321092b732b798b692b6b286b37676b38261213096ba76a896b732b7a687b37676858265a6b865b8b286a6858261
private theorem box5375_5_gram19_checked : box5375_5_gram19.checkToFrom row5375Orientation.signs (fun _ => false) box5375_5_gram15_right = true :=
  Tree.checkToFrom_close_eq box5375_5_gram19_run (by decide +kernel)

def box5375_5_gram15 : Tree 12 := .split 5 0xb5a8b5a797bab7a8b4a8 6 8 (-42361172280489) box5375_5_gram16 box5375_5_gram19
private theorem box5375_5_gram15_checked : box5375_5_gram15.checkToFrom row5375Orientation.signs (fun _ => false) box5375_5_gram14_left = true :=
  Tree.checkToFrom_split_eq box5375_5_gram15_run box5375_5_gram15_left_eq box5375_5_gram15_right_eq box5375_5_gram16_checked box5375_5_gram19_checked

private def box5375_5_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_5_gram14_right.bind (run row5375Orientation.signs 8 0x312021b6b184816282b5b495b285b5a8b5a7))).map Grid.toRows)
private def box5375_5_gram20_run0 : Option (Grid 12) := box5375_5_gram20_run0Rows.map Grid.ofRows
private theorem box5375_5_gram20_run0_eq : (box5375_5_gram14_right.bind (run row5375Orientation.signs 8 0x312021b6b184816282b5b495b285b5a8b5a7)) = box5375_5_gram20_run0 := by decide +kernel

private def box5375_5_gram20_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_5_gram20_run0.bind (run row5375Orientation.signs 1 0x3120))).map Grid.toRows)
private def box5375_5_gram20_run8 : Option (Grid 12) := box5375_5_gram20_run8Rows.map Grid.ofRows
private theorem box5375_5_gram20_run8_eq : (box5375_5_gram20_run0.bind (run row5375Orientation.signs 1 0x3120)) = box5375_5_gram20_run8 := by decide +kernel

private theorem box5375_5_gram20_run : box5375_5_gram14_right.bind (run row5375Orientation.signs 9 0x312021b6b184816282b5b495b285b5a8b5a7) = box5375_5_gram20_run8 :=
  run_from_eq row5375Orientation.signs 8 1 0x312021b6b184816282b5b495b285b5a8b5a7 box5375_5_gram20_run0_eq (box5375_5_gram20_run8_eq)

def box5375_5_gram20 : Tree 12 := .close 9 0x312021b6b184816282b5b495b285b5a8b5a7
private theorem box5375_5_gram20_checked : box5375_5_gram20.checkToFrom row5375Orientation.signs (fun _ => false) box5375_5_gram14_right = true :=
  Tree.checkToFrom_close_eq box5375_5_gram20_run (by decide +kernel)

def box5375_5_gram14 : Tree 12 := .split 1 0x8261 10 11 (-61627343680005) box5375_5_gram15 box5375_5_gram20
private theorem box5375_5_gram14_checked : box5375_5_gram14.checkToFrom row5375Orientation.signs (fun _ => false) box5375_5_gram10_right = true :=
  Tree.checkToFrom_split_eq box5375_5_gram14_run box5375_5_gram14_left_eq box5375_5_gram14_right_eq box5375_5_gram15_checked box5375_5_gram20_checked

def box5375_5_gram10 : Tree 12 := .split 0 0x0 6 8 (-65738790323292) box5375_5_gram11 box5375_5_gram14
private theorem box5375_5_gram10_checked : box5375_5_gram10.checkToFrom row5375Orientation.signs (fun _ => false) box5375_5_gram8_right = true :=
  Tree.checkToFrom_split_eq box5375_5_gram10_run box5375_5_gram10_left_eq box5375_5_gram10_right_eq box5375_5_gram11_checked box5375_5_gram14_checked

def box5375_5_gram8 : Tree 12 := .split 15 0x6572762060323210b37676b35062213076203210b3766032326121303210 10 11 (-104271133122323) box5375_5_gram9 box5375_5_gram10
private theorem box5375_5_gram8_checked : box5375_5_gram8.checkToFrom row5375Orientation.signs (fun _ => false) box5375_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box5375_5_gram8_run box5375_5_gram8_left_eq box5375_5_gram8_right_eq box5375_5_gram9_checked box5375_5_gram10_checked

def box5375_5_gram0 : Tree 12 := .split 16 0x3261213032612130321032612130321074a8ba87516332614031213051203210 6 8 (-112494026408898) box5375_5_gram1 box5375_5_gram8
private theorem box5375_5_gram0_checked : box5375_5_gram0.checkToFrom row5375Orientation.signs (fun _ => false) box5375_5_start = true :=
  Tree.checkToFrom_split_eq box5375_5_gram0_run box5375_5_gram0_left_eq box5375_5_gram0_right_eq box5375_5_gram1_checked box5375_5_gram8_checked

def box5375_5 : CoherenceTree 12 := .box box5375_5_gram0

theorem box5375_5_checked : box5375_5.withAngles row5375Pattern row5375Orientation.signs row5375Cuts
    (fun _ _ => false) (205635062673177, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row5375Pattern) (s := row5375Orientation.signs) (cuts := row5375Cuts)
    (finish := (fun _ _ => false)) (b := (205635062673177, 206004498580110)) (t := box5375_5_gram0)
    box5375_5_start_eq box5375_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
