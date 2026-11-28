module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Data

public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Motion replay on coherence interval 250
-/

@[expose] public section
namespace LinePackings.Certificates.Direct.TwelveMotion.Row30768
open Census Census.PackedDisk RankThreeGram

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000


def box250Bounds : ScaledIntervals.Bounds := (209428608193161, 209451171093379)

def box250StartRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart (PackedGram.pattern code.edges) cuts box250Bounds))).map Grid.toRows)
def box250Start : Option (Grid 12) := box250StartRows.map Grid.ofRows
theorem box250Start_eq : (some (angleStart (PackedGram.pattern code.edges) cuts box250Bounds)) = box250Start := by decide +kernel

def box250_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box250Start.bind (run (encodedSigns sides) 8 0x65a8409784a6a1867394759031909170))).map Grid.toRows)
def box250_gram0_run0 : Option (Grid 12) := box250_gram0_run0Rows.map Grid.ofRows
theorem box250_gram0_run0_eq : (box250Start.bind (run (encodedSigns sides) 8 0x65a8409784a6a1867394759031909170)) = box250_gram0_run0 := by decide +kernel

theorem box250_gram0_run : box250Start.bind (run (encodedSigns sides) 8 0x65a8409784a6a1867394759031909170) = box250_gram0_run0 :=
  box250_gram0_run0_eq

def box250_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box250_gram0_run0 0 0 1 3 (113223826946457) false).map Grid.toRows)
def box250_gram0_left : Option (Grid 12) := box250_gram0_leftRows.map Grid.ofRows
theorem box250_gram0_left_eq : splitChild? (encodedSigns sides) box250_gram0_run0 0 0 1 3 (113223826946457) false = box250_gram0_left := by decide +kernel

def box250_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box250_gram0_run0 0 0 1 3 (113223826946457) true).map Grid.toRows)
def box250_gram0_right : Option (Grid 12) := box250_gram0_rightRows.map Grid.ofRows
theorem box250_gram0_right_eq : splitChild? (encodedSigns sides) box250_gram0_run0 0 0 1 3 (113223826946457) true = box250_gram0_right := by decide +kernel

theorem box250_gram1_run : box250_gram0_left.bind (run (encodedSigns sides) 0 0x0) = box250_gram0_left :=
  run_from_zero (encodedSigns sides) 0 box250_gram0_left

def box250_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box250_gram0_left 0 0 3 5 (-99994801448905) false).map Grid.toRows)
def box250_gram1_left : Option (Grid 12) := box250_gram1_leftRows.map Grid.ofRows
theorem box250_gram1_left_eq : splitChild? (encodedSigns sides) box250_gram0_left 0 0 3 5 (-99994801448905) false = box250_gram1_left := by decide +kernel

def box250_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box250_gram0_left 0 0 3 5 (-99994801448905) true).map Grid.toRows)
def box250_gram1_right : Option (Grid 12) := box250_gram1_rightRows.map Grid.ofRows
theorem box250_gram1_right_eq : splitChild? (encodedSigns sides) box250_gram0_left 0 0 3 5 (-99994801448905) true = box250_gram1_right := by decide +kernel

def box250_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box250_gram1_left.bind (run (encodedSigns sides) 3 0xb3a563a53250))).map Grid.toRows)
def box250_gram2_run0 : Option (Grid 12) := box250_gram2_run0Rows.map Grid.ofRows
theorem box250_gram2_run0_eq : (box250_gram1_left.bind (run (encodedSigns sides) 3 0xb3a563a53250)) = box250_gram2_run0 := by decide +kernel

theorem box250_gram2_run : box250_gram1_left.bind (run (encodedSigns sides) 3 0xb3a563a53250) = box250_gram2_run0 :=
  box250_gram2_run0_eq

def box250_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box250_gram2_run0 0 0 1 3 (71697661848499) false).map Grid.toRows)
def box250_gram2_left : Option (Grid 12) := box250_gram2_leftRows.map Grid.ofRows
theorem box250_gram2_left_eq : splitChild? (encodedSigns sides) box250_gram2_run0 0 0 1 3 (71697661848499) false = box250_gram2_left := by decide +kernel

def box250_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box250_gram2_run0 0 0 1 3 (71697661848499) true).map Grid.toRows)
def box250_gram2_right : Option (Grid 12) := box250_gram2_rightRows.map Grid.ofRows
theorem box250_gram2_right_eq : splitChild? (encodedSigns sides) box250_gram2_run0 0 0 1 3 (71697661848499) true = box250_gram2_right := by decide +kernel

theorem box250_gram3_run : box250_gram2_left.bind (run (encodedSigns sides) 0 0x0) = box250_gram2_left :=
  run_from_zero (encodedSigns sides) 0 box250_gram2_left

def box250_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box250_gram2_left 0 0 3 5 (-128310562898746) false).map Grid.toRows)
def box250_gram3_left : Option (Grid 12) := box250_gram3_leftRows.map Grid.ofRows
theorem box250_gram3_left_eq : splitChild? (encodedSigns sides) box250_gram2_left 0 0 3 5 (-128310562898746) false = box250_gram3_left := by decide +kernel

def box250_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box250_gram2_left 0 0 3 5 (-128310562898746) true).map Grid.toRows)
def box250_gram3_right : Option (Grid 12) := box250_gram3_rightRows.map Grid.ofRows
theorem box250_gram3_right_eq : splitChild? (encodedSigns sides) box250_gram2_left 0 0 3 5 (-128310562898746) true = box250_gram3_right := by decide +kernel

def box250_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box250_gram3_left.bind (run (encodedSigns sides) 3 0xb3a5a0534053))).map Grid.toRows)
def box250_gram4_run0 : Option (Grid 12) := box250_gram4_run0Rows.map Grid.ofRows
theorem box250_gram4_run0_eq : (box250_gram3_left.bind (run (encodedSigns sides) 3 0xb3a5a0534053)) = box250_gram4_run0 := by decide +kernel

theorem box250_gram4_run : box250_gram3_left.bind (run (encodedSigns sides) 3 0xb3a5a0534053) = box250_gram4_run0 :=
  box250_gram4_run0_eq

def box250_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box250_gram4_run0 0 0 1 3 (50934579299520) false).map Grid.toRows)
def box250_gram4_left : Option (Grid 12) := box250_gram4_leftRows.map Grid.ofRows
theorem box250_gram4_left_eq : splitChild? (encodedSigns sides) box250_gram4_run0 0 0 1 3 (50934579299520) false = box250_gram4_left := by decide +kernel

def box250_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box250_gram4_run0 0 0 1 3 (50934579299520) true).map Grid.toRows)
def box250_gram4_right : Option (Grid 12) := box250_gram4_rightRows.map Grid.ofRows
theorem box250_gram4_right_eq : splitChild? (encodedSigns sides) box250_gram4_run0 0 0 1 3 (50934579299520) true = box250_gram4_right := by decide +kernel

theorem box250_gram5_run : box250_gram4_left.bind (run (encodedSigns sides) 0 0x0) = box250_gram4_left :=
  run_from_zero (encodedSigns sides) 0 box250_gram4_left

def box250_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box250_gram4_left 0 0 3 5 (-139170498173996) false).map Grid.toRows)
def box250_gram5_left : Option (Grid 12) := box250_gram5_leftRows.map Grid.ofRows
theorem box250_gram5_left_eq : splitChild? (encodedSigns sides) box250_gram4_left 0 0 3 5 (-139170498173996) false = box250_gram5_left := by decide +kernel

def box250_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box250_gram4_left 0 0 3 5 (-139170498173996) true).map Grid.toRows)
def box250_gram5_right : Option (Grid 12) := box250_gram5_rightRows.map Grid.ofRows
theorem box250_gram5_right_eq : splitChild? (encodedSigns sides) box250_gram4_left 0 0 3 5 (-139170498173996) true = box250_gram5_right := by decide +kernel

def box250_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box250_gram5_left.bind (run (encodedSigns sides) 1 0xa053))).map Grid.toRows)
def box250_gram6_run0 : Option (Grid 12) := box250_gram6_run0Rows.map Grid.ofRows
theorem box250_gram6_run0_eq : (box250_gram5_left.bind (run (encodedSigns sides) 1 0xa053)) = box250_gram6_run0 := by decide +kernel

theorem box250_gram6_run : box250_gram5_left.bind (run (encodedSigns sides) 1 0xa053) = box250_gram6_run0 :=
  box250_gram6_run0_eq

def box250_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box250_gram6_run0 0 0 1 3 (40553038025031) false).map Grid.toRows)
def box250_gram6_left : Option (Grid 12) := box250_gram6_leftRows.map Grid.ofRows
theorem box250_gram6_left_eq : splitChild? (encodedSigns sides) box250_gram6_run0 0 0 1 3 (40553038025031) false = box250_gram6_left := by decide +kernel

def box250_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box250_gram6_run0 0 0 1 3 (40553038025031) true).map Grid.toRows)
def box250_gram6_right : Option (Grid 12) := box250_gram6_rightRows.map Grid.ofRows
theorem box250_gram6_right_eq : splitChild? (encodedSigns sides) box250_gram6_run0 0 0 1 3 (40553038025031) true = box250_gram6_right := by decide +kernel

def box250_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box250_gram6_left.bind (run (encodedSigns sides) 1 0xb071))).map Grid.toRows)
def box250_gram7_run0 : Option (Grid 12) := box250_gram7_run0Rows.map Grid.ofRows
theorem box250_gram7_run0_eq : (box250_gram6_left.bind (run (encodedSigns sides) 1 0xb071)) = box250_gram7_run0 := by decide +kernel

theorem box250_gram7_run : box250_gram6_left.bind (run (encodedSigns sides) 1 0xb071) = box250_gram7_run0 :=
  box250_gram7_run0_eq

def box250_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box250_gram7_run0 0 0 1 3 (35362267387786) false).map Grid.toRows)
def box250_gram7_left : Option (Grid 12) := box250_gram7_leftRows.map Grid.ofRows
theorem box250_gram7_left_eq : splitChild? (encodedSigns sides) box250_gram7_run0 0 0 1 3 (35362267387786) false = box250_gram7_left := by decide +kernel

def box250_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box250_gram7_run0 0 0 1 3 (35362267387786) true).map Grid.toRows)
def box250_gram7_right : Option (Grid 12) := box250_gram7_rightRows.map Grid.ofRows
theorem box250_gram7_right_eq : splitChild? (encodedSigns sides) box250_gram7_run0 0 0 1 3 (35362267387786) true = box250_gram7_right := by decide +kernel

def box250_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box250_gram5_right.bind (run (encodedSigns sides) 1 0xb893))).map Grid.toRows)
def box250_gram15_run0 : Option (Grid 12) := box250_gram15_run0Rows.map Grid.ofRows
theorem box250_gram15_run0_eq : (box250_gram5_right.bind (run (encodedSigns sides) 1 0xb893)) = box250_gram15_run0 := by decide +kernel

theorem box250_gram15_run : box250_gram5_right.bind (run (encodedSigns sides) 1 0xb893) = box250_gram15_run0 :=
  box250_gram15_run0_eq

def box250_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box250_gram15_run0 0 0 1 3 (40553038025031) false).map Grid.toRows)
def box250_gram15_left : Option (Grid 12) := box250_gram15_leftRows.map Grid.ofRows
theorem box250_gram15_left_eq : splitChild? (encodedSigns sides) box250_gram15_run0 0 0 1 3 (40553038025031) false = box250_gram15_left := by decide +kernel

def box250_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box250_gram15_run0 0 0 1 3 (40553038025031) true).map Grid.toRows)
def box250_gram15_right : Option (Grid 12) := box250_gram15_rightRows.map Grid.ofRows
theorem box250_gram15_right_eq : splitChild? (encodedSigns sides) box250_gram15_run0 0 0 1 3 (40553038025031) true = box250_gram15_right := by decide +kernel

def box250_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box250_gram15_left.bind (run (encodedSigns sides) 2 0x40317310))).map Grid.toRows)
def box250_gram16_run0 : Option (Grid 12) := box250_gram16_run0Rows.map Grid.ofRows
theorem box250_gram16_run0_eq : (box250_gram15_left.bind (run (encodedSigns sides) 2 0x40317310)) = box250_gram16_run0 := by decide +kernel

theorem box250_gram16_run : box250_gram15_left.bind (run (encodedSigns sides) 2 0x40317310) = box250_gram16_run0 :=
  box250_gram16_run0_eq

def box250_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box250_gram16_run0 0 0 3 5 (-133740530536371) false).map Grid.toRows)
def box250_gram16_left : Option (Grid 12) := box250_gram16_leftRows.map Grid.ofRows
theorem box250_gram16_left_eq : splitChild? (encodedSigns sides) box250_gram16_run0 0 0 3 5 (-133740530536371) false = box250_gram16_left := by decide +kernel

def box250_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box250_gram16_run0 0 0 3 5 (-133740530536371) true).map Grid.toRows)
def box250_gram16_right : Option (Grid 12) := box250_gram16_rightRows.map Grid.ofRows
theorem box250_gram16_right_eq : splitChild? (encodedSigns sides) box250_gram16_run0 0 0 3 5 (-133740530536371) true = box250_gram16_right := by decide +kernel

def box250_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box250_gram16_left.bind (run (encodedSigns sides) 4 0x8053809598535041))).map Grid.toRows)
def box250_gram17_run0 : Option (Grid 12) := box250_gram17_run0Rows.map Grid.ofRows
theorem box250_gram17_run0_eq : (box250_gram16_left.bind (run (encodedSigns sides) 4 0x8053809598535041)) = box250_gram17_run0 := by decide +kernel

theorem box250_gram17_run : box250_gram16_left.bind (run (encodedSigns sides) 4 0x8053809598535041) = box250_gram17_run0 :=
  box250_gram17_run0_eq

def box250_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box250_gram17_run0 0 0 1 3 (35362267387786) false).map Grid.toRows)
def box250_gram17_left : Option (Grid 12) := box250_gram17_leftRows.map Grid.ofRows
theorem box250_gram17_left_eq : splitChild? (encodedSigns sides) box250_gram17_run0 0 0 1 3 (35362267387786) false = box250_gram17_left := by decide +kernel

def box250_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box250_gram17_run0 0 0 1 3 (35362267387786) true).map Grid.toRows)
def box250_gram17_right : Option (Grid 12) := box250_gram17_rightRows.map Grid.ofRows
theorem box250_gram17_right_eq : splitChild? (encodedSigns sides) box250_gram17_run0 0 0 1 3 (35362267387786) true = box250_gram17_right := by decide +kernel

def box250_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box250_gram17_left.bind (run (encodedSigns sides) 32 0x63b94297409743a6b186b0a581959485a5743264715492832183805370828672968173816381b871b371504187317631753184316431b03197b0b59075909170a730321063b9a6b8409743a6b186b0a59485a57432647154b893a89321839083805370828672968173816381b871b371504187317631753184316431b0318031b5907590a950a73063b9a6b8409743a6b18681959485a57432647154b893a89391839083805370828672968173816381b871b37150418731763175318431b03180317590a950a7304097b18681959485a5747154b89391839083a053867273816381b371873176317531843180317590a730819571549183908370826381873175317310))).map Grid.toRows)
def box250_gram18_run0 : Option (Grid 12) := box250_gram18_run0Rows.map Grid.ofRows
theorem box250_gram18_run0_eq : (box250_gram17_left.bind (run (encodedSigns sides) 32 0x63b94297409743a6b186b0a581959485a5743264715492832183805370828672968173816381b871b371504187317631753184316431b03197b0b59075909170a730321063b9a6b8409743a6b186b0a59485a57432647154b893a89321839083805370828672968173816381b871b371504187317631753184316431b0318031b5907590a950a73063b9a6b8409743a6b18681959485a57432647154b893a89391839083805370828672968173816381b871b37150418731763175318431b03180317590a950a7304097b18681959485a5747154b89391839083a053867273816381b371873176317531843180317590a730819571549183908370826381873175317310)) = box250_gram18_run0 := by decide +kernel

def box250_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box250_gram18_run0.bind (run (encodedSigns sides) 32 0x63b94297409743a6b186b0a581959485a5743264715492832183805370828672968173816381b871b371504187317631753184316431b03197b0b59075909170a730321063b9a6b8409743a6b186b0a59485a57432647154b893a89321839083805370828672968173816381b871b371504187317631753184316431b0318031b5907590a950a73063b9a6b8409743a6b18681959485a57432647154b893a89391839083805370828672968173816381b871b37150418731763175318431b03180317590))).map Grid.toRows)
def box250_gram18_run32 : Option (Grid 12) := box250_gram18_run32Rows.map Grid.ofRows
theorem box250_gram18_run32_eq : (box250_gram18_run0.bind (run (encodedSigns sides) 32 0x63b94297409743a6b186b0a581959485a5743264715492832183805370828672968173816381b871b371504187317631753184316431b03197b0b59075909170a730321063b9a6b8409743a6b186b0a59485a57432647154b893a89321839083805370828672968173816381b871b371504187317631753184316431b0318031b5907590a950a73063b9a6b8409743a6b18681959485a57432647154b893a89391839083805370828672968173816381b871b37150418731763175318431b03180317590)) = box250_gram18_run32 := by decide +kernel

def box250_gram18_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box250_gram18_run32.bind (run (encodedSigns sides) 32 0x63b94297409743a6b186b0a581959485a5743264715492832183805370828672968173816381b871b371504187317631753184316431b03197b0b59075909170a730321063b9a6b8409743a6b186b0a59485a57432647154b893a89321839083805370828672968173816381b871b371504187317631753184316431b0318031b5907590))).map Grid.toRows)
def box250_gram18_run64 : Option (Grid 12) := box250_gram18_run64Rows.map Grid.ofRows
theorem box250_gram18_run64_eq : (box250_gram18_run32.bind (run (encodedSigns sides) 32 0x63b94297409743a6b186b0a581959485a5743264715492832183805370828672968173816381b871b371504187317631753184316431b03197b0b59075909170a730321063b9a6b8409743a6b186b0a59485a57432647154b893a89321839083805370828672968173816381b871b371504187317631753184316431b0318031b5907590)) = box250_gram18_run64 := by decide +kernel

def box250_gram18_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box250_gram18_run64.bind (run (encodedSigns sides) 32 0x63b94297409743a6b186b0a581959485a5743264715492832183805370828672968173816381b871b371504187317631753184316431b03197b0b59075909170a7303210))).map Grid.toRows)
def box250_gram18_run96 : Option (Grid 12) := box250_gram18_run96Rows.map Grid.ofRows
theorem box250_gram18_run96_eq : (box250_gram18_run64.bind (run (encodedSigns sides) 32 0x63b94297409743a6b186b0a581959485a5743264715492832183805370828672968173816381b871b371504187317631753184316431b03197b0b59075909170a7303210)) = box250_gram18_run96 := by decide +kernel

def box250_gram18_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box250_gram18_run96.bind (run (encodedSigns sides) 2 0x63b94297))).map Grid.toRows)
def box250_gram18_run128 : Option (Grid 12) := box250_gram18_run128Rows.map Grid.ofRows
theorem box250_gram18_run128_eq : (box250_gram18_run96.bind (run (encodedSigns sides) 2 0x63b94297)) = box250_gram18_run128 := by decide +kernel

theorem box250_gram18_run : box250_gram17_left.bind (run (encodedSigns sides) 130 0x63b94297409743a6b186b0a581959485a5743264715492832183805370828672968173816381b871b371504187317631753184316431b03197b0b59075909170a730321063b9a6b8409743a6b186b0a59485a57432647154b893a89321839083805370828672968173816381b871b371504187317631753184316431b0318031b5907590a950a73063b9a6b8409743a6b18681959485a57432647154b893a89391839083805370828672968173816381b871b37150418731763175318431b03180317590a950a7304097b18681959485a5747154b89391839083a053867273816381b371873176317531843180317590a730819571549183908370826381873175317310) = box250_gram18_run128 :=
  run_from_eq (encodedSigns sides) 32 98 0x63b94297409743a6b186b0a581959485a5743264715492832183805370828672968173816381b871b371504187317631753184316431b03197b0b59075909170a730321063b9a6b8409743a6b186b0a59485a57432647154b893a89321839083805370828672968173816381b871b371504187317631753184316431b0318031b5907590a950a73063b9a6b8409743a6b18681959485a57432647154b893a89391839083805370828672968173816381b871b37150418731763175318431b03180317590a950a7304097b18681959485a5747154b89391839083a053867273816381b371873176317531843180317590a730819571549183908370826381873175317310 box250_gram18_run0_eq (run_from_eq (encodedSigns sides) 32 66 0x63b94297409743a6b186b0a581959485a5743264715492832183805370828672968173816381b871b371504187317631753184316431b03197b0b59075909170a730321063b9a6b8409743a6b186b0a59485a57432647154b893a89321839083805370828672968173816381b871b371504187317631753184316431b0318031b5907590a950a73063b9a6b8409743a6b18681959485a57432647154b893a89391839083805370828672968173816381b871b37150418731763175318431b03180317590 box250_gram18_run32_eq (run_from_eq (encodedSigns sides) 32 34 0x63b94297409743a6b186b0a581959485a5743264715492832183805370828672968173816381b871b371504187317631753184316431b03197b0b59075909170a730321063b9a6b8409743a6b186b0a59485a57432647154b893a89321839083805370828672968173816381b871b371504187317631753184316431b0318031b5907590 box250_gram18_run64_eq (run_from_eq (encodedSigns sides) 32 2 0x63b94297409743a6b186b0a581959485a5743264715492832183805370828672968173816381b871b371504187317631753184316431b03197b0b59075909170a7303210 box250_gram18_run96_eq (box250_gram18_run128_eq))))

def box250_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box250_gram18_run128 0 0 3 5 (-136455514355184) false).map Grid.toRows)
def box250_gram18_left : Option (Grid 12) := box250_gram18_leftRows.map Grid.ofRows
theorem box250_gram18_left_eq : splitChild? (encodedSigns sides) box250_gram18_run128 0 0 3 5 (-136455514355184) false = box250_gram18_left := by decide +kernel

def box250_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box250_gram18_run128 0 0 3 5 (-136455514355184) true).map Grid.toRows)
def box250_gram18_right : Option (Grid 12) := box250_gram18_rightRows.map Grid.ofRows
theorem box250_gram18_right_eq : splitChild? (encodedSigns sides) box250_gram18_run128 0 0 3 5 (-136455514355184) true = box250_gram18_right := by decide +kernel

def box250_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box250_gram17_right.bind (run (encodedSigns sides) 6 0x608180318195918381959183))).map Grid.toRows)
def box250_gram23_run0 : Option (Grid 12) := box250_gram23_run0Rows.map Grid.ofRows
theorem box250_gram23_run0_eq : (box250_gram17_right.bind (run (encodedSigns sides) 6 0x608180318195918381959183)) = box250_gram23_run0 := by decide +kernel

theorem box250_gram23_run : box250_gram17_right.bind (run (encodedSigns sides) 6 0x608180318195918381959183) = box250_gram23_run0 :=
  box250_gram23_run0_eq

def box250_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box250_gram23_run0 0 0 3 5 (-136455514355184) false).map Grid.toRows)
def box250_gram23_left : Option (Grid 12) := box250_gram23_leftRows.map Grid.ofRows
theorem box250_gram23_left_eq : splitChild? (encodedSigns sides) box250_gram23_run0 0 0 3 5 (-136455514355184) false = box250_gram23_left := by decide +kernel

def box250_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box250_gram23_run0 0 0 3 5 (-136455514355184) true).map Grid.toRows)
def box250_gram23_right : Option (Grid 12) := box250_gram23_rightRows.map Grid.ofRows
theorem box250_gram23_right_eq : splitChild? (encodedSigns sides) box250_gram23_run0 0 0 3 5 (-136455514355184) true = box250_gram23_right := by decide +kernel

def box250_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box250_gram23_right.bind (run (encodedSigns sides) 1 0x9853))).map Grid.toRows)
def box250_gram29_run0 : Option (Grid 12) := box250_gram29_run0Rows.map Grid.ofRows
theorem box250_gram29_run0_eq : (box250_gram23_right.bind (run (encodedSigns sides) 1 0x9853)) = box250_gram29_run0 := by decide +kernel

theorem box250_gram29_run : box250_gram23_right.bind (run (encodedSigns sides) 1 0x9853) = box250_gram29_run0 :=
  box250_gram29_run0_eq

def box250_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box250_gram29_run0 0 0 1 3 (37957652706408) false).map Grid.toRows)
def box250_gram29_left : Option (Grid 12) := box250_gram29_leftRows.map Grid.ofRows
theorem box250_gram29_left_eq : splitChild? (encodedSigns sides) box250_gram29_run0 0 0 1 3 (37957652706408) false = box250_gram29_left := by decide +kernel

def box250_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box250_gram29_run0 0 0 1 3 (37957652706408) true).map Grid.toRows)
def box250_gram29_right : Option (Grid 12) := box250_gram29_rightRows.map Grid.ofRows
theorem box250_gram29_right_eq : splitChild? (encodedSigns sides) box250_gram29_run0 0 0 1 3 (37957652706408) true = box250_gram29_right := by decide +kernel

def box250_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box250_gram16_right.bind (run (encodedSigns sides) 32 0x4097b18681958095715421549083a95370828672b891638150417631753197b07590917042974097b186819580959485a5749283908370828672b89173816381b07184515041763197b091703250a7304097b186819580959485326471549183908370828672b89173816381b07184515041873176317531643197b04097b1868195809594857154918370828672b89173816381b0718451504187317631753197b091704097b18681959485715491837082867273816381b071763175318431b0317590a950b1868195b893918390838053867273816381b371504187317631403181958095a9857154918398536381435150417531))).map Grid.toRows)
def box250_gram36_run0 : Option (Grid 12) := box250_gram36_run0Rows.map Grid.ofRows
theorem box250_gram36_run0_eq : (box250_gram16_right.bind (run (encodedSigns sides) 32 0x4097b18681958095715421549083a95370828672b891638150417631753197b07590917042974097b186819580959485a5749283908370828672b89173816381b07184515041763197b091703250a7304097b186819580959485326471549183908370828672b89173816381b07184515041873176317531643197b04097b1868195809594857154918370828672b89173816381b0718451504187317631753197b091704097b18681959485715491837082867273816381b071763175318431b0317590a950b1868195b893918390838053867273816381b371504187317631403181958095a9857154918398536381435150417531)) = box250_gram36_run0 := by decide +kernel

def box250_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box250_gram36_run0.bind (run (encodedSigns sides) 32 0x4097b18681958095715421549083a95370828672b891638150417631753197b07590917042974097b186819580959485a5749283908370828672b89173816381b07184515041763197b091703250a7304097b186819580959485326471549183908370828672b89173816381b07184515041873176317531643197b04097b1868195809594857154918370828672b89173816381b0718451504187317631753197b091704097b1868195948571549183708286727381))).map Grid.toRows)
def box250_gram36_run32 : Option (Grid 12) := box250_gram36_run32Rows.map Grid.ofRows
theorem box250_gram36_run32_eq : (box250_gram36_run0.bind (run (encodedSigns sides) 32 0x4097b18681958095715421549083a95370828672b891638150417631753197b07590917042974097b186819580959485a5749283908370828672b89173816381b07184515041763197b091703250a7304097b186819580959485326471549183908370828672b89173816381b07184515041873176317531643197b04097b1868195809594857154918370828672b89173816381b0718451504187317631753197b091704097b1868195948571549183708286727381)) = box250_gram36_run32 := by decide +kernel

def box250_gram36_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box250_gram36_run32.bind (run (encodedSigns sides) 32 0x4097b18681958095715421549083a95370828672b891638150417631753197b07590917042974097b186819580959485a5749283908370828672b89173816381b07184515041763197b091703250a7304097b186819580959485326471549183908370828672b89173816381b0718451504187317631))).map Grid.toRows)
def box250_gram36_run64 : Option (Grid 12) := box250_gram36_run64Rows.map Grid.ofRows
theorem box250_gram36_run64_eq : (box250_gram36_run32.bind (run (encodedSigns sides) 32 0x4097b18681958095715421549083a95370828672b891638150417631753197b07590917042974097b186819580959485a5749283908370828672b89173816381b07184515041763197b091703250a7304097b186819580959485326471549183908370828672b89173816381b0718451504187317631)) = box250_gram36_run64 := by decide +kernel

def box250_gram36_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box250_gram36_run64.bind (run (encodedSigns sides) 27 0x4097b18681958095715421549083a95370828672b891638150417631753197b07590917042974097b186819580959485a57492839083))).map Grid.toRows)
def box250_gram36_run96 : Option (Grid 12) := box250_gram36_run96Rows.map Grid.ofRows
theorem box250_gram36_run96_eq : (box250_gram36_run64.bind (run (encodedSigns sides) 27 0x4097b18681958095715421549083a95370828672b891638150417631753197b07590917042974097b186819580959485a57492839083)) = box250_gram36_run96 := by decide +kernel

theorem box250_gram36_run : box250_gram16_right.bind (run (encodedSigns sides) 123 0x4097b18681958095715421549083a95370828672b891638150417631753197b07590917042974097b186819580959485a5749283908370828672b89173816381b07184515041763197b091703250a7304097b186819580959485326471549183908370828672b89173816381b07184515041873176317531643197b04097b1868195809594857154918370828672b89173816381b0718451504187317631753197b091704097b18681959485715491837082867273816381b071763175318431b0317590a950b1868195b893918390838053867273816381b371504187317631403181958095a9857154918398536381435150417531) = box250_gram36_run96 :=
  run_from_eq (encodedSigns sides) 32 91 0x4097b18681958095715421549083a95370828672b891638150417631753197b07590917042974097b186819580959485a5749283908370828672b89173816381b07184515041763197b091703250a7304097b186819580959485326471549183908370828672b89173816381b07184515041873176317531643197b04097b1868195809594857154918370828672b89173816381b0718451504187317631753197b091704097b18681959485715491837082867273816381b071763175318431b0317590a950b1868195b893918390838053867273816381b371504187317631403181958095a9857154918398536381435150417531 box250_gram36_run0_eq (run_from_eq (encodedSigns sides) 32 59 0x4097b18681958095715421549083a95370828672b891638150417631753197b07590917042974097b186819580959485a5749283908370828672b89173816381b07184515041763197b091703250a7304097b186819580959485326471549183908370828672b89173816381b07184515041873176317531643197b04097b1868195809594857154918370828672b89173816381b0718451504187317631753197b091704097b1868195948571549183708286727381 box250_gram36_run32_eq (run_from_eq (encodedSigns sides) 32 27 0x4097b18681958095715421549083a95370828672b891638150417631753197b07590917042974097b186819580959485a5749283908370828672b89173816381b07184515041763197b091703250a7304097b186819580959485326471549183908370828672b89173816381b0718451504187317631 box250_gram36_run64_eq (box250_gram36_run96_eq)))

def box250_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box250_gram36_run96 0 0 1 3 (35362267387786) false).map Grid.toRows)
def box250_gram36_left : Option (Grid 12) := box250_gram36_leftRows.map Grid.ofRows
theorem box250_gram36_left_eq : splitChild? (encodedSigns sides) box250_gram36_run96 0 0 1 3 (35362267387786) false = box250_gram36_left := by decide +kernel

def box250_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box250_gram36_run96 0 0 1 3 (35362267387786) true).map Grid.toRows)
def box250_gram36_right : Option (Grid 12) := box250_gram36_rightRows.map Grid.ofRows
theorem box250_gram36_right_eq : splitChild? (encodedSigns sides) box250_gram36_run96 0 0 1 3 (35362267387786) true = box250_gram36_right := by decide +kernel

def box250_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box250_gram15_right.bind (run (encodedSigns sides) 5 0x50414031b1a8a1534351))).map Grid.toRows)
def box250_gram43_run0 : Option (Grid 12) := box250_gram43_run0Rows.map Grid.ofRows
theorem box250_gram43_run0_eq : (box250_gram15_right.bind (run (encodedSigns sides) 5 0x50414031b1a8a1534351)) = box250_gram43_run0 := by decide +kernel

theorem box250_gram43_run : box250_gram15_right.bind (run (encodedSigns sides) 5 0x50414031b1a8a1534351) = box250_gram43_run0 :=
  box250_gram43_run0_eq

def box250_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box250_gram43_run0 0 0 3 5 (-133740530536371) false).map Grid.toRows)
def box250_gram43_left : Option (Grid 12) := box250_gram43_leftRows.map Grid.ofRows
theorem box250_gram43_left_eq : splitChild? (encodedSigns sides) box250_gram43_run0 0 0 3 5 (-133740530536371) false = box250_gram43_left := by decide +kernel

def box250_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box250_gram43_run0 0 0 3 5 (-133740530536371) true).map Grid.toRows)
def box250_gram43_right : Option (Grid 12) := box250_gram43_rightRows.map Grid.ofRows
theorem box250_gram43_right_eq : splitChild? (encodedSigns sides) box250_gram43_run0 0 0 3 5 (-133740530536371) true = box250_gram43_right := by decide +kernel

def box250_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box250_gram43_right.bind (run (encodedSigns sides) 32 0xb186819594857154918370828672b8916381b071845176318790759073507310b186819571549183908370828672b89163817631803197b08790759073507310b186819571549183908370828672b8916381b0717631803197b0879075907350b186b8a58195715491839083708286726381b0717631803197b0879075907350819571549183b0a390837082b3817381803197b08790759081958095918390837082b89163816081b07184318031879081958095b0a391839853915391435031))).map Grid.toRows)
def box250_gram47_run0 : Option (Grid 12) := box250_gram47_run0Rows.map Grid.ofRows
theorem box250_gram47_run0_eq : (box250_gram43_right.bind (run (encodedSigns sides) 32 0xb186819594857154918370828672b8916381b071845176318790759073507310b186819571549183908370828672b89163817631803197b08790759073507310b186819571549183908370828672b8916381b0717631803197b0879075907350b186b8a58195715491839083708286726381b0717631803197b0879075907350819571549183b0a390837082b3817381803197b08790759081958095918390837082b89163816081b07184318031879081958095b0a391839853915391435031)) = box250_gram47_run0 := by decide +kernel

def box250_gram47_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box250_gram47_run0.bind (run (encodedSigns sides) 32 0xb186819594857154918370828672b8916381b071845176318790759073507310b186819571549183908370828672b89163817631803197b08790759073507310b186819571549183908370828672b8916381b0717631803197b0879075907350b186b8a58195715491839083708286726381b0717631803197b0879075907350))).map Grid.toRows)
def box250_gram47_run32 : Option (Grid 12) := box250_gram47_run32Rows.map Grid.ofRows
theorem box250_gram47_run32_eq : (box250_gram47_run0.bind (run (encodedSigns sides) 32 0xb186819594857154918370828672b8916381b071845176318790759073507310b186819571549183908370828672b89163817631803197b08790759073507310b186819571549183908370828672b8916381b0717631803197b0879075907350b186b8a58195715491839083708286726381b0717631803197b0879075907350)) = box250_gram47_run32 := by decide +kernel

def box250_gram47_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box250_gram47_run32.bind (run (encodedSigns sides) 32 0xb186819594857154918370828672b8916381b071845176318790759073507310b186819571549183908370828672b89163817631803197b08790759073507310))).map Grid.toRows)
def box250_gram47_run64 : Option (Grid 12) := box250_gram47_run64Rows.map Grid.ofRows
theorem box250_gram47_run64_eq : (box250_gram47_run32.bind (run (encodedSigns sides) 32 0xb186819594857154918370828672b8916381b071845176318790759073507310b186819571549183908370828672b89163817631803197b08790759073507310)) = box250_gram47_run64 := by decide +kernel

theorem box250_gram47_run : box250_gram43_right.bind (run (encodedSigns sides) 96 0xb186819594857154918370828672b8916381b071845176318790759073507310b186819571549183908370828672b89163817631803197b08790759073507310b186819571549183908370828672b8916381b0717631803197b0879075907350b186b8a58195715491839083708286726381b0717631803197b0879075907350819571549183b0a390837082b3817381803197b08790759081958095918390837082b89163816081b07184318031879081958095b0a391839853915391435031) = box250_gram47_run64 :=
  run_from_eq (encodedSigns sides) 32 64 0xb186819594857154918370828672b8916381b071845176318790759073507310b186819571549183908370828672b89163817631803197b08790759073507310b186819571549183908370828672b8916381b0717631803197b0879075907350b186b8a58195715491839083708286726381b0717631803197b0879075907350819571549183b0a390837082b3817381803197b08790759081958095918390837082b89163816081b07184318031879081958095b0a391839853915391435031 box250_gram47_run0_eq (run_from_eq (encodedSigns sides) 32 32 0xb186819594857154918370828672b8916381b071845176318790759073507310b186819571549183908370828672b89163817631803197b08790759073507310b186819571549183908370828672b8916381b0717631803197b0879075907350b186b8a58195715491839083708286726381b0717631803197b0879075907350 box250_gram47_run32_eq (box250_gram47_run64_eq))

def box250_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box250_gram47_run64 0 0 1 3 (45743808662275) false).map Grid.toRows)
def box250_gram47_left : Option (Grid 12) := box250_gram47_leftRows.map Grid.ofRows
theorem box250_gram47_left_eq : splitChild? (encodedSigns sides) box250_gram47_run64 0 0 1 3 (45743808662275) false = box250_gram47_left := by decide +kernel

def box250_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box250_gram47_run64 0 0 1 3 (45743808662275) true).map Grid.toRows)
def box250_gram47_right : Option (Grid 12) := box250_gram47_rightRows.map Grid.ofRows
theorem box250_gram47_right_eq : splitChild? (encodedSigns sides) box250_gram47_run64 0 0 1 3 (45743808662275) true = box250_gram47_right := by decide +kernel

def box250_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box250_gram3_right.bind (run (encodedSigns sides) 1 0x9853))).map Grid.toRows)
def box250_gram55_run0 : Option (Grid 12) := box250_gram55_run0Rows.map Grid.ofRows
theorem box250_gram55_run0_eq : (box250_gram3_right.bind (run (encodedSigns sides) 1 0x9853)) = box250_gram55_run0 := by decide +kernel

theorem box250_gram55_run : box250_gram3_right.bind (run (encodedSigns sides) 1 0x9853) = box250_gram55_run0 :=
  box250_gram55_run0_eq

def box250_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box250_gram55_run0 0 0 1 3 (50934579299520) false).map Grid.toRows)
def box250_gram55_left : Option (Grid 12) := box250_gram55_leftRows.map Grid.ofRows
theorem box250_gram55_left_eq : splitChild? (encodedSigns sides) box250_gram55_run0 0 0 1 3 (50934579299520) false = box250_gram55_left := by decide +kernel

def box250_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box250_gram55_run0 0 0 1 3 (50934579299520) true).map Grid.toRows)
def box250_gram55_right : Option (Grid 12) := box250_gram55_rightRows.map Grid.ofRows
theorem box250_gram55_right_eq : splitChild? (encodedSigns sides) box250_gram55_run0 0 0 1 3 (50934579299520) true = box250_gram55_right := by decide +kernel

def box250_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box250_gram55_left.bind (run (encodedSigns sides) 4 0x8095504140317310))).map Grid.toRows)
def box250_gram56_run0 : Option (Grid 12) := box250_gram56_run0Rows.map Grid.ofRows
theorem box250_gram56_run0_eq : (box250_gram55_left.bind (run (encodedSigns sides) 4 0x8095504140317310)) = box250_gram56_run0 := by decide +kernel

theorem box250_gram56_run : box250_gram55_left.bind (run (encodedSigns sides) 4 0x8095504140317310) = box250_gram56_run0 :=
  box250_gram56_run0_eq

def box250_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box250_gram56_run0 0 0 3 5 (-114152682173826) false).map Grid.toRows)
def box250_gram56_left : Option (Grid 12) := box250_gram56_leftRows.map Grid.ofRows
theorem box250_gram56_left_eq : splitChild? (encodedSigns sides) box250_gram56_run0 0 0 3 5 (-114152682173826) false = box250_gram56_left := by decide +kernel

def box250_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box250_gram56_run0 0 0 3 5 (-114152682173826) true).map Grid.toRows)
def box250_gram56_right : Option (Grid 12) := box250_gram56_rightRows.map Grid.ofRows
theorem box250_gram56_right_eq : splitChild? (encodedSigns sides) box250_gram56_run0 0 0 3 5 (-114152682173826) true = box250_gram56_right := by decide +kernel

def box250_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box250_gram56_left.bind (run (encodedSigns sides) 21 0x9183819571549183708273816381873175318195715491837531819591837590b3a590839853a0538053))).map Grid.toRows)
def box250_gram57_run0 : Option (Grid 12) := box250_gram57_run0Rows.map Grid.ofRows
theorem box250_gram57_run0_eq : (box250_gram56_left.bind (run (encodedSigns sides) 21 0x9183819571549183708273816381873175318195715491837531819591837590b3a590839853a0538053)) = box250_gram57_run0 := by decide +kernel

theorem box250_gram57_run : box250_gram56_left.bind (run (encodedSigns sides) 21 0x9183819571549183708273816381873175318195715491837531819591837590b3a590839853a0538053) = box250_gram57_run0 :=
  box250_gram57_run0_eq

def box250_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box250_gram57_run0 0 0 1 3 (40553038025031) false).map Grid.toRows)
def box250_gram57_left : Option (Grid 12) := box250_gram57_leftRows.map Grid.ofRows
theorem box250_gram57_left_eq : splitChild? (encodedSigns sides) box250_gram57_run0 0 0 1 3 (40553038025031) false = box250_gram57_left := by decide +kernel

def box250_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box250_gram57_run0 0 0 1 3 (40553038025031) true).map Grid.toRows)
def box250_gram57_right : Option (Grid 12) := box250_gram57_rightRows.map Grid.ofRows
theorem box250_gram57_right_eq : splitChild? (encodedSigns sides) box250_gram57_run0 0 0 1 3 (40553038025031) true = box250_gram57_right := by decide +kernel

def box250_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box250_gram57_right.bind (run (encodedSigns sides) 3 0x7082b0718031))).map Grid.toRows)
def box250_gram59_run0 : Option (Grid 12) := box250_gram59_run0Rows.map Grid.ofRows
theorem box250_gram59_run0_eq : (box250_gram57_right.bind (run (encodedSigns sides) 3 0x7082b0718031)) = box250_gram59_run0 := by decide +kernel

theorem box250_gram59_run : box250_gram57_right.bind (run (encodedSigns sides) 3 0x7082b0718031) = box250_gram59_run0 :=
  box250_gram59_run0_eq

def box250_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box250_gram59_run0 0 0 3 5 (-121231622536286) false).map Grid.toRows)
def box250_gram59_left : Option (Grid 12) := box250_gram59_leftRows.map Grid.ofRows
theorem box250_gram59_left_eq : splitChild? (encodedSigns sides) box250_gram59_run0 0 0 3 5 (-121231622536286) false = box250_gram59_left := by decide +kernel

def box250_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box250_gram59_run0 0 0 3 5 (-121231622536286) true).map Grid.toRows)
def box250_gram59_right : Option (Grid 12) := box250_gram59_rightRows.map Grid.ofRows
theorem box250_gram59_right_eq : splitChild? (encodedSigns sides) box250_gram59_run0 0 0 3 5 (-121231622536286) true = box250_gram59_right := by decide +kernel

def box250_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box250_gram59_left.bind (run (encodedSigns sides) 32 0xa6b8b186a9647154a89392838672b891968173816381b071763197b087907590b186b8a5715470828672b89173816381b0717631803197b087907590b18681959485a964a5647154918390838672b89173816381b071763165318431803197b087907590b1868195948571548672b8919681658173816381b07176318431643197b087907590b186715470828672b89173816381b071763197b087907590b186715470828672b89173816381b071763197b087907590b18671549183908370828672b89173816381b0717631803197b087907590b1868195809571549183908370828672b891738163816081b0717631803197b087907590b186819571549183908370828672b89173816381b071763197b087907590b186715470828672b89173816381b0717631803197b087907590b186819580957154b0a3918390837082803197b0b89087907590b3a581958095b0a3b893918390839853a153a05343515031))).map Grid.toRows)
def box250_gram60_run0 : Option (Grid 12) := box250_gram60_run0Rows.map Grid.ofRows
theorem box250_gram60_run0_eq : (box250_gram59_left.bind (run (encodedSigns sides) 32 0xa6b8b186a9647154a89392838672b891968173816381b071763197b087907590b186b8a5715470828672b89173816381b0717631803197b087907590b18681959485a964a5647154918390838672b89173816381b071763165318431803197b087907590b1868195948571548672b8919681658173816381b07176318431643197b087907590b186715470828672b89173816381b071763197b087907590b186715470828672b89173816381b071763197b087907590b18671549183908370828672b89173816381b0717631803197b087907590b1868195809571549183908370828672b891738163816081b0717631803197b087907590b186819571549183908370828672b89173816381b071763197b087907590b186715470828672b89173816381b0717631803197b087907590b186819580957154b0a3918390837082803197b0b89087907590b3a581958095b0a3b893918390839853a153a05343515031)) = box250_gram60_run0 := by decide +kernel

def box250_gram60_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box250_gram60_run0.bind (run (encodedSigns sides) 32 0xa6b8b186a9647154a89392838672b891968173816381b071763197b087907590b186b8a5715470828672b89173816381b0717631803197b087907590b18681959485a964a5647154918390838672b89173816381b071763165318431803197b087907590b1868195948571548672b8919681658173816381b07176318431643197b087907590b186715470828672b89173816381b071763197b087907590b186715470828672b89173816381b071763197b087907590b18671549183908370828672b89173816381b0717631803197b087907590b1868195809571549183908370828672b891738163816081b0717631803197b087907590b186819571549183908370828672b89173816381b071763197b087907590b186715470828672b8917381))).map Grid.toRows)
def box250_gram60_run32 : Option (Grid 12) := box250_gram60_run32Rows.map Grid.ofRows
theorem box250_gram60_run32_eq : (box250_gram60_run0.bind (run (encodedSigns sides) 32 0xa6b8b186a9647154a89392838672b891968173816381b071763197b087907590b186b8a5715470828672b89173816381b0717631803197b087907590b18681959485a964a5647154918390838672b89173816381b071763165318431803197b087907590b1868195948571548672b8919681658173816381b07176318431643197b087907590b186715470828672b89173816381b071763197b087907590b186715470828672b89173816381b071763197b087907590b18671549183908370828672b89173816381b0717631803197b087907590b1868195809571549183908370828672b891738163816081b0717631803197b087907590b186819571549183908370828672b89173816381b071763197b087907590b186715470828672b8917381)) = box250_gram60_run32 := by decide +kernel

def box250_gram60_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box250_gram60_run32.bind (run (encodedSigns sides) 32 0xa6b8b186a9647154a89392838672b891968173816381b071763197b087907590b186b8a5715470828672b89173816381b0717631803197b087907590b18681959485a964a5647154918390838672b89173816381b071763165318431803197b087907590b1868195948571548672b8919681658173816381b07176318431643197b087907590b186715470828672b89173816381b071763197b087907590b186715470828672b89173816381b071763197b087907590b18671549183908370828672b89173816381b0717631803197b087907590b186819580957154918390837082))).map Grid.toRows)
def box250_gram60_run64 : Option (Grid 12) := box250_gram60_run64Rows.map Grid.ofRows
theorem box250_gram60_run64_eq : (box250_gram60_run32.bind (run (encodedSigns sides) 32 0xa6b8b186a9647154a89392838672b891968173816381b071763197b087907590b186b8a5715470828672b89173816381b0717631803197b087907590b18681959485a964a5647154918390838672b89173816381b071763165318431803197b087907590b1868195948571548672b8919681658173816381b07176318431643197b087907590b186715470828672b89173816381b071763197b087907590b186715470828672b89173816381b071763197b087907590b18671549183908370828672b89173816381b0717631803197b087907590b186819580957154918390837082)) = box250_gram60_run64 := by decide +kernel

def box250_gram60_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box250_gram60_run64.bind (run (encodedSigns sides) 32 0xa6b8b186a9647154a89392838672b891968173816381b071763197b087907590b186b8a5715470828672b89173816381b0717631803197b087907590b18681959485a964a5647154918390838672b89173816381b071763165318431803197b087907590b1868195948571548672b8919681658173816381b07176318431643197b087907590b186715470828672b89173816381b071763197b087907590b1867154))).map Grid.toRows)
def box250_gram60_run96 : Option (Grid 12) := box250_gram60_run96Rows.map Grid.ofRows
theorem box250_gram60_run96_eq : (box250_gram60_run64.bind (run (encodedSigns sides) 32 0xa6b8b186a9647154a89392838672b891968173816381b071763197b087907590b186b8a5715470828672b89173816381b0717631803197b087907590b18681959485a964a5647154918390838672b89173816381b071763165318431803197b087907590b1868195948571548672b8919681658173816381b07176318431643197b087907590b186715470828672b89173816381b071763197b087907590b1867154)) = box250_gram60_run96 := by decide +kernel

def box250_gram60_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box250_gram60_run96.bind (run (encodedSigns sides) 32 0xa6b8b186a9647154a89392838672b891968173816381b071763197b087907590b186b8a5715470828672b89173816381b0717631803197b087907590b18681959485a964a5647154918390838672b89173816381b071763165318431803197b08790))).map Grid.toRows)
def box250_gram60_run128 : Option (Grid 12) := box250_gram60_run128Rows.map Grid.ofRows
theorem box250_gram60_run128_eq : (box250_gram60_run96.bind (run (encodedSigns sides) 32 0xa6b8b186a9647154a89392838672b891968173816381b071763197b087907590b186b8a5715470828672b89173816381b0717631803197b087907590b18681959485a964a5647154918390838672b89173816381b071763165318431803197b08790)) = box250_gram60_run128 := by decide +kernel

def box250_gram60_run160Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box250_gram60_run128.bind (run (encodedSigns sides) 17 0xa6b8b186a9647154a89392838672b891968173816381b071763197b087907590b186))).map Grid.toRows)
def box250_gram60_run160 : Option (Grid 12) := box250_gram60_run160Rows.map Grid.ofRows
theorem box250_gram60_run160_eq : (box250_gram60_run128.bind (run (encodedSigns sides) 17 0xa6b8b186a9647154a89392838672b891968173816381b071763197b087907590b186)) = box250_gram60_run160 := by decide +kernel

theorem box250_gram60_run : box250_gram59_left.bind (run (encodedSigns sides) 177 0xa6b8b186a9647154a89392838672b891968173816381b071763197b087907590b186b8a5715470828672b89173816381b0717631803197b087907590b18681959485a964a5647154918390838672b89173816381b071763165318431803197b087907590b1868195948571548672b8919681658173816381b07176318431643197b087907590b186715470828672b89173816381b071763197b087907590b186715470828672b89173816381b071763197b087907590b18671549183908370828672b89173816381b0717631803197b087907590b1868195809571549183908370828672b891738163816081b0717631803197b087907590b186819571549183908370828672b89173816381b071763197b087907590b186715470828672b89173816381b0717631803197b087907590b186819580957154b0a3918390837082803197b0b89087907590b3a581958095b0a3b893918390839853a153a05343515031) = box250_gram60_run160 :=
  run_from_eq (encodedSigns sides) 32 145 0xa6b8b186a9647154a89392838672b891968173816381b071763197b087907590b186b8a5715470828672b89173816381b0717631803197b087907590b18681959485a964a5647154918390838672b89173816381b071763165318431803197b087907590b1868195948571548672b8919681658173816381b07176318431643197b087907590b186715470828672b89173816381b071763197b087907590b186715470828672b89173816381b071763197b087907590b18671549183908370828672b89173816381b0717631803197b087907590b1868195809571549183908370828672b891738163816081b0717631803197b087907590b186819571549183908370828672b89173816381b071763197b087907590b186715470828672b89173816381b0717631803197b087907590b186819580957154b0a3918390837082803197b0b89087907590b3a581958095b0a3b893918390839853a153a05343515031 box250_gram60_run0_eq (run_from_eq (encodedSigns sides) 32 113 0xa6b8b186a9647154a89392838672b891968173816381b071763197b087907590b186b8a5715470828672b89173816381b0717631803197b087907590b18681959485a964a5647154918390838672b89173816381b071763165318431803197b087907590b1868195948571548672b8919681658173816381b07176318431643197b087907590b186715470828672b89173816381b071763197b087907590b186715470828672b89173816381b071763197b087907590b18671549183908370828672b89173816381b0717631803197b087907590b1868195809571549183908370828672b891738163816081b0717631803197b087907590b186819571549183908370828672b89173816381b071763197b087907590b186715470828672b8917381 box250_gram60_run32_eq (run_from_eq (encodedSigns sides) 32 81 0xa6b8b186a9647154a89392838672b891968173816381b071763197b087907590b186b8a5715470828672b89173816381b0717631803197b087907590b18681959485a964a5647154918390838672b89173816381b071763165318431803197b087907590b1868195948571548672b8919681658173816381b07176318431643197b087907590b186715470828672b89173816381b071763197b087907590b186715470828672b89173816381b071763197b087907590b18671549183908370828672b89173816381b0717631803197b087907590b186819580957154918390837082 box250_gram60_run64_eq (run_from_eq (encodedSigns sides) 32 49 0xa6b8b186a9647154a89392838672b891968173816381b071763197b087907590b186b8a5715470828672b89173816381b0717631803197b087907590b18681959485a964a5647154918390838672b89173816381b071763165318431803197b087907590b1868195948571548672b8919681658173816381b07176318431643197b087907590b186715470828672b89173816381b071763197b087907590b1867154 box250_gram60_run96_eq (run_from_eq (encodedSigns sides) 32 17 0xa6b8b186a9647154a89392838672b891968173816381b071763197b087907590b186b8a5715470828672b89173816381b0717631803197b087907590b18681959485a964a5647154918390838672b89173816381b071763165318431803197b08790 box250_gram60_run128_eq (box250_gram60_run160_eq)))))

def box250_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box250_gram60_run160 0 0 1 3 (45743808662275) false).map Grid.toRows)
def box250_gram60_left : Option (Grid 12) := box250_gram60_leftRows.map Grid.ofRows
theorem box250_gram60_left_eq : splitChild? (encodedSigns sides) box250_gram60_run160 0 0 1 3 (45743808662275) false = box250_gram60_left := by decide +kernel

def box250_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box250_gram60_run160 0 0 1 3 (45743808662275) true).map Grid.toRows)
def box250_gram60_right : Option (Grid 12) := box250_gram60_rightRows.map Grid.ofRows
theorem box250_gram60_right_eq : splitChild? (encodedSigns sides) box250_gram60_run160 0 0 1 3 (45743808662275) true = box250_gram60_right := by decide +kernel

def box250_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box250_gram55_right.bind (run (encodedSigns sides) 2 0x50414031))).map Grid.toRows)
def box250_gram71_run0 : Option (Grid 12) := box250_gram71_run0Rows.map Grid.ofRows
theorem box250_gram71_run0_eq : (box250_gram55_right.bind (run (encodedSigns sides) 2 0x50414031)) = box250_gram71_run0 := by decide +kernel

theorem box250_gram71_run : box250_gram55_right.bind (run (encodedSigns sides) 2 0x50414031) = box250_gram71_run0 :=
  box250_gram71_run0_eq

def box250_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box250_gram71_run0 0 0 3 5 (-114152682173826) false).map Grid.toRows)
def box250_gram71_left : Option (Grid 12) := box250_gram71_leftRows.map Grid.ofRows
theorem box250_gram71_left_eq : splitChild? (encodedSigns sides) box250_gram71_run0 0 0 3 5 (-114152682173826) false = box250_gram71_left := by decide +kernel

def box250_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box250_gram71_run0 0 0 3 5 (-114152682173826) true).map Grid.toRows)
def box250_gram71_right : Option (Grid 12) := box250_gram71_rightRows.map Grid.ofRows
theorem box250_gram71_right_eq : splitChild? (encodedSigns sides) box250_gram71_run0 0 0 3 5 (-114152682173826) true = box250_gram71_right := by decide +kernel

theorem box250_gram99_run : box250_gram1_right.bind (run (encodedSigns sides) 0 0x0) = box250_gram1_right :=
  run_from_zero (encodedSigns sides) 0 box250_gram1_right

def box250_gram99_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box250_gram1_right 0 0 1 3 (71697661848499) false).map Grid.toRows)
def box250_gram99_left : Option (Grid 12) := box250_gram99_leftRows.map Grid.ofRows
theorem box250_gram99_left_eq : splitChild? (encodedSigns sides) box250_gram1_right 0 0 1 3 (71697661848499) false = box250_gram99_left := by decide +kernel

def box250_gram99_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box250_gram1_right 0 0 1 3 (71697661848499) true).map Grid.toRows)
def box250_gram99_right : Option (Grid 12) := box250_gram99_rightRows.map Grid.ofRows
theorem box250_gram99_right_eq : splitChild? (encodedSigns sides) box250_gram1_right 0 0 1 3 (71697661848499) true = box250_gram99_right := by decide +kernel

def box250_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box250_gram99_right.bind (run (encodedSigns sides) 4 0x6021213063813281))).map Grid.toRows)
def box250_gram113_run0 : Option (Grid 12) := box250_gram113_run0Rows.map Grid.ofRows
theorem box250_gram113_run0_eq : (box250_gram99_right.bind (run (encodedSigns sides) 4 0x6021213063813281)) = box250_gram113_run0 := by decide +kernel

theorem box250_gram113_run : box250_gram99_right.bind (run (encodedSigns sides) 4 0x6021213063813281) = box250_gram113_run0 :=
  box250_gram113_run0_eq

def box250_gram113_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box250_gram113_run0 0 0 3 5 (-65083149099724) false).map Grid.toRows)
def box250_gram113_left : Option (Grid 12) := box250_gram113_leftRows.map Grid.ofRows
theorem box250_gram113_left_eq : splitChild? (encodedSigns sides) box250_gram113_run0 0 0 3 5 (-65083149099724) false = box250_gram113_left := by decide +kernel

def box250_gram113_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box250_gram113_run0 0 0 3 5 (-65083149099724) true).map Grid.toRows)
def box250_gram113_right : Option (Grid 12) := box250_gram113_rightRows.map Grid.ofRows
theorem box250_gram113_right_eq : splitChild? (encodedSigns sides) box250_gram113_run0 0 0 3 5 (-65083149099724) true = box250_gram113_right := by decide +kernel

def box250_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box250_gram113_left.bind (run (encodedSigns sides) 1 0x9853))).map Grid.toRows)
def box250_gram114_run0 : Option (Grid 12) := box250_gram114_run0Rows.map Grid.ofRows
theorem box250_gram114_run0_eq : (box250_gram113_left.bind (run (encodedSigns sides) 1 0x9853)) = box250_gram114_run0 := by decide +kernel

theorem box250_gram114_run : box250_gram113_left.bind (run (encodedSigns sides) 1 0x9853) = box250_gram114_run0 :=
  box250_gram114_run0_eq

def box250_gram114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box250_gram114_run0 0 0 1 3 (92460744397478) false).map Grid.toRows)
def box250_gram114_left : Option (Grid 12) := box250_gram114_leftRows.map Grid.ofRows
theorem box250_gram114_left_eq : splitChild? (encodedSigns sides) box250_gram114_run0 0 0 1 3 (92460744397478) false = box250_gram114_left := by decide +kernel

def box250_gram114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box250_gram114_run0 0 0 1 3 (92460744397478) true).map Grid.toRows)
def box250_gram114_right : Option (Grid 12) := box250_gram114_rightRows.map Grid.ofRows
theorem box250_gram114_right_eq : splitChild? (encodedSigns sides) box250_gram114_run0 0 0 1 3 (92460744397478) true = box250_gram114_right := by decide +kernel

end LinePackings.Certificates.Direct.TwelveMotion.Row30768
