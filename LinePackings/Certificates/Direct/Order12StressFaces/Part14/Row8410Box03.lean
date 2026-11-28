module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8410Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8410Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 8410 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box8410_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row8410Pattern row8410Cuts (204896190859312, 205265626766245)))).map Grid.toRows)
private def box8410_3_start : Option (Grid 12) := box8410_3_startRows.map Grid.ofRows
private theorem box8410_3_start_eq : (some (angleStart row8410Pattern row8410Cuts (204896190859312, 205265626766245))) = box8410_3_start := by decide +kernel

private def box8410_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8410_3_start.bind (run row8410Orientation.signs 21 0x714343713210b475a265403121303210a4b965a8b5a6b685a475a865b194957471436582437121303210))).map Grid.toRows)
private def box8410_3_gram0_run0 : Option (Grid 12) := box8410_3_gram0_run0Rows.map Grid.ofRows
private theorem box8410_3_gram0_run0_eq : (box8410_3_start.bind (run row8410Orientation.signs 21 0x714343713210b475a265403121303210a4b965a8b5a6b685a475a865b194957471436582437121303210)) = box8410_3_gram0_run0 := by decide +kernel

private theorem box8410_3_gram0_run : box8410_3_start.bind (run row8410Orientation.signs 21 0x714343713210b475a265403121303210a4b965a8b5a6b685a475a865b194957471436582437121303210) = box8410_3_gram0_run0 :=
  box8410_3_gram0_run0_eq

private def box8410_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8410Orientation.signs box8410_3_gram0_run0 0 0 1 11 (64646179830609) false).map Grid.toRows)
private def box8410_3_gram0_left : Option (Grid 12) := box8410_3_gram0_leftRows.map Grid.ofRows
private theorem box8410_3_gram0_left_eq : splitChild? row8410Orientation.signs box8410_3_gram0_run0 0 0 1 11 (64646179830609) false = box8410_3_gram0_left := by decide +kernel

private def box8410_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8410Orientation.signs box8410_3_gram0_run0 0 0 1 11 (64646179830609) true).map Grid.toRows)
private def box8410_3_gram0_right : Option (Grid 12) := box8410_3_gram0_rightRows.map Grid.ofRows
private theorem box8410_3_gram0_right_eq : splitChild? row8410Orientation.signs box8410_3_gram0_run0 0 0 1 11 (64646179830609) true = box8410_3_gram0_right := by decide +kernel

private theorem box8410_3_gram1_run : box8410_3_gram0_left.bind (run row8410Orientation.signs 0 0x0) = box8410_3_gram0_left :=
  run_from_zero row8410Orientation.signs 0 box8410_3_gram0_left

private def box8410_3_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8410Orientation.signs box8410_3_gram0_left 0 0 1 11 (-5663543637209) false).map Grid.toRows)
private def box8410_3_gram1_left : Option (Grid 12) := box8410_3_gram1_leftRows.map Grid.ofRows
private theorem box8410_3_gram1_left_eq : splitChild? row8410Orientation.signs box8410_3_gram0_left 0 0 1 11 (-5663543637209) false = box8410_3_gram1_left := by decide +kernel

private def box8410_3_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8410Orientation.signs box8410_3_gram0_left 0 0 1 11 (-5663543637209) true).map Grid.toRows)
private def box8410_3_gram1_right : Option (Grid 12) := box8410_3_gram1_rightRows.map Grid.ofRows
private theorem box8410_3_gram1_right_eq : splitChild? row8410Orientation.signs box8410_3_gram0_left 0 0 1 11 (-5663543637209) true = box8410_3_gram1_right := by decide +kernel

private def box8410_3_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8410_3_gram1_left.bind (run row8410Orientation.signs 7 0x7154754174b971b951b9b574b491))).map Grid.toRows)
private def box8410_3_gram2_run0 : Option (Grid 12) := box8410_3_gram2_run0Rows.map Grid.ofRows
private theorem box8410_3_gram2_run0_eq : (box8410_3_gram1_left.bind (run row8410Orientation.signs 7 0x7154754174b971b951b9b574b491)) = box8410_3_gram2_run0 := by decide +kernel

private theorem box8410_3_gram2_run : box8410_3_gram1_left.bind (run row8410Orientation.signs 7 0x7154754174b971b951b9b574b491) = box8410_3_gram2_run0 :=
  box8410_3_gram2_run0_eq

def box8410_3_gram2 : Tree 12 := .close 7 0x7154754174b971b951b9b574b491
private theorem box8410_3_gram2_checked : box8410_3_gram2.checkToFrom row8410Orientation.signs (fun _ => false) box8410_3_gram1_left = true :=
  Tree.checkToFrom_close_eq box8410_3_gram2_run (by decide +kernel)

private def box8410_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8410_3_gram1_right.bind (run row8410Orientation.signs 4 0xa491a1b9a1b7b491))).map Grid.toRows)
private def box8410_3_gram3_run0 : Option (Grid 12) := box8410_3_gram3_run0Rows.map Grid.ofRows
private theorem box8410_3_gram3_run0_eq : (box8410_3_gram1_right.bind (run row8410Orientation.signs 4 0xa491a1b9a1b7b491)) = box8410_3_gram3_run0 := by decide +kernel

private theorem box8410_3_gram3_run : box8410_3_gram1_right.bind (run row8410Orientation.signs 4 0xa491a1b9a1b7b491) = box8410_3_gram3_run0 :=
  box8410_3_gram3_run0_eq

private def box8410_3_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8410Orientation.signs box8410_3_gram3_run0 0 0 4 11 (70334697496749) false).map Grid.toRows)
private def box8410_3_gram3_left : Option (Grid 12) := box8410_3_gram3_leftRows.map Grid.ofRows
private theorem box8410_3_gram3_left_eq : splitChild? row8410Orientation.signs box8410_3_gram3_run0 0 0 4 11 (70334697496749) false = box8410_3_gram3_left := by decide +kernel

private def box8410_3_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8410Orientation.signs box8410_3_gram3_run0 0 0 4 11 (70334697496749) true).map Grid.toRows)
private def box8410_3_gram3_right : Option (Grid 12) := box8410_3_gram3_rightRows.map Grid.ofRows
private theorem box8410_3_gram3_right_eq : splitChild? row8410Orientation.signs box8410_3_gram3_run0 0 0 4 11 (70334697496749) true = box8410_3_gram3_right := by decide +kernel

private def box8410_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8410_3_gram3_left.bind (run row8410Orientation.signs 12 0xb1a7a15471547143437174a971a951a9a154a4b951b9b574))).map Grid.toRows)
private def box8410_3_gram4_run0 : Option (Grid 12) := box8410_3_gram4_run0Rows.map Grid.ofRows
private theorem box8410_3_gram4_run0_eq : (box8410_3_gram3_left.bind (run row8410Orientation.signs 12 0xb1a7a15471547143437174a971a951a9a154a4b951b9b574)) = box8410_3_gram4_run0 := by decide +kernel

private theorem box8410_3_gram4_run : box8410_3_gram3_left.bind (run row8410Orientation.signs 12 0xb1a7a15471547143437174a971a951a9a154a4b951b9b574) = box8410_3_gram4_run0 :=
  box8410_3_gram4_run0_eq

def box8410_3_gram4 : Tree 12 := .close 12 0xb1a7a15471547143437174a971a951a9a154a4b951b9b574
private theorem box8410_3_gram4_checked : box8410_3_gram4.checkToFrom row8410Orientation.signs (fun _ => false) box8410_3_gram3_left = true :=
  Tree.checkToFrom_close_eq box8410_3_gram4_run (by decide +kernel)

private def box8410_3_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8410_3_gram3_right.bind (run row8410Orientation.signs 7 0x41a551a4a154a4b9518787b481b4))).map Grid.toRows)
private def box8410_3_gram5_run0 : Option (Grid 12) := box8410_3_gram5_run0Rows.map Grid.ofRows
private theorem box8410_3_gram5_run0_eq : (box8410_3_gram3_right.bind (run row8410Orientation.signs 7 0x41a551a4a154a4b9518787b481b4)) = box8410_3_gram5_run0 := by decide +kernel

private theorem box8410_3_gram5_run : box8410_3_gram3_right.bind (run row8410Orientation.signs 7 0x41a551a4a154a4b9518787b481b4) = box8410_3_gram5_run0 :=
  box8410_3_gram5_run0_eq

def box8410_3_gram5 : Tree 12 := .close 7 0x41a551a4a154a4b9518787b481b4
private theorem box8410_3_gram5_checked : box8410_3_gram5.checkToFrom row8410Orientation.signs (fun _ => false) box8410_3_gram3_right = true :=
  Tree.checkToFrom_close_eq box8410_3_gram5_run (by decide +kernel)

def box8410_3_gram3 : Tree 12 := .split 4 0xa491a1b9a1b7b491 4 11 (70334697496749) box8410_3_gram4 box8410_3_gram5
private theorem box8410_3_gram3_checked : box8410_3_gram3.checkToFrom row8410Orientation.signs (fun _ => false) box8410_3_gram1_right = true :=
  Tree.checkToFrom_split_eq box8410_3_gram3_run box8410_3_gram3_left_eq box8410_3_gram3_right_eq box8410_3_gram4_checked box8410_3_gram5_checked

def box8410_3_gram1 : Tree 12 := .split 0 0x0 1 11 (-5663543637209) box8410_3_gram2 box8410_3_gram3
private theorem box8410_3_gram1_checked : box8410_3_gram1.checkToFrom row8410Orientation.signs (fun _ => false) box8410_3_gram0_left = true :=
  Tree.checkToFrom_split_eq box8410_3_gram1_run box8410_3_gram1_left_eq box8410_3_gram1_right_eq box8410_3_gram2_checked box8410_3_gram3_checked

private theorem box8410_3_gram6_run : box8410_3_gram0_right.bind (run row8410Orientation.signs 0 0x0) = box8410_3_gram0_right :=
  run_from_zero row8410Orientation.signs 0 box8410_3_gram0_right

private def box8410_3_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8410Orientation.signs box8410_3_gram0_right 0 0 1 11 (134955903298427) false).map Grid.toRows)
private def box8410_3_gram6_left : Option (Grid 12) := box8410_3_gram6_leftRows.map Grid.ofRows
private theorem box8410_3_gram6_left_eq : splitChild? row8410Orientation.signs box8410_3_gram0_right 0 0 1 11 (134955903298427) false = box8410_3_gram6_left := by decide +kernel

private def box8410_3_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8410Orientation.signs box8410_3_gram0_right 0 0 1 11 (134955903298427) true).map Grid.toRows)
private def box8410_3_gram6_right : Option (Grid 12) := box8410_3_gram6_rightRows.map Grid.ofRows
private theorem box8410_3_gram6_right_eq : splitChild? row8410Orientation.signs box8410_3_gram0_right 0 0 1 11 (134955903298427) true = box8410_3_gram6_right := by decide +kernel

private def box8410_3_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8410_3_gram6_left.bind (run row8410Orientation.signs 12 0x312032a4a243a432324021404320421040755074703171b9))).map Grid.toRows)
private def box8410_3_gram7_run0 : Option (Grid 12) := box8410_3_gram7_run0Rows.map Grid.ofRows
private theorem box8410_3_gram7_run0_eq : (box8410_3_gram6_left.bind (run row8410Orientation.signs 12 0x312032a4a243a432324021404320421040755074703171b9)) = box8410_3_gram7_run0 := by decide +kernel

private theorem box8410_3_gram7_run : box8410_3_gram6_left.bind (run row8410Orientation.signs 12 0x312032a4a243a432324021404320421040755074703171b9) = box8410_3_gram7_run0 :=
  box8410_3_gram7_run0_eq

def box8410_3_gram7 : Tree 12 := .close 12 0x312032a4a243a432324021404320421040755074703171b9
private theorem box8410_3_gram7_checked : box8410_3_gram7.checkToFrom row8410Orientation.signs (fun _ => false) box8410_3_gram6_left = true :=
  Tree.checkToFrom_close_eq box8410_3_gram7_run (by decide +kernel)

private def box8410_3_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8410_3_gram6_right.bind (run row8410Orientation.signs 2 0x93bab341))).map Grid.toRows)
private def box8410_3_gram8_run0 : Option (Grid 12) := box8410_3_gram8_run0Rows.map Grid.ofRows
private theorem box8410_3_gram8_run0_eq : (box8410_3_gram6_right.bind (run row8410Orientation.signs 2 0x93bab341)) = box8410_3_gram8_run0 := by decide +kernel

private theorem box8410_3_gram8_run : box8410_3_gram6_right.bind (run row8410Orientation.signs 2 0x93bab341) = box8410_3_gram8_run0 :=
  box8410_3_gram8_run0_eq

private def box8410_3_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8410Orientation.signs box8410_3_gram8_run0 0 0 4 11 (80707456105387) false).map Grid.toRows)
private def box8410_3_gram8_left : Option (Grid 12) := box8410_3_gram8_leftRows.map Grid.ofRows
private theorem box8410_3_gram8_left_eq : splitChild? row8410Orientation.signs box8410_3_gram8_run0 0 0 4 11 (80707456105387) false = box8410_3_gram8_left := by decide +kernel

private def box8410_3_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8410Orientation.signs box8410_3_gram8_run0 0 0 4 11 (80707456105387) true).map Grid.toRows)
private def box8410_3_gram8_right : Option (Grid 12) := box8410_3_gram8_rightRows.map Grid.ofRows
private theorem box8410_3_gram8_right_eq : splitChild? row8410Orientation.signs box8410_3_gram8_run0 0 0 4 11 (80707456105387) true = box8410_3_gram8_right := by decide +kernel

private def box8410_3_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8410_3_gram8_left.bind (run row8410Orientation.signs 9 0xb174714343b1b341b43143a9a4b793b7b341))).map Grid.toRows)
private def box8410_3_gram9_run0 : Option (Grid 12) := box8410_3_gram9_run0Rows.map Grid.ofRows
private theorem box8410_3_gram9_run0_eq : (box8410_3_gram8_left.bind (run row8410Orientation.signs 9 0xb174714343b1b341b43143a9a4b793b7b341)) = box8410_3_gram9_run0 := by decide +kernel

private theorem box8410_3_gram9_run : box8410_3_gram8_left.bind (run row8410Orientation.signs 9 0xb174714343b1b341b43143a9a4b793b7b341) = box8410_3_gram9_run0 :=
  box8410_3_gram9_run0_eq

def box8410_3_gram9 : Tree 12 := .close 9 0xb174714343b1b341b43143a9a4b793b7b341
private theorem box8410_3_gram9_checked : box8410_3_gram9.checkToFrom row8410Orientation.signs (fun _ => false) box8410_3_gram8_left = true :=
  Tree.checkToFrom_close_eq box8410_3_gram9_run (by decide +kernel)

private def box8410_3_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8410_3_gram8_right.bind (run row8410Orientation.signs 32 0x403143214021324021304320427532a4a24343a2a43243717241324140312130729642a5a26576a432a465947154437142a9518764a542a595a47154a4b964b981b7518787b587b481b4b574))).map Grid.toRows)
private def box8410_3_gram10_run0 : Option (Grid 12) := box8410_3_gram10_run0Rows.map Grid.ofRows
private theorem box8410_3_gram10_run0_eq : (box8410_3_gram8_right.bind (run row8410Orientation.signs 32 0x403143214021324021304320427532a4a24343a2a43243717241324140312130729642a5a26576a432a465947154437142a9518764a542a595a47154a4b964b981b7518787b587b481b4b574)) = box8410_3_gram10_run0 := by decide +kernel

private def box8410_3_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8410_3_gram10_run0.bind (run row8410Orientation.signs 6 0x403143214021324021304320))).map Grid.toRows)
private def box8410_3_gram10_run32 : Option (Grid 12) := box8410_3_gram10_run32Rows.map Grid.ofRows
private theorem box8410_3_gram10_run32_eq : (box8410_3_gram10_run0.bind (run row8410Orientation.signs 6 0x403143214021324021304320)) = box8410_3_gram10_run32 := by decide +kernel

private theorem box8410_3_gram10_run : box8410_3_gram8_right.bind (run row8410Orientation.signs 38 0x403143214021324021304320427532a4a24343a2a43243717241324140312130729642a5a26576a432a465947154437142a9518764a542a595a47154a4b964b981b7518787b587b481b4b574) = box8410_3_gram10_run32 :=
  run_from_eq row8410Orientation.signs 32 6 0x403143214021324021304320427532a4a24343a2a43243717241324140312130729642a5a26576a432a465947154437142a9518764a542a595a47154a4b964b981b7518787b587b481b4b574 box8410_3_gram10_run0_eq (box8410_3_gram10_run32_eq)

def box8410_3_gram10 : Tree 12 := .close 38 0x403143214021324021304320427532a4a24343a2a43243717241324140312130729642a5a26576a432a465947154437142a9518764a542a595a47154a4b964b981b7518787b587b481b4b574
private theorem box8410_3_gram10_checked : box8410_3_gram10.checkToFrom row8410Orientation.signs (fun _ => false) box8410_3_gram8_right = true :=
  Tree.checkToFrom_close_eq box8410_3_gram10_run (by decide +kernel)

def box8410_3_gram8 : Tree 12 := .split 2 0x93bab341 4 11 (80707456105387) box8410_3_gram9 box8410_3_gram10
private theorem box8410_3_gram8_checked : box8410_3_gram8.checkToFrom row8410Orientation.signs (fun _ => false) box8410_3_gram6_right = true :=
  Tree.checkToFrom_split_eq box8410_3_gram8_run box8410_3_gram8_left_eq box8410_3_gram8_right_eq box8410_3_gram9_checked box8410_3_gram10_checked

def box8410_3_gram6 : Tree 12 := .split 0 0x0 1 11 (134955903298427) box8410_3_gram7 box8410_3_gram8
private theorem box8410_3_gram6_checked : box8410_3_gram6.checkToFrom row8410Orientation.signs (fun _ => false) box8410_3_gram0_right = true :=
  Tree.checkToFrom_split_eq box8410_3_gram6_run box8410_3_gram6_left_eq box8410_3_gram6_right_eq box8410_3_gram7_checked box8410_3_gram8_checked

def box8410_3_gram0 : Tree 12 := .split 21 0x714343713210b475a265403121303210a4b965a8b5a6b685a475a865b194957471436582437121303210 1 11 (64646179830609) box8410_3_gram1 box8410_3_gram6
private theorem box8410_3_gram0_checked : box8410_3_gram0.checkToFrom row8410Orientation.signs (fun _ => false) box8410_3_start = true :=
  Tree.checkToFrom_split_eq box8410_3_gram0_run box8410_3_gram0_left_eq box8410_3_gram0_right_eq box8410_3_gram1_checked box8410_3_gram6_checked

def box8410_3 : CoherenceTree 12 := .box box8410_3_gram0

theorem box8410_3_checked : box8410_3.withAngles row8410Pattern row8410Orientation.signs row8410Cuts
    (fun _ _ => false) (204896190859312, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row8410Pattern) (s := row8410Orientation.signs) (cuts := row8410Cuts)
    (finish := (fun _ _ => false)) (b := (204896190859312, 205265626766245)) (t := box8410_3_gram0)
    box8410_3_start_eq box8410_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
