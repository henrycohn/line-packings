module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8410Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8410Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 8410 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box8410_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row8410Pattern row8410Cuts (204157319045446, 204526754952379)))).map Grid.toRows)
private def box8410_1_start : Option (Grid 12) := box8410_1_startRows.map Grid.ofRows
private theorem box8410_1_start_eq : (some (angleStart row8410Pattern row8410Cuts (204157319045446, 204526754952379))) = box8410_1_start := by decide +kernel

private def box8410_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8410_1_start.bind (run row8410Orientation.signs 16 0xb47571434371403121303210a4b953a7a475b194957471436582437121303210))).map Grid.toRows)
private def box8410_1_gram0_run0 : Option (Grid 12) := box8410_1_gram0_run0Rows.map Grid.ofRows
private theorem box8410_1_gram0_run0_eq : (box8410_1_start.bind (run row8410Orientation.signs 16 0xb47571434371403121303210a4b953a7a475b194957471436582437121303210)) = box8410_1_gram0_run0 := by decide +kernel

private theorem box8410_1_gram0_run : box8410_1_start.bind (run row8410Orientation.signs 16 0xb47571434371403121303210a4b953a7a475b194957471436582437121303210) = box8410_1_gram0_run0 :=
  box8410_1_gram0_run0_eq

private def box8410_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8410Orientation.signs box8410_1_gram0_run0 0 0 1 11 (61572824657415) false).map Grid.toRows)
private def box8410_1_gram0_left : Option (Grid 12) := box8410_1_gram0_leftRows.map Grid.ofRows
private theorem box8410_1_gram0_left_eq : splitChild? row8410Orientation.signs box8410_1_gram0_run0 0 0 1 11 (61572824657415) false = box8410_1_gram0_left := by decide +kernel

private def box8410_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8410Orientation.signs box8410_1_gram0_run0 0 0 1 11 (61572824657415) true).map Grid.toRows)
private def box8410_1_gram0_right : Option (Grid 12) := box8410_1_gram0_rightRows.map Grid.ofRows
private theorem box8410_1_gram0_right_eq : splitChild? row8410Orientation.signs box8410_1_gram0_run0 0 0 1 11 (61572824657415) true = box8410_1_gram0_right := by decide +kernel

private def box8410_1_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8410_1_gram0_left.bind (run row8410Orientation.signs 3 0x715451b9b574))).map Grid.toRows)
private def box8410_1_gram1_run0 : Option (Grid 12) := box8410_1_gram1_run0Rows.map Grid.ofRows
private theorem box8410_1_gram1_run0_eq : (box8410_1_gram0_left.bind (run row8410Orientation.signs 3 0x715451b9b574)) = box8410_1_gram1_run0 := by decide +kernel

private theorem box8410_1_gram1_run : box8410_1_gram0_left.bind (run row8410Orientation.signs 3 0x715451b9b574) = box8410_1_gram1_run0 :=
  box8410_1_gram1_run0_eq

private def box8410_1_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8410Orientation.signs box8410_1_gram1_run0 0 0 1 11 (-9773852329923) false).map Grid.toRows)
private def box8410_1_gram1_left : Option (Grid 12) := box8410_1_gram1_leftRows.map Grid.ofRows
private theorem box8410_1_gram1_left_eq : splitChild? row8410Orientation.signs box8410_1_gram1_run0 0 0 1 11 (-9773852329923) false = box8410_1_gram1_left := by decide +kernel

private def box8410_1_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8410Orientation.signs box8410_1_gram1_run0 0 0 1 11 (-9773852329923) true).map Grid.toRows)
private def box8410_1_gram1_right : Option (Grid 12) := box8410_1_gram1_rightRows.map Grid.ofRows
private theorem box8410_1_gram1_right_eq : splitChild? row8410Orientation.signs box8410_1_gram1_run0 0 0 1 11 (-9773852329923) true = box8410_1_gram1_right := by decide +kernel

private def box8410_1_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8410_1_gram1_left.bind (run row8410Orientation.signs 7 0x754171b951b974a9a4b791b4b491))).map Grid.toRows)
private def box8410_1_gram2_run0 : Option (Grid 12) := box8410_1_gram2_run0Rows.map Grid.ofRows
private theorem box8410_1_gram2_run0_eq : (box8410_1_gram1_left.bind (run row8410Orientation.signs 7 0x754171b951b974a9a4b791b4b491)) = box8410_1_gram2_run0 := by decide +kernel

private theorem box8410_1_gram2_run : box8410_1_gram1_left.bind (run row8410Orientation.signs 7 0x754171b951b974a9a4b791b4b491) = box8410_1_gram2_run0 :=
  box8410_1_gram2_run0_eq

def box8410_1_gram2 : Tree 12 := .close 7 0x754171b951b974a9a4b791b4b491
private theorem box8410_1_gram2_checked : box8410_1_gram2.checkToFrom row8410Orientation.signs (fun _ => false) box8410_1_gram1_left = true :=
  Tree.checkToFrom_close_eq box8410_1_gram2_run (by decide +kernel)

private def box8410_1_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8410_1_gram1_right.bind (run row8410Orientation.signs 4 0xa491a1b9a1b7b491))).map Grid.toRows)
private def box8410_1_gram3_run0 : Option (Grid 12) := box8410_1_gram3_run0Rows.map Grid.ofRows
private theorem box8410_1_gram3_run0_eq : (box8410_1_gram1_right.bind (run row8410Orientation.signs 4 0xa491a1b9a1b7b491)) = box8410_1_gram3_run0 := by decide +kernel

private theorem box8410_1_gram3_run : box8410_1_gram1_right.bind (run row8410Orientation.signs 4 0xa491a1b9a1b7b491) = box8410_1_gram3_run0 :=
  box8410_1_gram3_run0_eq

private def box8410_1_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8410Orientation.signs box8410_1_gram3_run0 0 0 4 11 (68932872902260) false).map Grid.toRows)
private def box8410_1_gram3_left : Option (Grid 12) := box8410_1_gram3_leftRows.map Grid.ofRows
private theorem box8410_1_gram3_left_eq : splitChild? row8410Orientation.signs box8410_1_gram3_run0 0 0 4 11 (68932872902260) false = box8410_1_gram3_left := by decide +kernel

private def box8410_1_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8410Orientation.signs box8410_1_gram3_run0 0 0 4 11 (68932872902260) true).map Grid.toRows)
private def box8410_1_gram3_right : Option (Grid 12) := box8410_1_gram3_rightRows.map Grid.ofRows
private theorem box8410_1_gram3_right_eq : splitChild? row8410Orientation.signs box8410_1_gram3_run0 0 0 4 11 (68932872902260) true = box8410_1_gram3_right := by decide +kernel

private def box8410_1_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8410_1_gram3_left.bind (run row8410Orientation.signs 10 0x41a55174714343a174a951a9a154a4b951b9b574))).map Grid.toRows)
private def box8410_1_gram4_run0 : Option (Grid 12) := box8410_1_gram4_run0Rows.map Grid.ofRows
private theorem box8410_1_gram4_run0_eq : (box8410_1_gram3_left.bind (run row8410Orientation.signs 10 0x41a55174714343a174a951a9a154a4b951b9b574)) = box8410_1_gram4_run0 := by decide +kernel

private theorem box8410_1_gram4_run : box8410_1_gram3_left.bind (run row8410Orientation.signs 10 0x41a55174714343a174a951a9a154a4b951b9b574) = box8410_1_gram4_run0 :=
  box8410_1_gram4_run0_eq

def box8410_1_gram4 : Tree 12 := .close 10 0x41a55174714343a174a951a9a154a4b951b9b574
private theorem box8410_1_gram4_checked : box8410_1_gram4.checkToFrom row8410Orientation.signs (fun _ => false) box8410_1_gram3_left = true :=
  Tree.checkToFrom_close_eq box8410_1_gram4_run (by decide +kernel)

private def box8410_1_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8410_1_gram3_right.bind (run row8410Orientation.signs 7 0xa154a4b9a1b9518787b491b481b4))).map Grid.toRows)
private def box8410_1_gram5_run0 : Option (Grid 12) := box8410_1_gram5_run0Rows.map Grid.ofRows
private theorem box8410_1_gram5_run0_eq : (box8410_1_gram3_right.bind (run row8410Orientation.signs 7 0xa154a4b9a1b9518787b491b481b4)) = box8410_1_gram5_run0 := by decide +kernel

private theorem box8410_1_gram5_run : box8410_1_gram3_right.bind (run row8410Orientation.signs 7 0xa154a4b9a1b9518787b491b481b4) = box8410_1_gram5_run0 :=
  box8410_1_gram5_run0_eq

def box8410_1_gram5 : Tree 12 := .close 7 0xa154a4b9a1b9518787b491b481b4
private theorem box8410_1_gram5_checked : box8410_1_gram5.checkToFrom row8410Orientation.signs (fun _ => false) box8410_1_gram3_right = true :=
  Tree.checkToFrom_close_eq box8410_1_gram5_run (by decide +kernel)

def box8410_1_gram3 : Tree 12 := .split 4 0xa491a1b9a1b7b491 4 11 (68932872902260) box8410_1_gram4 box8410_1_gram5
private theorem box8410_1_gram3_checked : box8410_1_gram3.checkToFrom row8410Orientation.signs (fun _ => false) box8410_1_gram1_right = true :=
  Tree.checkToFrom_split_eq box8410_1_gram3_run box8410_1_gram3_left_eq box8410_1_gram3_right_eq box8410_1_gram4_checked box8410_1_gram5_checked

def box8410_1_gram1 : Tree 12 := .split 3 0x715451b9b574 1 11 (-9773852329923) box8410_1_gram2 box8410_1_gram3
private theorem box8410_1_gram1_checked : box8410_1_gram1.checkToFrom row8410Orientation.signs (fun _ => false) box8410_1_gram0_left = true :=
  Tree.checkToFrom_split_eq box8410_1_gram1_run box8410_1_gram1_left_eq box8410_1_gram1_right_eq box8410_1_gram2_checked box8410_1_gram3_checked

private def box8410_1_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8410_1_gram0_right.bind (run row8410Orientation.signs 1 0xa265))).map Grid.toRows)
private def box8410_1_gram6_run0 : Option (Grid 12) := box8410_1_gram6_run0Rows.map Grid.ofRows
private theorem box8410_1_gram6_run0_eq : (box8410_1_gram0_right.bind (run row8410Orientation.signs 1 0xa265)) = box8410_1_gram6_run0 := by decide +kernel

private theorem box8410_1_gram6_run : box8410_1_gram0_right.bind (run row8410Orientation.signs 1 0xa265) = box8410_1_gram6_run0 :=
  box8410_1_gram6_run0_eq

private def box8410_1_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8410Orientation.signs box8410_1_gram6_run0 0 0 1 11 (133049789804897) false).map Grid.toRows)
private def box8410_1_gram6_left : Option (Grid 12) := box8410_1_gram6_leftRows.map Grid.ofRows
private theorem box8410_1_gram6_left_eq : splitChild? row8410Orientation.signs box8410_1_gram6_run0 0 0 1 11 (133049789804897) false = box8410_1_gram6_left := by decide +kernel

private def box8410_1_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8410Orientation.signs box8410_1_gram6_run0 0 0 1 11 (133049789804897) true).map Grid.toRows)
private def box8410_1_gram6_right : Option (Grid 12) := box8410_1_gram6_rightRows.map Grid.ofRows
private theorem box8410_1_gram6_right_eq : splitChild? row8410Orientation.signs box8410_1_gram6_run0 0 0 1 11 (133049789804897) true = box8410_1_gram6_right := by decide +kernel

private def box8410_1_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8410_1_gram6_left.bind (run row8410Orientation.signs 16 0x321032a532a4215442a3a243a4325341324021404320421040755074703171b9))).map Grid.toRows)
private def box8410_1_gram7_run0 : Option (Grid 12) := box8410_1_gram7_run0Rows.map Grid.ofRows
private theorem box8410_1_gram7_run0_eq : (box8410_1_gram6_left.bind (run row8410Orientation.signs 16 0x321032a532a4215442a3a243a4325341324021404320421040755074703171b9)) = box8410_1_gram7_run0 := by decide +kernel

private theorem box8410_1_gram7_run : box8410_1_gram6_left.bind (run row8410Orientation.signs 16 0x321032a532a4215442a3a243a4325341324021404320421040755074703171b9) = box8410_1_gram7_run0 :=
  box8410_1_gram7_run0_eq

def box8410_1_gram7 : Tree 12 := .close 16 0x321032a532a4215442a3a243a4325341324021404320421040755074703171b9
private theorem box8410_1_gram7_checked : box8410_1_gram7.checkToFrom row8410Orientation.signs (fun _ => false) box8410_1_gram6_left = true :=
  Tree.checkToFrom_close_eq box8410_1_gram7_run (by decide +kernel)

private def box8410_1_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8410_1_gram6_right.bind (run row8410Orientation.signs 3 0x93baa1b9b341))).map Grid.toRows)
private def box8410_1_gram8_run0 : Option (Grid 12) := box8410_1_gram8_run0Rows.map Grid.ofRows
private theorem box8410_1_gram8_run0_eq : (box8410_1_gram6_right.bind (run row8410Orientation.signs 3 0x93baa1b9b341)) = box8410_1_gram8_run0 := by decide +kernel

private theorem box8410_1_gram8_run : box8410_1_gram6_right.bind (run row8410Orientation.signs 3 0x93baa1b9b341) = box8410_1_gram8_run0 :=
  box8410_1_gram8_run0_eq

private def box8410_1_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8410Orientation.signs box8410_1_gram8_run0 0 0 4 11 (81747887725448) false).map Grid.toRows)
private def box8410_1_gram8_left : Option (Grid 12) := box8410_1_gram8_leftRows.map Grid.ofRows
private theorem box8410_1_gram8_left_eq : splitChild? row8410Orientation.signs box8410_1_gram8_run0 0 0 4 11 (81747887725448) false = box8410_1_gram8_left := by decide +kernel

private def box8410_1_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8410Orientation.signs box8410_1_gram8_run0 0 0 4 11 (81747887725448) true).map Grid.toRows)
private def box8410_1_gram8_right : Option (Grid 12) := box8410_1_gram8_rightRows.map Grid.ofRows
private theorem box8410_1_gram8_right_eq : splitChild? row8410Orientation.signs box8410_1_gram8_run0 0 0 4 11 (81747887725448) true = box8410_1_gram8_right := by decide +kernel

private def box8410_1_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8410_1_gram8_left.bind (run row8410Orientation.signs 6 0xb43143a9a4b793b7b174b341))).map Grid.toRows)
private def box8410_1_gram9_run0 : Option (Grid 12) := box8410_1_gram9_run0Rows.map Grid.ofRows
private theorem box8410_1_gram9_run0_eq : (box8410_1_gram8_left.bind (run row8410Orientation.signs 6 0xb43143a9a4b793b7b174b341)) = box8410_1_gram9_run0 := by decide +kernel

private theorem box8410_1_gram9_run : box8410_1_gram8_left.bind (run row8410Orientation.signs 6 0xb43143a9a4b793b7b174b341) = box8410_1_gram9_run0 :=
  box8410_1_gram9_run0_eq

def box8410_1_gram9 : Tree 12 := .close 6 0xb43143a9a4b793b7b174b341
private theorem box8410_1_gram9_checked : box8410_1_gram9.checkToFrom row8410Orientation.signs (fun _ => false) box8410_1_gram8_left = true :=
  Tree.checkToFrom_close_eq box8410_1_gram9_run (by decide +kernel)

private def box8410_1_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8410_1_gram8_right.bind (run row8410Orientation.signs 28 0x21a3a25332412130532032a450744371703171a9a1b742a5a265659471547143437142a9518795a47154a4b964b981b7518787b587b4b574))).map Grid.toRows)
private def box8410_1_gram10_run0 : Option (Grid 12) := box8410_1_gram10_run0Rows.map Grid.ofRows
private theorem box8410_1_gram10_run0_eq : (box8410_1_gram8_right.bind (run row8410Orientation.signs 28 0x21a3a25332412130532032a450744371703171a9a1b742a5a265659471547143437142a9518795a47154a4b964b981b7518787b587b4b574)) = box8410_1_gram10_run0 := by decide +kernel

private theorem box8410_1_gram10_run : box8410_1_gram8_right.bind (run row8410Orientation.signs 28 0x21a3a25332412130532032a450744371703171a9a1b742a5a265659471547143437142a9518795a47154a4b964b981b7518787b587b4b574) = box8410_1_gram10_run0 :=
  box8410_1_gram10_run0_eq

def box8410_1_gram10 : Tree 12 := .close 28 0x21a3a25332412130532032a450744371703171a9a1b742a5a265659471547143437142a9518795a47154a4b964b981b7518787b587b4b574
private theorem box8410_1_gram10_checked : box8410_1_gram10.checkToFrom row8410Orientation.signs (fun _ => false) box8410_1_gram8_right = true :=
  Tree.checkToFrom_close_eq box8410_1_gram10_run (by decide +kernel)

def box8410_1_gram8 : Tree 12 := .split 3 0x93baa1b9b341 4 11 (81747887725448) box8410_1_gram9 box8410_1_gram10
private theorem box8410_1_gram8_checked : box8410_1_gram8.checkToFrom row8410Orientation.signs (fun _ => false) box8410_1_gram6_right = true :=
  Tree.checkToFrom_split_eq box8410_1_gram8_run box8410_1_gram8_left_eq box8410_1_gram8_right_eq box8410_1_gram9_checked box8410_1_gram10_checked

def box8410_1_gram6 : Tree 12 := .split 1 0xa265 1 11 (133049789804897) box8410_1_gram7 box8410_1_gram8
private theorem box8410_1_gram6_checked : box8410_1_gram6.checkToFrom row8410Orientation.signs (fun _ => false) box8410_1_gram0_right = true :=
  Tree.checkToFrom_split_eq box8410_1_gram6_run box8410_1_gram6_left_eq box8410_1_gram6_right_eq box8410_1_gram7_checked box8410_1_gram8_checked

def box8410_1_gram0 : Tree 12 := .split 16 0xb47571434371403121303210a4b953a7a475b194957471436582437121303210 1 11 (61572824657415) box8410_1_gram1 box8410_1_gram6
private theorem box8410_1_gram0_checked : box8410_1_gram0.checkToFrom row8410Orientation.signs (fun _ => false) box8410_1_start = true :=
  Tree.checkToFrom_split_eq box8410_1_gram0_run box8410_1_gram0_left_eq box8410_1_gram0_right_eq box8410_1_gram1_checked box8410_1_gram6_checked

def box8410_1 : CoherenceTree 12 := .box box8410_1_gram0

theorem box8410_1_checked : box8410_1.withAngles row8410Pattern row8410Orientation.signs row8410Cuts
    (fun _ _ => false) (204157319045446, 204526754952379) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row8410Pattern) (s := row8410Orientation.signs) (cuts := row8410Cuts)
    (finish := (fun _ _ => false)) (b := (204157319045446, 204526754952379)) (t := box8410_1_gram0)
    box8410_1_start_eq box8410_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
