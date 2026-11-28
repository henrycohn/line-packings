module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27477Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27477Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27477 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27477_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27477Pattern row27477Cuts (206373934487043, 206743370393976)))).map Grid.toRows)
private def box27477_7_start : Option (Grid 12) := box27477_7_startRows.map Grid.ofRows
private theorem box27477_7_start_eq : (some (angleStart row27477Pattern row27477Cuts (206373934487043, 206743370393976))) = box27477_7_start := by decide +kernel

private def box27477_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_7_start.bind (run row27477Orientation.signs 9 0x602121656521321021656521216565212165))).map Grid.toRows)
private def box27477_7_gram0_run0 : Option (Grid 12) := box27477_7_gram0_run0Rows.map Grid.ofRows
private theorem box27477_7_gram0_run0_eq : (box27477_7_start.bind (run row27477Orientation.signs 9 0x602121656521321021656521216565212165)) = box27477_7_gram0_run0 := by decide +kernel

private theorem box27477_7_gram0_run : box27477_7_start.bind (run row27477Orientation.signs 9 0x602121656521321021656521216565212165) = box27477_7_gram0_run0 :=
  box27477_7_gram0_run0_eq

private def box27477_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_7_gram0_run0 0 0 1 7 (-116139792878994) false).map Grid.toRows)
private def box27477_7_gram0_left : Option (Grid 12) := box27477_7_gram0_leftRows.map Grid.ofRows
private theorem box27477_7_gram0_left_eq : splitChild? row27477Orientation.signs box27477_7_gram0_run0 0 0 1 7 (-116139792878994) false = box27477_7_gram0_left := by decide +kernel

private def box27477_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_7_gram0_run0 0 0 1 7 (-116139792878994) true).map Grid.toRows)
private def box27477_7_gram0_right : Option (Grid 12) := box27477_7_gram0_rightRows.map Grid.ofRows
private theorem box27477_7_gram0_right_eq : splitChild? row27477Orientation.signs box27477_7_gram0_run0 0 0 1 7 (-116139792878994) true = box27477_7_gram0_right := by decide +kernel

private def box27477_7_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_7_gram0_left.bind (run row27477Orientation.signs 4 0x9173735170417621))).map Grid.toRows)
private def box27477_7_gram1_run0 : Option (Grid 12) := box27477_7_gram1_run0Rows.map Grid.ofRows
private theorem box27477_7_gram1_run0_eq : (box27477_7_gram0_left.bind (run row27477Orientation.signs 4 0x9173735170417621)) = box27477_7_gram1_run0 := by decide +kernel

private theorem box27477_7_gram1_run : box27477_7_gram0_left.bind (run row27477Orientation.signs 4 0x9173735170417621) = box27477_7_gram1_run0 :=
  box27477_7_gram1_run0_eq

private def box27477_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_7_gram1_run0 0 0 0 7 (79814283701512) false).map Grid.toRows)
private def box27477_7_gram1_left : Option (Grid 12) := box27477_7_gram1_leftRows.map Grid.ofRows
private theorem box27477_7_gram1_left_eq : splitChild? row27477Orientation.signs box27477_7_gram1_run0 0 0 0 7 (79814283701512) false = box27477_7_gram1_left := by decide +kernel

private def box27477_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_7_gram1_run0 0 0 0 7 (79814283701512) true).map Grid.toRows)
private def box27477_7_gram1_right : Option (Grid 12) := box27477_7_gram1_rightRows.map Grid.ofRows
private theorem box27477_7_gram1_right_eq : splitChild? row27477Orientation.signs box27477_7_gram1_run0 0 0 0 7 (79814283701512) true = box27477_7_gram1_right := by decide +kernel

private def box27477_7_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_7_gram1_left.bind (run row27477Orientation.signs 4 0x3210502154717130))).map Grid.toRows)
private def box27477_7_gram2_run0 : Option (Grid 12) := box27477_7_gram2_run0Rows.map Grid.ofRows
private theorem box27477_7_gram2_run0_eq : (box27477_7_gram1_left.bind (run row27477Orientation.signs 4 0x3210502154717130)) = box27477_7_gram2_run0 := by decide +kernel

private theorem box27477_7_gram2_run : box27477_7_gram1_left.bind (run row27477Orientation.signs 4 0x3210502154717130) = box27477_7_gram2_run0 :=
  box27477_7_gram2_run0_eq

private def box27477_7_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_7_gram2_run0 0 0 0 7 (50480442587146) false).map Grid.toRows)
private def box27477_7_gram2_left : Option (Grid 12) := box27477_7_gram2_leftRows.map Grid.ofRows
private theorem box27477_7_gram2_left_eq : splitChild? row27477Orientation.signs box27477_7_gram2_run0 0 0 0 7 (50480442587146) false = box27477_7_gram2_left := by decide +kernel

private def box27477_7_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_7_gram2_run0 0 0 0 7 (50480442587146) true).map Grid.toRows)
private def box27477_7_gram2_right : Option (Grid 12) := box27477_7_gram2_rightRows.map Grid.ofRows
private theorem box27477_7_gram2_right_eq : splitChild? row27477Orientation.signs box27477_7_gram2_run0 0 0 0 7 (50480442587146) true = box27477_7_gram2_right := by decide +kernel

private def box27477_7_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_7_gram2_left.bind (run row27477Orientation.signs 32 0x916363729162913261323210639792659764769392735273965391527632632153219570735097402130321063959573927352739073965376539253652163215321502196709570213073206320321060215021954021309573507354719541547092703270974071307320))).map Grid.toRows)
private def box27477_7_gram3_run0 : Option (Grid 12) := box27477_7_gram3_run0Rows.map Grid.ofRows
private theorem box27477_7_gram3_run0_eq : (box27477_7_gram2_left.bind (run row27477Orientation.signs 32 0x916363729162913261323210639792659764769392735273965391527632632153219570735097402130321063959573927352739073965376539253652163215321502196709570213073206320321060215021954021309573507354719541547092703270974071307320)) = box27477_7_gram3_run0 := by decide +kernel

private def box27477_7_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_7_gram3_run0.bind (run row27477Orientation.signs 22 0x9163637291629132613232106397926597647693927352739653915276326321532195707350974021303210))).map Grid.toRows)
private def box27477_7_gram3_run32 : Option (Grid 12) := box27477_7_gram3_run32Rows.map Grid.ofRows
private theorem box27477_7_gram3_run32_eq : (box27477_7_gram3_run0.bind (run row27477Orientation.signs 22 0x9163637291629132613232106397926597647693927352739653915276326321532195707350974021303210)) = box27477_7_gram3_run32 := by decide +kernel

private theorem box27477_7_gram3_run : box27477_7_gram2_left.bind (run row27477Orientation.signs 54 0x916363729162913261323210639792659764769392735273965391527632632153219570735097402130321063959573927352739073965376539253652163215321502196709570213073206320321060215021954021309573507354719541547092703270974071307320) = box27477_7_gram3_run32 :=
  run_from_eq row27477Orientation.signs 32 22 0x916363729162913261323210639792659764769392735273965391527632632153219570735097402130321063959573927352739073965376539253652163215321502196709570213073206320321060215021954021309573507354719541547092703270974071307320 box27477_7_gram3_run0_eq (box27477_7_gram3_run32_eq)

def box27477_7_gram3 : Tree 12 := .close 54 0x916363729162913261323210639792659764769392735273965391527632632153219570735097402130321063959573927352739073965376539253652163215321502196709570213073206320321060215021954021309573507354719541547092703270974071307320
private theorem box27477_7_gram3_checked : box27477_7_gram3.checkToFrom row27477Orientation.signs (fun _ => false) box27477_7_gram2_left = true :=
  Tree.checkToFrom_close_eq box27477_7_gram3_run (by decide +kernel)

private def box27477_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_7_gram2_right.bind (run row27477Orientation.signs 12 0x502196707620321060949670213095736072954132707310))).map Grid.toRows)
private def box27477_7_gram4_run0 : Option (Grid 12) := box27477_7_gram4_run0Rows.map Grid.ofRows
private theorem box27477_7_gram4_run0_eq : (box27477_7_gram2_right.bind (run row27477Orientation.signs 12 0x502196707620321060949670213095736072954132707310)) = box27477_7_gram4_run0 := by decide +kernel

private theorem box27477_7_gram4_run : box27477_7_gram2_right.bind (run row27477Orientation.signs 12 0x502196707620321060949670213095736072954132707310) = box27477_7_gram4_run0 :=
  box27477_7_gram4_run0_eq

private def box27477_7_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_7_gram4_run0 0 0 1 7 (-133431266923147) false).map Grid.toRows)
private def box27477_7_gram4_left : Option (Grid 12) := box27477_7_gram4_leftRows.map Grid.ofRows
private theorem box27477_7_gram4_left_eq : splitChild? row27477Orientation.signs box27477_7_gram4_run0 0 0 1 7 (-133431266923147) false = box27477_7_gram4_left := by decide +kernel

private def box27477_7_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_7_gram4_run0 0 0 1 7 (-133431266923147) true).map Grid.toRows)
private def box27477_7_gram4_right : Option (Grid 12) := box27477_7_gram4_rightRows.map Grid.ofRows
private theorem box27477_7_gram4_right_eq : splitChild? row27477Orientation.signs box27477_7_gram4_run0 0 0 1 7 (-133431266923147) true = box27477_7_gram4_right := by decide +kernel

private def box27477_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_7_gram4_left.bind (run row27477Orientation.signs 13 0x7096907360727062769096707620609497649073607276217310))).map Grid.toRows)
private def box27477_7_gram5_run0 : Option (Grid 12) := box27477_7_gram5_run0Rows.map Grid.ofRows
private theorem box27477_7_gram5_run0_eq : (box27477_7_gram4_left.bind (run row27477Orientation.signs 13 0x7096907360727062769096707620609497649073607276217310)) = box27477_7_gram5_run0 := by decide +kernel

private theorem box27477_7_gram5_run : box27477_7_gram4_left.bind (run row27477Orientation.signs 13 0x7096907360727062769096707620609497649073607276217310) = box27477_7_gram5_run0 :=
  box27477_7_gram5_run0_eq

def box27477_7_gram5 : Tree 12 := .close 13 0x7096907360727062769096707620609497649073607276217310
private theorem box27477_7_gram5_checked : box27477_7_gram5.checkToFrom row27477Orientation.signs (fun _ => false) box27477_7_gram4_left = true :=
  Tree.checkToFrom_close_eq box27477_7_gram5_run (by decide +kernel)

private def box27477_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_7_gram4_right.bind (run row27477Orientation.signs 10 0x6094925353414350954050619264426554714371))).map Grid.toRows)
private def box27477_7_gram6_run0 : Option (Grid 12) := box27477_7_gram6_run0Rows.map Grid.ofRows
private theorem box27477_7_gram6_run0_eq : (box27477_7_gram4_right.bind (run row27477Orientation.signs 10 0x6094925353414350954050619264426554714371)) = box27477_7_gram6_run0 := by decide +kernel

private theorem box27477_7_gram6_run : box27477_7_gram4_right.bind (run row27477Orientation.signs 10 0x6094925353414350954050619264426554714371) = box27477_7_gram6_run0 :=
  box27477_7_gram6_run0_eq

private def box27477_7_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_7_gram6_run0 0 0 0 7 (65147363144329) false).map Grid.toRows)
private def box27477_7_gram6_left : Option (Grid 12) := box27477_7_gram6_leftRows.map Grid.ofRows
private theorem box27477_7_gram6_left_eq : splitChild? row27477Orientation.signs box27477_7_gram6_run0 0 0 0 7 (65147363144329) false = box27477_7_gram6_left := by decide +kernel

private def box27477_7_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_7_gram6_run0 0 0 0 7 (65147363144329) true).map Grid.toRows)
private def box27477_7_gram6_right : Option (Grid 12) := box27477_7_gram6_rightRows.map Grid.ofRows
private theorem box27477_7_gram6_right_eq : splitChild? row27477Orientation.signs box27477_7_gram6_run0 0 0 0 7 (65147363144329) true = box27477_7_gram6_right := by decide +kernel

private def box27477_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_7_gram6_left.bind (run row27477Orientation.signs 32 0x31929132923191302130321091769175617492649072953242515321927042702130762032106094976492644251403196704270435097645073427160215021213061749670327076207310))).map Grid.toRows)
private def box27477_7_gram7_run0 : Option (Grid 12) := box27477_7_gram7_run0Rows.map Grid.ofRows
private theorem box27477_7_gram7_run0_eq : (box27477_7_gram6_left.bind (run row27477Orientation.signs 32 0x31929132923191302130321091769175617492649072953242515321927042702130762032106094976492644251403196704270435097645073427160215021213061749670327076207310)) = box27477_7_gram7_run0 := by decide +kernel

private def box27477_7_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_7_gram7_run0.bind (run row27477Orientation.signs 6 0x319291329231913021303210))).map Grid.toRows)
private def box27477_7_gram7_run32 : Option (Grid 12) := box27477_7_gram7_run32Rows.map Grid.ofRows
private theorem box27477_7_gram7_run32_eq : (box27477_7_gram7_run0.bind (run row27477Orientation.signs 6 0x319291329231913021303210)) = box27477_7_gram7_run32 := by decide +kernel

private theorem box27477_7_gram7_run : box27477_7_gram6_left.bind (run row27477Orientation.signs 38 0x31929132923191302130321091769175617492649072953242515321927042702130762032106094976492644251403196704270435097645073427160215021213061749670327076207310) = box27477_7_gram7_run32 :=
  run_from_eq row27477Orientation.signs 32 6 0x31929132923191302130321091769175617492649072953242515321927042702130762032106094976492644251403196704270435097645073427160215021213061749670327076207310 box27477_7_gram7_run0_eq (box27477_7_gram7_run32_eq)

def box27477_7_gram7 : Tree 12 := .close 38 0x31929132923191302130321091769175617492649072953242515321927042702130762032106094976492644251403196704270435097645073427160215021213061749670327076207310
private theorem box27477_7_gram7_checked : box27477_7_gram7.checkToFrom row27477Orientation.signs (fun _ => false) box27477_7_gram6_left = true :=
  Tree.checkToFrom_close_eq box27477_7_gram7_run (by decide +kernel)

private def box27477_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_7_gram6_right.bind (run row27477Orientation.signs 8 0x70969764907360729670764076207310))).map Grid.toRows)
private def box27477_7_gram8_run0 : Option (Grid 12) := box27477_7_gram8_run0Rows.map Grid.ofRows
private theorem box27477_7_gram8_run0_eq : (box27477_7_gram6_right.bind (run row27477Orientation.signs 8 0x70969764907360729670764076207310)) = box27477_7_gram8_run0 := by decide +kernel

private theorem box27477_7_gram8_run : box27477_7_gram6_right.bind (run row27477Orientation.signs 8 0x70969764907360729670764076207310) = box27477_7_gram8_run0 :=
  box27477_7_gram8_run0_eq

def box27477_7_gram8 : Tree 12 := .close 8 0x70969764907360729670764076207310
private theorem box27477_7_gram8_checked : box27477_7_gram8.checkToFrom row27477Orientation.signs (fun _ => false) box27477_7_gram6_right = true :=
  Tree.checkToFrom_close_eq box27477_7_gram8_run (by decide +kernel)

def box27477_7_gram6 : Tree 12 := .split 10 0x6094925353414350954050619264426554714371 0 7 (65147363144329) box27477_7_gram7 box27477_7_gram8
private theorem box27477_7_gram6_checked : box27477_7_gram6.checkToFrom row27477Orientation.signs (fun _ => false) box27477_7_gram4_right = true :=
  Tree.checkToFrom_split_eq box27477_7_gram6_run box27477_7_gram6_left_eq box27477_7_gram6_right_eq box27477_7_gram7_checked box27477_7_gram8_checked

def box27477_7_gram4 : Tree 12 := .split 12 0x502196707620321060949670213095736072954132707310 1 7 (-133431266923147) box27477_7_gram5 box27477_7_gram6
private theorem box27477_7_gram4_checked : box27477_7_gram4.checkToFrom row27477Orientation.signs (fun _ => false) box27477_7_gram2_right = true :=
  Tree.checkToFrom_split_eq box27477_7_gram4_run box27477_7_gram4_left_eq box27477_7_gram4_right_eq box27477_7_gram5_checked box27477_7_gram6_checked

def box27477_7_gram2 : Tree 12 := .split 4 0x3210502154717130 0 7 (50480442587146) box27477_7_gram3 box27477_7_gram4
private theorem box27477_7_gram2_checked : box27477_7_gram2.checkToFrom row27477Orientation.signs (fun _ => false) box27477_7_gram1_left = true :=
  Tree.checkToFrom_split_eq box27477_7_gram2_run box27477_7_gram2_left_eq box27477_7_gram2_right_eq box27477_7_gram3_checked box27477_7_gram4_checked

private def box27477_7_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_7_gram1_right.bind (run row27477Orientation.signs 13 0x9064607276909650954060725471507195417031547071307310))).map Grid.toRows)
private def box27477_7_gram9_run0 : Option (Grid 12) := box27477_7_gram9_run0Rows.map Grid.ofRows
private theorem box27477_7_gram9_run0_eq : (box27477_7_gram1_right.bind (run row27477Orientation.signs 13 0x9064607276909650954060725471507195417031547071307310)) = box27477_7_gram9_run0 := by decide +kernel

private theorem box27477_7_gram9_run : box27477_7_gram1_right.bind (run row27477Orientation.signs 13 0x9064607276909650954060725471507195417031547071307310) = box27477_7_gram9_run0 :=
  box27477_7_gram9_run0_eq

def box27477_7_gram9 : Tree 12 := .close 13 0x9064607276909650954060725471507195417031547071307310
private theorem box27477_7_gram9_checked : box27477_7_gram9.checkToFrom row27477Orientation.signs (fun _ => false) box27477_7_gram1_right = true :=
  Tree.checkToFrom_close_eq box27477_7_gram9_run (by decide +kernel)

def box27477_7_gram1 : Tree 12 := .split 4 0x9173735170417621 0 7 (79814283701512) box27477_7_gram2 box27477_7_gram9
private theorem box27477_7_gram1_checked : box27477_7_gram1.checkToFrom row27477Orientation.signs (fun _ => false) box27477_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box27477_7_gram1_run box27477_7_gram1_left_eq box27477_7_gram1_right_eq box27477_7_gram2_checked box27477_7_gram9_checked

private def box27477_7_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_7_gram0_right.bind (run row27477Orientation.signs 3 0x609496717651))).map Grid.toRows)
private def box27477_7_gram10_run0 : Option (Grid 12) := box27477_7_gram10_run0Rows.map Grid.ofRows
private theorem box27477_7_gram10_run0_eq : (box27477_7_gram0_right.bind (run row27477Orientation.signs 3 0x609496717651)) = box27477_7_gram10_run0 := by decide +kernel

private theorem box27477_7_gram10_run : box27477_7_gram0_right.bind (run row27477Orientation.signs 3 0x609496717651) = box27477_7_gram10_run0 :=
  box27477_7_gram10_run0_eq

private def box27477_7_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_7_gram10_run0 0 0 0 7 (87277197066580) false).map Grid.toRows)
private def box27477_7_gram10_left : Option (Grid 12) := box27477_7_gram10_leftRows.map Grid.ofRows
private theorem box27477_7_gram10_left_eq : splitChild? row27477Orientation.signs box27477_7_gram10_run0 0 0 0 7 (87277197066580) false = box27477_7_gram10_left := by decide +kernel

private def box27477_7_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_7_gram10_run0 0 0 0 7 (87277197066580) true).map Grid.toRows)
private def box27477_7_gram10_right : Option (Grid 12) := box27477_7_gram10_rightRows.map Grid.ofRows
private theorem box27477_7_gram10_right_eq : splitChild? row27477Orientation.signs box27477_7_gram10_run0 0 0 0 7 (87277197066580) true = box27477_7_gram10_right := by decide +kernel

private theorem box27477_7_gram11_run : box27477_7_gram10_left.bind (run row27477Orientation.signs 0 0x0) = box27477_7_gram10_left :=
  run_from_zero row27477Orientation.signs 0 box27477_7_gram10_left

private def box27477_7_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_7_gram10_left 0 0 1 7 (-71596719487636) false).map Grid.toRows)
private def box27477_7_gram11_left : Option (Grid 12) := box27477_7_gram11_leftRows.map Grid.ofRows
private theorem box27477_7_gram11_left_eq : splitChild? row27477Orientation.signs box27477_7_gram10_left 0 0 1 7 (-71596719487636) false = box27477_7_gram11_left := by decide +kernel

private def box27477_7_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_7_gram10_left 0 0 1 7 (-71596719487636) true).map Grid.toRows)
private def box27477_7_gram11_right : Option (Grid 12) := box27477_7_gram11_rightRows.map Grid.ofRows
private theorem box27477_7_gram11_right_eq : splitChild? row27477Orientation.signs box27477_7_gram10_left 0 0 1 7 (-71596719487636) true = box27477_7_gram11_right := by decide +kernel

private def box27477_7_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_7_gram11_left.bind (run row27477Orientation.signs 3 0x609496707641))).map Grid.toRows)
private def box27477_7_gram12_run0 : Option (Grid 12) := box27477_7_gram12_run0Rows.map Grid.ofRows
private theorem box27477_7_gram12_run0_eq : (box27477_7_gram11_left.bind (run row27477Orientation.signs 3 0x609496707641)) = box27477_7_gram12_run0 := by decide +kernel

private theorem box27477_7_gram12_run : box27477_7_gram11_left.bind (run row27477Orientation.signs 3 0x609496707641) = box27477_7_gram12_run0 :=
  box27477_7_gram12_run0_eq

private def box27477_7_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_7_gram12_run0 0 0 0 7 (54211899269680) false).map Grid.toRows)
private def box27477_7_gram12_left : Option (Grid 12) := box27477_7_gram12_leftRows.map Grid.ofRows
private theorem box27477_7_gram12_left_eq : splitChild? row27477Orientation.signs box27477_7_gram12_run0 0 0 0 7 (54211899269680) false = box27477_7_gram12_left := by decide +kernel

private def box27477_7_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_7_gram12_run0 0 0 0 7 (54211899269680) true).map Grid.toRows)
private def box27477_7_gram12_right : Option (Grid 12) := box27477_7_gram12_rightRows.map Grid.ofRows
private theorem box27477_7_gram12_right_eq : splitChild? row27477Orientation.signs box27477_7_gram12_run0 0 0 0 7 (54211899269680) true = box27477_7_gram12_right := by decide +kernel

private def box27477_7_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_7_gram12_left.bind (run row27477Orientation.signs 6 0x307173203210213032707310))).map Grid.toRows)
private def box27477_7_gram13_run0 : Option (Grid 12) := box27477_7_gram13_run0Rows.map Grid.ofRows
private theorem box27477_7_gram13_run0_eq : (box27477_7_gram12_left.bind (run row27477Orientation.signs 6 0x307173203210213032707310)) = box27477_7_gram13_run0 := by decide +kernel

private theorem box27477_7_gram13_run : box27477_7_gram12_left.bind (run row27477Orientation.signs 6 0x307173203210213032707310) = box27477_7_gram13_run0 :=
  box27477_7_gram13_run0_eq

def box27477_7_gram13 : Tree 12 := .close 6 0x307173203210213032707310
private theorem box27477_7_gram13_checked : box27477_7_gram13.checkToFrom row27477Orientation.signs (fun _ => false) box27477_7_gram12_left = true :=
  Tree.checkToFrom_close_eq box27477_7_gram13_run (by decide +kernel)

private def box27477_7_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_7_gram12_right.bind (run row27477Orientation.signs 8 0x61749670762060727640609496707640))).map Grid.toRows)
private def box27477_7_gram14_run0 : Option (Grid 12) := box27477_7_gram14_run0Rows.map Grid.ofRows
private theorem box27477_7_gram14_run0_eq : (box27477_7_gram12_right.bind (run row27477Orientation.signs 8 0x61749670762060727640609496707640)) = box27477_7_gram14_run0 := by decide +kernel

private theorem box27477_7_gram14_run : box27477_7_gram12_right.bind (run row27477Orientation.signs 8 0x61749670762060727640609496707640) = box27477_7_gram14_run0 :=
  box27477_7_gram14_run0_eq

private def box27477_7_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_7_gram14_run0 0 0 1 7 (-93868256183315) false).map Grid.toRows)
private def box27477_7_gram14_left : Option (Grid 12) := box27477_7_gram14_leftRows.map Grid.ofRows
private theorem box27477_7_gram14_left_eq : splitChild? row27477Orientation.signs box27477_7_gram14_run0 0 0 1 7 (-93868256183315) false = box27477_7_gram14_left := by decide +kernel

private def box27477_7_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_7_gram14_run0 0 0 1 7 (-93868256183315) true).map Grid.toRows)
private def box27477_7_gram14_right : Option (Grid 12) := box27477_7_gram14_rightRows.map Grid.ofRows
private theorem box27477_7_gram14_right_eq : splitChild? row27477Orientation.signs box27477_7_gram14_run0 0 0 1 7 (-93868256183315) true = box27477_7_gram14_right := by decide +kernel

private def box27477_7_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_7_gram14_left.bind (run row27477Orientation.signs 2 0x42655471))).map Grid.toRows)
private def box27477_7_gram15_run0 : Option (Grid 12) := box27477_7_gram15_run0Rows.map Grid.ofRows
private theorem box27477_7_gram15_run0_eq : (box27477_7_gram14_left.bind (run row27477Orientation.signs 2 0x42655471)) = box27477_7_gram15_run0 := by decide +kernel

private theorem box27477_7_gram15_run : box27477_7_gram14_left.bind (run row27477Orientation.signs 2 0x42655471) = box27477_7_gram15_run0 :=
  box27477_7_gram15_run0_eq

private def box27477_7_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_7_gram15_run0 0 0 0 7 (70744548168130) false).map Grid.toRows)
private def box27477_7_gram15_left : Option (Grid 12) := box27477_7_gram15_leftRows.map Grid.ofRows
private theorem box27477_7_gram15_left_eq : splitChild? row27477Orientation.signs box27477_7_gram15_run0 0 0 0 7 (70744548168130) false = box27477_7_gram15_left := by decide +kernel

private def box27477_7_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_7_gram15_run0 0 0 0 7 (70744548168130) true).map Grid.toRows)
private def box27477_7_gram15_right : Option (Grid 12) := box27477_7_gram15_rightRows.map Grid.ofRows
private theorem box27477_7_gram15_right_eq : splitChild? row27477Orientation.signs box27477_7_gram15_run0 0 0 0 7 (70744548168130) true = box27477_7_gram15_right := by decide +kernel

private def box27477_7_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_7_gram15_left.bind (run row27477Orientation.signs 32 0x60546593953295416321612053103210529763956394609491649532527140519541502192704350954021305310321091766174976492645071506195415021967042702170764021307620609461744071327076207310))).map Grid.toRows)
private def box27477_7_gram16_run0 : Option (Grid 12) := box27477_7_gram16_run0Rows.map Grid.ofRows
private theorem box27477_7_gram16_run0_eq : (box27477_7_gram15_left.bind (run row27477Orientation.signs 32 0x60546593953295416321612053103210529763956394609491649532527140519541502192704350954021305310321091766174976492645071506195415021967042702170764021307620609461744071327076207310)) = box27477_7_gram16_run0 := by decide +kernel

private def box27477_7_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_7_gram16_run0.bind (run row27477Orientation.signs 12 0x605465939532954163216120531032105297639563946094))).map Grid.toRows)
private def box27477_7_gram16_run32 : Option (Grid 12) := box27477_7_gram16_run32Rows.map Grid.ofRows
private theorem box27477_7_gram16_run32_eq : (box27477_7_gram16_run0.bind (run row27477Orientation.signs 12 0x605465939532954163216120531032105297639563946094)) = box27477_7_gram16_run32 := by decide +kernel

private theorem box27477_7_gram16_run : box27477_7_gram15_left.bind (run row27477Orientation.signs 44 0x60546593953295416321612053103210529763956394609491649532527140519541502192704350954021305310321091766174976492645071506195415021967042702170764021307620609461744071327076207310) = box27477_7_gram16_run32 :=
  run_from_eq row27477Orientation.signs 32 12 0x60546593953295416321612053103210529763956394609491649532527140519541502192704350954021305310321091766174976492645071506195415021967042702170764021307620609461744071327076207310 box27477_7_gram16_run0_eq (box27477_7_gram16_run32_eq)

def box27477_7_gram16 : Tree 12 := .close 44 0x60546593953295416321612053103210529763956394609491649532527140519541502192704350954021305310321091766174976492645071506195415021967042702170764021307620609461744071327076207310
private theorem box27477_7_gram16_checked : box27477_7_gram16.checkToFrom row27477Orientation.signs (fun _ => false) box27477_7_gram15_left = true :=
  Tree.checkToFrom_close_eq box27477_7_gram16_run (by decide +kernel)

private def box27477_7_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_7_gram15_right.bind (run row27477Orientation.signs 5 0x70966072967076407620))).map Grid.toRows)
private def box27477_7_gram17_run0 : Option (Grid 12) := box27477_7_gram17_run0Rows.map Grid.ofRows
private theorem box27477_7_gram17_run0_eq : (box27477_7_gram15_right.bind (run row27477Orientation.signs 5 0x70966072967076407620)) = box27477_7_gram17_run0 := by decide +kernel

private theorem box27477_7_gram17_run : box27477_7_gram15_right.bind (run row27477Orientation.signs 5 0x70966072967076407620) = box27477_7_gram17_run0 :=
  box27477_7_gram17_run0_eq

def box27477_7_gram17 : Tree 12 := .close 5 0x70966072967076407620
private theorem box27477_7_gram17_checked : box27477_7_gram17.checkToFrom row27477Orientation.signs (fun _ => false) box27477_7_gram15_right = true :=
  Tree.checkToFrom_close_eq box27477_7_gram17_run (by decide +kernel)

def box27477_7_gram15 : Tree 12 := .split 2 0x42655471 0 7 (70744548168130) box27477_7_gram16 box27477_7_gram17
private theorem box27477_7_gram15_checked : box27477_7_gram15.checkToFrom row27477Orientation.signs (fun _ => false) box27477_7_gram14_left = true :=
  Tree.checkToFrom_split_eq box27477_7_gram15_run box27477_7_gram15_left_eq box27477_7_gram15_right_eq box27477_7_gram16_checked box27477_7_gram17_checked

private def box27477_7_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_7_gram14_right.bind (run row27477Orientation.signs 31 0x7641762121306120321032956094405195419231531092649164507154615061502196709170762042652165609465746174976460725471407176517641))).map Grid.toRows)
private def box27477_7_gram18_run0 : Option (Grid 12) := box27477_7_gram18_run0Rows.map Grid.ofRows
private theorem box27477_7_gram18_run0_eq : (box27477_7_gram14_right.bind (run row27477Orientation.signs 31 0x7641762121306120321032956094405195419231531092649164507154615061502196709170762042652165609465746174976460725471407176517641)) = box27477_7_gram18_run0 := by decide +kernel

private theorem box27477_7_gram18_run : box27477_7_gram14_right.bind (run row27477Orientation.signs 31 0x7641762121306120321032956094405195419231531092649164507154615061502196709170762042652165609465746174976460725471407176517641) = box27477_7_gram18_run0 :=
  box27477_7_gram18_run0_eq

def box27477_7_gram18 : Tree 12 := .close 31 0x7641762121306120321032956094405195419231531092649164507154615061502196709170762042652165609465746174976460725471407176517641
private theorem box27477_7_gram18_checked : box27477_7_gram18.checkToFrom row27477Orientation.signs (fun _ => false) box27477_7_gram14_right = true :=
  Tree.checkToFrom_close_eq box27477_7_gram18_run (by decide +kernel)

def box27477_7_gram14 : Tree 12 := .split 8 0x61749670762060727640609496707640 1 7 (-93868256183315) box27477_7_gram15 box27477_7_gram18
private theorem box27477_7_gram14_checked : box27477_7_gram14.checkToFrom row27477Orientation.signs (fun _ => false) box27477_7_gram12_right = true :=
  Tree.checkToFrom_split_eq box27477_7_gram14_run box27477_7_gram14_left_eq box27477_7_gram14_right_eq box27477_7_gram15_checked box27477_7_gram18_checked

def box27477_7_gram12 : Tree 12 := .split 3 0x609496707641 0 7 (54211899269680) box27477_7_gram13 box27477_7_gram14
private theorem box27477_7_gram12_checked : box27477_7_gram12.checkToFrom row27477Orientation.signs (fun _ => false) box27477_7_gram11_left = true :=
  Tree.checkToFrom_split_eq box27477_7_gram12_run box27477_7_gram12_left_eq box27477_7_gram12_right_eq box27477_7_gram13_checked box27477_7_gram14_checked

private def box27477_7_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_7_gram11_right.bind (run row27477Orientation.signs 2 0x60545471))).map Grid.toRows)
private def box27477_7_gram19_run0 : Option (Grid 12) := box27477_7_gram19_run0Rows.map Grid.ofRows
private theorem box27477_7_gram19_run0_eq : (box27477_7_gram11_right.bind (run row27477Orientation.signs 2 0x60545471)) = box27477_7_gram19_run0 := by decide +kernel

private theorem box27477_7_gram19_run : box27477_7_gram11_right.bind (run row27477Orientation.signs 2 0x60545471) = box27477_7_gram19_run0 :=
  box27477_7_gram19_run0_eq

def box27477_7_gram19 : Tree 12 := .close 2 0x60545471
private theorem box27477_7_gram19_checked : box27477_7_gram19.checkToFrom row27477Orientation.signs (fun _ => false) box27477_7_gram11_right = true :=
  Tree.checkToFrom_close_eq box27477_7_gram19_run (by decide +kernel)

def box27477_7_gram11 : Tree 12 := .split 0 0x0 1 7 (-71596719487636) box27477_7_gram12 box27477_7_gram19
private theorem box27477_7_gram11_checked : box27477_7_gram11.checkToFrom row27477Orientation.signs (fun _ => false) box27477_7_gram10_left = true :=
  Tree.checkToFrom_split_eq box27477_7_gram11_run box27477_7_gram11_left_eq box27477_7_gram11_right_eq box27477_7_gram12_checked box27477_7_gram19_checked

private def box27477_7_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_7_gram10_right.bind (run row27477Orientation.signs 5 0x97607620607270627640))).map Grid.toRows)
private def box27477_7_gram20_run0 : Option (Grid 12) := box27477_7_gram20_run0Rows.map Grid.ofRows
private theorem box27477_7_gram20_run0_eq : (box27477_7_gram10_right.bind (run row27477Orientation.signs 5 0x97607620607270627640)) = box27477_7_gram20_run0 := by decide +kernel

private theorem box27477_7_gram20_run : box27477_7_gram10_right.bind (run row27477Orientation.signs 5 0x97607620607270627640) = box27477_7_gram20_run0 :=
  box27477_7_gram20_run0_eq

def box27477_7_gram20 : Tree 12 := .close 5 0x97607620607270627640
private theorem box27477_7_gram20_checked : box27477_7_gram20.checkToFrom row27477Orientation.signs (fun _ => false) box27477_7_gram10_right = true :=
  Tree.checkToFrom_close_eq box27477_7_gram20_run (by decide +kernel)

def box27477_7_gram10 : Tree 12 := .split 3 0x609496717651 0 7 (87277197066580) box27477_7_gram11 box27477_7_gram20
private theorem box27477_7_gram10_checked : box27477_7_gram10.checkToFrom row27477Orientation.signs (fun _ => false) box27477_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box27477_7_gram10_run box27477_7_gram10_left_eq box27477_7_gram10_right_eq box27477_7_gram11_checked box27477_7_gram20_checked

def box27477_7_gram0 : Tree 12 := .split 9 0x602121656521321021656521216565212165 1 7 (-116139792878994) box27477_7_gram1 box27477_7_gram10
private theorem box27477_7_gram0_checked : box27477_7_gram0.checkToFrom row27477Orientation.signs (fun _ => false) box27477_7_start = true :=
  Tree.checkToFrom_split_eq box27477_7_gram0_run box27477_7_gram0_left_eq box27477_7_gram0_right_eq box27477_7_gram1_checked box27477_7_gram10_checked

def box27477_7 : CoherenceTree 12 := .box box27477_7_gram0

theorem box27477_7_checked : box27477_7.withAngles row27477Pattern row27477Orientation.signs row27477Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27477Pattern) (s := row27477Orientation.signs) (cuts := row27477Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box27477_7_gram0)
    box27477_7_start_eq box27477_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
