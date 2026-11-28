module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part26.Row35051Data

public import LinePackings.Certificates.Direct.Order11StressFaces.Part26.Row35051Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 35051 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box35051_12_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row35051Pattern row35051Cuts (199376114722296, 199805979788291)))).map Grid.toRows)
private def box35051_12_start : Option (Grid 11) := box35051_12_startRows.map Grid.ofRows
private theorem box35051_12_start_eq : (some (angleStart row35051Pattern row35051Cuts (199376114722296, 199805979788291))) = box35051_12_start := by decide +kernel

private def box35051_12_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_start.bind (run row35051Orientation.signs 8 0x2130321021303210213032102130321021303210))).map Grid.toRows)
private def box35051_12_gram0_run0 : Option (Grid 11) := box35051_12_gram0_run0Rows.map Grid.ofRows
private theorem box35051_12_gram0_run0_eq : (box35051_12_start.bind (run row35051Orientation.signs 8 0x2130321021303210213032102130321021303210)) = box35051_12_gram0_run0 := by decide +kernel

private def box35051_12_gram0_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram0_run0.bind (run row35051Orientation.signs 2 0x21303210))).map Grid.toRows)
private def box35051_12_gram0_run8 : Option (Grid 11) := box35051_12_gram0_run8Rows.map Grid.ofRows
private theorem box35051_12_gram0_run8_eq : (box35051_12_gram0_run0.bind (run row35051Orientation.signs 2 0x21303210)) = box35051_12_gram0_run8 := by decide +kernel

private theorem box35051_12_gram0_run : box35051_12_start.bind (run row35051Orientation.signs 10 0x2130321021303210213032102130321021303210) = box35051_12_gram0_run8 :=
  run_from_eq row35051Orientation.signs 8 2 0x2130321021303210213032102130321021303210 box35051_12_gram0_run0_eq (box35051_12_gram0_run8_eq)

private def box35051_12_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_12_gram0_run8 0 0 5 9 (-100388837219631) false).map Grid.toRows)
private def box35051_12_gram0_left : Option (Grid 11) := box35051_12_gram0_leftRows.map Grid.ofRows
private theorem box35051_12_gram0_left_eq : splitChild? row35051Orientation.signs box35051_12_gram0_run8 0 0 5 9 (-100388837219631) false = box35051_12_gram0_left := by decide +kernel

private def box35051_12_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_12_gram0_run8 0 0 5 9 (-100388837219631) true).map Grid.toRows)
private def box35051_12_gram0_right : Option (Grid 11) := box35051_12_gram0_rightRows.map Grid.ofRows
private theorem box35051_12_gram0_right_eq : splitChild? row35051Orientation.signs box35051_12_gram0_run8 0 0 5 9 (-100388837219631) true = box35051_12_gram0_right := by decide +kernel

private def box35051_12_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram0_left.bind (run row35051Orientation.signs 2 0x52635296))).map Grid.toRows)
private def box35051_12_gram1_run0 : Option (Grid 11) := box35051_12_gram1_run0Rows.map Grid.ofRows
private theorem box35051_12_gram1_run0_eq : (box35051_12_gram0_left.bind (run row35051Orientation.signs 2 0x52635296)) = box35051_12_gram1_run0 := by decide +kernel

private theorem box35051_12_gram1_run : box35051_12_gram0_left.bind (run row35051Orientation.signs 2 0x52635296) = box35051_12_gram1_run0 :=
  box35051_12_gram1_run0_eq

private def box35051_12_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_12_gram1_run0 0 0 1 9 (92763233116448) false).map Grid.toRows)
private def box35051_12_gram1_left : Option (Grid 11) := box35051_12_gram1_leftRows.map Grid.ofRows
private theorem box35051_12_gram1_left_eq : splitChild? row35051Orientation.signs box35051_12_gram1_run0 0 0 1 9 (92763233116448) false = box35051_12_gram1_left := by decide +kernel

private def box35051_12_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_12_gram1_run0 0 0 1 9 (92763233116448) true).map Grid.toRows)
private def box35051_12_gram1_right : Option (Grid 11) := box35051_12_gram1_rightRows.map Grid.ofRows
private theorem box35051_12_gram1_right_eq : splitChild? row35051Orientation.signs box35051_12_gram1_run0 0 0 1 9 (92763233116448) true = box35051_12_gram1_right := by decide +kernel

private theorem box35051_12_gram2_run : box35051_12_gram1_left.bind (run row35051Orientation.signs 0 0x0) = box35051_12_gram1_left :=
  run_from_zero row35051Orientation.signs 0 box35051_12_gram1_left

private def box35051_12_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_12_gram1_left 0 0 5 9 (-150097408503961) false).map Grid.toRows)
private def box35051_12_gram2_left : Option (Grid 11) := box35051_12_gram2_leftRows.map Grid.ofRows
private theorem box35051_12_gram2_left_eq : splitChild? row35051Orientation.signs box35051_12_gram1_left 0 0 5 9 (-150097408503961) false = box35051_12_gram2_left := by decide +kernel

private def box35051_12_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_12_gram1_left 0 0 5 9 (-150097408503961) true).map Grid.toRows)
private def box35051_12_gram2_right : Option (Grid 11) := box35051_12_gram2_rightRows.map Grid.ofRows
private theorem box35051_12_gram2_right_eq : splitChild? row35051Orientation.signs box35051_12_gram1_left 0 0 5 9 (-150097408503961) true = box35051_12_gram2_right := by decide +kernel

private def box35051_12_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram2_left.bind (run row35051Orientation.signs 1 0xa953))).map Grid.toRows)
private def box35051_12_gram3_run0 : Option (Grid 11) := box35051_12_gram3_run0Rows.map Grid.ofRows
private theorem box35051_12_gram3_run0_eq : (box35051_12_gram2_left.bind (run row35051Orientation.signs 1 0xa953)) = box35051_12_gram3_run0 := by decide +kernel

private theorem box35051_12_gram3_run : box35051_12_gram2_left.bind (run row35051Orientation.signs 1 0xa953) = box35051_12_gram3_run0 :=
  box35051_12_gram3_run0_eq

private def box35051_12_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_12_gram3_run0 0 0 1 9 (63215429981433) false).map Grid.toRows)
private def box35051_12_gram3_left : Option (Grid 11) := box35051_12_gram3_leftRows.map Grid.ofRows
private theorem box35051_12_gram3_left_eq : splitChild? row35051Orientation.signs box35051_12_gram3_run0 0 0 1 9 (63215429981433) false = box35051_12_gram3_left := by decide +kernel

private def box35051_12_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_12_gram3_run0 0 0 1 9 (63215429981433) true).map Grid.toRows)
private def box35051_12_gram3_right : Option (Grid 11) := box35051_12_gram3_rightRows.map Grid.ofRows
private theorem box35051_12_gram3_right_eq : splitChild? row35051Orientation.signs box35051_12_gram3_run0 0 0 1 9 (63215429981433) true = box35051_12_gram3_right := by decide +kernel

private def box35051_12_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram3_left.bind (run row35051Orientation.signs 8 0x859491848491a19891848193a983a65384919184849381934391a398918484934391))).map Grid.toRows)
private def box35051_12_gram4_run0 : Option (Grid 11) := box35051_12_gram4_run0Rows.map Grid.ofRows
private theorem box35051_12_gram4_run0_eq : (box35051_12_gram3_left.bind (run row35051Orientation.signs 8 0x859491848491a19891848193a983a65384919184849381934391a398918484934391)) = box35051_12_gram4_run0 := by decide +kernel

private def box35051_12_gram4_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram4_run0.bind (run row35051Orientation.signs 8 0x859491848491a19891848193a983a6538491))).map Grid.toRows)
private def box35051_12_gram4_run8 : Option (Grid 11) := box35051_12_gram4_run8Rows.map Grid.ofRows
private theorem box35051_12_gram4_run8_eq : (box35051_12_gram4_run0.bind (run row35051Orientation.signs 8 0x859491848491a19891848193a983a6538491)) = box35051_12_gram4_run8 := by decide +kernel

private def box35051_12_gram4_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram4_run8.bind (run row35051Orientation.signs 1 0x8594))).map Grid.toRows)
private def box35051_12_gram4_run16 : Option (Grid 11) := box35051_12_gram4_run16Rows.map Grid.ofRows
private theorem box35051_12_gram4_run16_eq : (box35051_12_gram4_run8.bind (run row35051Orientation.signs 1 0x8594)) = box35051_12_gram4_run16 := by decide +kernel

private theorem box35051_12_gram4_run : box35051_12_gram3_left.bind (run row35051Orientation.signs 17 0x859491848491a19891848193a983a65384919184849381934391a398918484934391) = box35051_12_gram4_run16 :=
  run_from_eq row35051Orientation.signs 8 9 0x859491848491a19891848193a983a65384919184849381934391a398918484934391 box35051_12_gram4_run0_eq (run_from_eq row35051Orientation.signs 8 1 0x859491848491a19891848193a983a6538491 box35051_12_gram4_run8_eq (box35051_12_gram4_run16_eq))

private def box35051_12_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_12_gram4_run16 0 0 5 9 (-171216752719342) false).map Grid.toRows)
private def box35051_12_gram4_left : Option (Grid 11) := box35051_12_gram4_leftRows.map Grid.ofRows
private theorem box35051_12_gram4_left_eq : splitChild? row35051Orientation.signs box35051_12_gram4_run16 0 0 5 9 (-171216752719342) false = box35051_12_gram4_left := by decide +kernel

private def box35051_12_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_12_gram4_run16 0 0 5 9 (-171216752719342) true).map Grid.toRows)
private def box35051_12_gram4_right : Option (Grid 11) := box35051_12_gram4_rightRows.map Grid.ofRows
private theorem box35051_12_gram4_right_eq : splitChild? row35051Orientation.signs box35051_12_gram4_run16 0 0 5 9 (-171216752719342) true = box35051_12_gram4_right := by decide +kernel

private def box35051_12_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram4_left.bind (run row35051Orientation.signs 1 0x9051))).map Grid.toRows)
private def box35051_12_gram5_run0 : Option (Grid 11) := box35051_12_gram5_run0Rows.map Grid.ofRows
private theorem box35051_12_gram5_run0_eq : (box35051_12_gram4_left.bind (run row35051Orientation.signs 1 0x9051)) = box35051_12_gram5_run0 := by decide +kernel

private theorem box35051_12_gram5_run : box35051_12_gram4_left.bind (run row35051Orientation.signs 1 0x9051) = box35051_12_gram5_run0 :=
  box35051_12_gram5_run0_eq

def box35051_12_gram5 : Tree 11 := .close 1 0x9051
private theorem box35051_12_gram5_checked : box35051_12_gram5.checkToFrom row35051Orientation.signs (fun _ => false) box35051_12_gram4_left = true :=
  Tree.checkToFrom_close_eq box35051_12_gram5_run (by decide +kernel)

private def box35051_12_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram4_right.bind (run row35051Orientation.signs 2 0x86956195))).map Grid.toRows)
private def box35051_12_gram6_run0 : Option (Grid 11) := box35051_12_gram6_run0Rows.map Grid.ofRows
private theorem box35051_12_gram6_run0_eq : (box35051_12_gram4_right.bind (run row35051Orientation.signs 2 0x86956195)) = box35051_12_gram6_run0 := by decide +kernel

private theorem box35051_12_gram6_run : box35051_12_gram4_right.bind (run row35051Orientation.signs 2 0x86956195) = box35051_12_gram6_run0 :=
  box35051_12_gram6_run0_eq

private def box35051_12_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_12_gram6_run0 0 0 1 9 (49870433304182) false).map Grid.toRows)
private def box35051_12_gram6_left : Option (Grid 11) := box35051_12_gram6_leftRows.map Grid.ofRows
private theorem box35051_12_gram6_left_eq : splitChild? row35051Orientation.signs box35051_12_gram6_run0 0 0 1 9 (49870433304182) false = box35051_12_gram6_left := by decide +kernel

private def box35051_12_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_12_gram6_run0 0 0 1 9 (49870433304182) true).map Grid.toRows)
private def box35051_12_gram6_right : Option (Grid 11) := box35051_12_gram6_rightRows.map Grid.ofRows
private theorem box35051_12_gram6_right_eq : splitChild? row35051Orientation.signs box35051_12_gram6_run0 0 0 1 9 (49870433304182) true = box35051_12_gram6_right := by decide +kernel

private def box35051_12_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram6_left.bind (run row35051Orientation.signs 8 0xa472a2904290a48092808240a09842a7a274a493a983a083a263a6534391809190314031a48042803210a09842a7a3868193a083a263a6539143869143918091826190314031a48032802180a098a386a69561958193a083914386914391a091809182614031a98021808230a198619581949184849381938093a083914386914391a09180919041))).map Grid.toRows)
private def box35051_12_gram7_run0 : Option (Grid 11) := box35051_12_gram7_run0Rows.map Grid.ofRows
private theorem box35051_12_gram7_run0_eq : (box35051_12_gram6_left.bind (run row35051Orientation.signs 8 0xa472a2904290a48092808240a09842a7a274a493a983a083a263a6534391809190314031a48042803210a09842a7a3868193a083a263a6539143869143918091826190314031a48032802180a098a386a69561958193a083914386914391a091809182614031a98021808230a198619581949184849381938093a083914386914391a09180919041)) = box35051_12_gram7_run0 := by decide +kernel

private def box35051_12_gram7_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram7_run0.bind (run row35051Orientation.signs 8 0xa472a2904290a48092808240a09842a7a274a493a983a083a263a6534391809190314031a48042803210a09842a7a3868193a083a263a6539143869143918091826190314031a48032802180a098a386a69561958193a083914386914391a091809182614031a98021808230a19861958194918484938193))).map Grid.toRows)
private def box35051_12_gram7_run8 : Option (Grid 11) := box35051_12_gram7_run8Rows.map Grid.ofRows
private theorem box35051_12_gram7_run8_eq : (box35051_12_gram7_run0.bind (run row35051Orientation.signs 8 0xa472a2904290a48092808240a09842a7a274a493a983a083a263a6534391809190314031a48042803210a09842a7a3868193a083a263a6539143869143918091826190314031a48032802180a098a386a69561958193a083914386914391a091809182614031a98021808230a19861958194918484938193)) = box35051_12_gram7_run8 := by decide +kernel

private def box35051_12_gram7_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram7_run8.bind (run row35051Orientation.signs 8 0xa472a2904290a48092808240a09842a7a274a493a983a083a263a6534391809190314031a48042803210a09842a7a3868193a083a263a6539143869143918091826190314031a48032802180a098a386a69561958193a083914386914391a091809182614031a980))).map Grid.toRows)
private def box35051_12_gram7_run16 : Option (Grid 11) := box35051_12_gram7_run16Rows.map Grid.ofRows
private theorem box35051_12_gram7_run16_eq : (box35051_12_gram7_run8.bind (run row35051Orientation.signs 8 0xa472a2904290a48092808240a09842a7a274a493a983a083a263a6534391809190314031a48042803210a09842a7a3868193a083a263a6539143869143918091826190314031a48032802180a098a386a69561958193a083914386914391a091809182614031a980)) = box35051_12_gram7_run16 := by decide +kernel

private def box35051_12_gram7_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram7_run16.bind (run row35051Orientation.signs 8 0xa472a2904290a48092808240a09842a7a274a493a983a083a263a6534391809190314031a48042803210a09842a7a3868193a083a263a6539143869143918091826190314031a48032802180a098a386a69561958193a083))).map Grid.toRows)
private def box35051_12_gram7_run24 : Option (Grid 11) := box35051_12_gram7_run24Rows.map Grid.ofRows
private theorem box35051_12_gram7_run24_eq : (box35051_12_gram7_run16.bind (run row35051Orientation.signs 8 0xa472a2904290a48092808240a09842a7a274a493a983a083a263a6534391809190314031a48042803210a09842a7a3868193a083a263a6539143869143918091826190314031a48032802180a098a386a69561958193a083)) = box35051_12_gram7_run24 := by decide +kernel

private def box35051_12_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram7_run24.bind (run row35051Orientation.signs 8 0xa472a2904290a48092808240a09842a7a274a493a983a083a263a6534391809190314031a48042803210a09842a7a3868193a083a263a6539143869143918091826190314031a480))).map Grid.toRows)
private def box35051_12_gram7_run32 : Option (Grid 11) := box35051_12_gram7_run32Rows.map Grid.ofRows
private theorem box35051_12_gram7_run32_eq : (box35051_12_gram7_run24.bind (run row35051Orientation.signs 8 0xa472a2904290a48092808240a09842a7a274a493a983a083a263a6534391809190314031a48042803210a09842a7a3868193a083a263a6539143869143918091826190314031a480)) = box35051_12_gram7_run32 := by decide +kernel

private def box35051_12_gram7_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram7_run32.bind (run row35051Orientation.signs 8 0xa472a2904290a48092808240a09842a7a274a493a983a083a263a6534391809190314031a48042803210a09842a7a3868193a083a263a653))).map Grid.toRows)
private def box35051_12_gram7_run40 : Option (Grid 11) := box35051_12_gram7_run40Rows.map Grid.ofRows
private theorem box35051_12_gram7_run40_eq : (box35051_12_gram7_run32.bind (run row35051Orientation.signs 8 0xa472a2904290a48092808240a09842a7a274a493a983a083a263a6534391809190314031a48042803210a09842a7a3868193a083a263a653)) = box35051_12_gram7_run40 := by decide +kernel

private def box35051_12_gram7_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram7_run40.bind (run row35051Orientation.signs 8 0xa472a2904290a48092808240a09842a7a274a493a983a083a263a6534391809190314031a4804280))).map Grid.toRows)
private def box35051_12_gram7_run48 : Option (Grid 11) := box35051_12_gram7_run48Rows.map Grid.ofRows
private theorem box35051_12_gram7_run48_eq : (box35051_12_gram7_run40.bind (run row35051Orientation.signs 8 0xa472a2904290a48092808240a09842a7a274a493a983a083a263a6534391809190314031a4804280)) = box35051_12_gram7_run48 := by decide +kernel

private def box35051_12_gram7_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram7_run48.bind (run row35051Orientation.signs 8 0xa472a2904290a48092808240a09842a7a274a493a983a083))).map Grid.toRows)
private def box35051_12_gram7_run56 : Option (Grid 11) := box35051_12_gram7_run56Rows.map Grid.ofRows
private theorem box35051_12_gram7_run56_eq : (box35051_12_gram7_run48.bind (run row35051Orientation.signs 8 0xa472a2904290a48092808240a09842a7a274a493a983a083)) = box35051_12_gram7_run56 := by decide +kernel

private def box35051_12_gram7_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram7_run56.bind (run row35051Orientation.signs 4 0xa472a2904290a480))).map Grid.toRows)
private def box35051_12_gram7_run64 : Option (Grid 11) := box35051_12_gram7_run64Rows.map Grid.ofRows
private theorem box35051_12_gram7_run64_eq : (box35051_12_gram7_run56.bind (run row35051Orientation.signs 4 0xa472a2904290a480)) = box35051_12_gram7_run64 := by decide +kernel

private theorem box35051_12_gram7_run : box35051_12_gram6_left.bind (run row35051Orientation.signs 68 0xa472a2904290a48092808240a09842a7a274a493a983a083a263a6534391809190314031a48042803210a09842a7a3868193a083a263a6539143869143918091826190314031a48032802180a098a386a69561958193a083914386914391a091809182614031a98021808230a198619581949184849381938093a083914386914391a09180919041) = box35051_12_gram7_run64 :=
  run_from_eq row35051Orientation.signs 8 60 0xa472a2904290a48092808240a09842a7a274a493a983a083a263a6534391809190314031a48042803210a09842a7a3868193a083a263a6539143869143918091826190314031a48032802180a098a386a69561958193a083914386914391a091809182614031a98021808230a198619581949184849381938093a083914386914391a09180919041 box35051_12_gram7_run0_eq (run_from_eq row35051Orientation.signs 8 52 0xa472a2904290a48092808240a09842a7a274a493a983a083a263a6534391809190314031a48042803210a09842a7a3868193a083a263a6539143869143918091826190314031a48032802180a098a386a69561958193a083914386914391a091809182614031a98021808230a19861958194918484938193 box35051_12_gram7_run8_eq (run_from_eq row35051Orientation.signs 8 44 0xa472a2904290a48092808240a09842a7a274a493a983a083a263a6534391809190314031a48042803210a09842a7a3868193a083a263a6539143869143918091826190314031a48032802180a098a386a69561958193a083914386914391a091809182614031a980 box35051_12_gram7_run16_eq (run_from_eq row35051Orientation.signs 8 36 0xa472a2904290a48092808240a09842a7a274a493a983a083a263a6534391809190314031a48042803210a09842a7a3868193a083a263a6539143869143918091826190314031a48032802180a098a386a69561958193a083 box35051_12_gram7_run24_eq (run_from_eq row35051Orientation.signs 8 28 0xa472a2904290a48092808240a09842a7a274a493a983a083a263a6534391809190314031a48042803210a09842a7a3868193a083a263a6539143869143918091826190314031a480 box35051_12_gram7_run32_eq (run_from_eq row35051Orientation.signs 8 20 0xa472a2904290a48092808240a09842a7a274a493a983a083a263a6534391809190314031a48042803210a09842a7a3868193a083a263a653 box35051_12_gram7_run40_eq (run_from_eq row35051Orientation.signs 8 12 0xa472a2904290a48092808240a09842a7a274a493a983a083a263a6534391809190314031a4804280 box35051_12_gram7_run48_eq (run_from_eq row35051Orientation.signs 8 4 0xa472a2904290a48092808240a09842a7a274a493a983a083 box35051_12_gram7_run56_eq (box35051_12_gram7_run64_eq))))))))

def box35051_12_gram7 : Tree 11 := .close 68 0xa472a2904290a48092808240a09842a7a274a493a983a083a263a6534391809190314031a48042803210a09842a7a3868193a083a263a6539143869143918091826190314031a48032802180a098a386a69561958193a083914386914391a091809182614031a98021808230a198619581949184849381938093a083914386914391a09180919041
private theorem box35051_12_gram7_checked : box35051_12_gram7.checkToFrom row35051Orientation.signs (fun _ => false) box35051_12_gram6_left = true :=
  Tree.checkToFrom_close_eq box35051_12_gram7_run (by decide +kernel)

private def box35051_12_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram6_right.bind (run row35051Orientation.signs 8 0x3240321032a842a740a7a274a074a263a4537092a4729742a2904290219092408240321042a7a386a263a653a45392814281219092808240321042a7a386a983a263a653a453826121803210a386a6538261a0512180a386a186a65382612180a3868691849180918261403182308695619585948193a08354914391809150919031))).map Grid.toRows)
private def box35051_12_gram8_run0 : Option (Grid 11) := box35051_12_gram8_run0Rows.map Grid.ofRows
private theorem box35051_12_gram8_run0_eq : (box35051_12_gram6_right.bind (run row35051Orientation.signs 8 0x3240321032a842a740a7a274a074a263a4537092a4729742a2904290219092408240321042a7a386a263a653a45392814281219092808240321042a7a386a983a263a653a453826121803210a386a6538261a0512180a386a186a65382612180a3868691849180918261403182308695619585948193a08354914391809150919031)) = box35051_12_gram8_run0 := by decide +kernel

private def box35051_12_gram8_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram8_run0.bind (run row35051Orientation.signs 8 0x3240321032a842a740a7a274a074a263a4537092a4729742a2904290219092408240321042a7a386a263a653a45392814281219092808240321042a7a386a983a263a653a453826121803210a386a6538261a0512180a386a186a65382612180a38686918491809182614031823086956195))).map Grid.toRows)
private def box35051_12_gram8_run8 : Option (Grid 11) := box35051_12_gram8_run8Rows.map Grid.ofRows
private theorem box35051_12_gram8_run8_eq : (box35051_12_gram8_run0.bind (run row35051Orientation.signs 8 0x3240321032a842a740a7a274a074a263a4537092a4729742a2904290219092408240321042a7a386a263a653a45392814281219092808240321042a7a386a983a263a653a453826121803210a386a6538261a0512180a386a186a65382612180a38686918491809182614031823086956195)) = box35051_12_gram8_run8 := by decide +kernel

private def box35051_12_gram8_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram8_run8.bind (run row35051Orientation.signs 8 0x3240321032a842a740a7a274a074a263a4537092a4729742a2904290219092408240321042a7a386a263a653a45392814281219092808240321042a7a386a983a263a653a453826121803210a386a6538261a0512180a386a186a65382612180a386))).map Grid.toRows)
private def box35051_12_gram8_run16 : Option (Grid 11) := box35051_12_gram8_run16Rows.map Grid.ofRows
private theorem box35051_12_gram8_run16_eq : (box35051_12_gram8_run8.bind (run row35051Orientation.signs 8 0x3240321032a842a740a7a274a074a263a4537092a4729742a2904290219092408240321042a7a386a263a653a45392814281219092808240321042a7a386a983a263a653a453826121803210a386a6538261a0512180a386a186a65382612180a386)) = box35051_12_gram8_run16 := by decide +kernel

private def box35051_12_gram8_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram8_run16.bind (run row35051Orientation.signs 8 0x3240321032a842a740a7a274a074a263a4537092a4729742a2904290219092408240321042a7a386a263a653a45392814281219092808240321042a7a386a983a263a653a453826121803210a386a6538261))).map Grid.toRows)
private def box35051_12_gram8_run24 : Option (Grid 11) := box35051_12_gram8_run24Rows.map Grid.ofRows
private theorem box35051_12_gram8_run24_eq : (box35051_12_gram8_run16.bind (run row35051Orientation.signs 8 0x3240321032a842a740a7a274a074a263a4537092a4729742a2904290219092408240321042a7a386a263a653a45392814281219092808240321042a7a386a983a263a653a453826121803210a386a6538261)) = box35051_12_gram8_run24 := by decide +kernel

private def box35051_12_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram8_run24.bind (run row35051Orientation.signs 8 0x3240321032a842a740a7a274a074a263a4537092a4729742a2904290219092408240321042a7a386a263a653a45392814281219092808240321042a7a386a983a263))).map Grid.toRows)
private def box35051_12_gram8_run32 : Option (Grid 11) := box35051_12_gram8_run32Rows.map Grid.ofRows
private theorem box35051_12_gram8_run32_eq : (box35051_12_gram8_run24.bind (run row35051Orientation.signs 8 0x3240321032a842a740a7a274a074a263a4537092a4729742a2904290219092408240321042a7a386a263a653a45392814281219092808240321042a7a386a983a263)) = box35051_12_gram8_run32 := by decide +kernel

private def box35051_12_gram8_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram8_run32.bind (run row35051Orientation.signs 8 0x3240321032a842a740a7a274a074a263a4537092a4729742a2904290219092408240321042a7a386a263a653a45392814281))).map Grid.toRows)
private def box35051_12_gram8_run40 : Option (Grid 11) := box35051_12_gram8_run40Rows.map Grid.ofRows
private theorem box35051_12_gram8_run40_eq : (box35051_12_gram8_run32.bind (run row35051Orientation.signs 8 0x3240321032a842a740a7a274a074a263a4537092a4729742a2904290219092408240321042a7a386a263a653a45392814281)) = box35051_12_gram8_run40 := by decide +kernel

private def box35051_12_gram8_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram8_run40.bind (run row35051Orientation.signs 8 0x3240321032a842a740a7a274a074a263a4537092a4729742a2904290219092408240))).map Grid.toRows)
private def box35051_12_gram8_run48 : Option (Grid 11) := box35051_12_gram8_run48Rows.map Grid.ofRows
private theorem box35051_12_gram8_run48_eq : (box35051_12_gram8_run40.bind (run row35051Orientation.signs 8 0x3240321032a842a740a7a274a074a263a4537092a4729742a2904290219092408240)) = box35051_12_gram8_run48 := by decide +kernel

private def box35051_12_gram8_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram8_run48.bind (run row35051Orientation.signs 8 0x3240321032a842a740a7a274a074a263a453))).map Grid.toRows)
private def box35051_12_gram8_run56 : Option (Grid 11) := box35051_12_gram8_run56Rows.map Grid.ofRows
private theorem box35051_12_gram8_run56_eq : (box35051_12_gram8_run48.bind (run row35051Orientation.signs 8 0x3240321032a842a740a7a274a074a263a453)) = box35051_12_gram8_run56 := by decide +kernel

private def box35051_12_gram8_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram8_run56.bind (run row35051Orientation.signs 1 0x3240))).map Grid.toRows)
private def box35051_12_gram8_run64 : Option (Grid 11) := box35051_12_gram8_run64Rows.map Grid.ofRows
private theorem box35051_12_gram8_run64_eq : (box35051_12_gram8_run56.bind (run row35051Orientation.signs 1 0x3240)) = box35051_12_gram8_run64 := by decide +kernel

private theorem box35051_12_gram8_run : box35051_12_gram6_right.bind (run row35051Orientation.signs 65 0x3240321032a842a740a7a274a074a263a4537092a4729742a2904290219092408240321042a7a386a263a653a45392814281219092808240321042a7a386a983a263a653a453826121803210a386a6538261a0512180a386a186a65382612180a3868691849180918261403182308695619585948193a08354914391809150919031) = box35051_12_gram8_run64 :=
  run_from_eq row35051Orientation.signs 8 57 0x3240321032a842a740a7a274a074a263a4537092a4729742a2904290219092408240321042a7a386a263a653a45392814281219092808240321042a7a386a983a263a653a453826121803210a386a6538261a0512180a386a186a65382612180a3868691849180918261403182308695619585948193a08354914391809150919031 box35051_12_gram8_run0_eq (run_from_eq row35051Orientation.signs 8 49 0x3240321032a842a740a7a274a074a263a4537092a4729742a2904290219092408240321042a7a386a263a653a45392814281219092808240321042a7a386a983a263a653a453826121803210a386a6538261a0512180a386a186a65382612180a38686918491809182614031823086956195 box35051_12_gram8_run8_eq (run_from_eq row35051Orientation.signs 8 41 0x3240321032a842a740a7a274a074a263a4537092a4729742a2904290219092408240321042a7a386a263a653a45392814281219092808240321042a7a386a983a263a653a453826121803210a386a6538261a0512180a386a186a65382612180a386 box35051_12_gram8_run16_eq (run_from_eq row35051Orientation.signs 8 33 0x3240321032a842a740a7a274a074a263a4537092a4729742a2904290219092408240321042a7a386a263a653a45392814281219092808240321042a7a386a983a263a653a453826121803210a386a6538261 box35051_12_gram8_run24_eq (run_from_eq row35051Orientation.signs 8 25 0x3240321032a842a740a7a274a074a263a4537092a4729742a2904290219092408240321042a7a386a263a653a45392814281219092808240321042a7a386a983a263 box35051_12_gram8_run32_eq (run_from_eq row35051Orientation.signs 8 17 0x3240321032a842a740a7a274a074a263a4537092a4729742a2904290219092408240321042a7a386a263a653a45392814281 box35051_12_gram8_run40_eq (run_from_eq row35051Orientation.signs 8 9 0x3240321032a842a740a7a274a074a263a4537092a4729742a2904290219092408240 box35051_12_gram8_run48_eq (run_from_eq row35051Orientation.signs 8 1 0x3240321032a842a740a7a274a074a263a453 box35051_12_gram8_run56_eq (box35051_12_gram8_run64_eq))))))))

def box35051_12_gram8 : Tree 11 := .close 65 0x3240321032a842a740a7a274a074a263a4537092a4729742a2904290219092408240321042a7a386a263a653a45392814281219092808240321042a7a386a983a263a653a453826121803210a386a6538261a0512180a386a186a65382612180a3868691849180918261403182308695619585948193a08354914391809150919031
private theorem box35051_12_gram8_checked : box35051_12_gram8.checkToFrom row35051Orientation.signs (fun _ => false) box35051_12_gram6_right = true :=
  Tree.checkToFrom_close_eq box35051_12_gram8_run (by decide +kernel)

def box35051_12_gram6 : Tree 11 := .split 2 0x86956195 1 9 (49870433304182) box35051_12_gram7 box35051_12_gram8
private theorem box35051_12_gram6_checked : box35051_12_gram6.checkToFrom row35051Orientation.signs (fun _ => false) box35051_12_gram4_right = true :=
  Tree.checkToFrom_split_eq box35051_12_gram6_run box35051_12_gram6_left_eq box35051_12_gram6_right_eq box35051_12_gram7_checked box35051_12_gram8_checked

def box35051_12_gram4 : Tree 11 := .split 17 0x859491848491a19891848193a983a65384919184849381934391a398918484934391 5 9 (-171216752719342) box35051_12_gram5 box35051_12_gram6
private theorem box35051_12_gram4_checked : box35051_12_gram4.checkToFrom row35051Orientation.signs (fun _ => false) box35051_12_gram3_left = true :=
  Tree.checkToFrom_split_eq box35051_12_gram4_run box35051_12_gram4_left_eq box35051_12_gram4_right_eq box35051_12_gram5_checked box35051_12_gram6_checked

private def box35051_12_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram3_right.bind (run row35051Orientation.signs 1 0x9051))).map Grid.toRows)
private def box35051_12_gram9_run0 : Option (Grid 11) := box35051_12_gram9_run0Rows.map Grid.ofRows
private theorem box35051_12_gram9_run0_eq : (box35051_12_gram3_right.bind (run row35051Orientation.signs 1 0x9051)) = box35051_12_gram9_run0 := by decide +kernel

private theorem box35051_12_gram9_run : box35051_12_gram3_right.bind (run row35051Orientation.signs 1 0x9051) = box35051_12_gram9_run0 :=
  box35051_12_gram9_run0_eq

def box35051_12_gram9 : Tree 11 := .close 1 0x9051
private theorem box35051_12_gram9_checked : box35051_12_gram9.checkToFrom row35051Orientation.signs (fun _ => false) box35051_12_gram3_right = true :=
  Tree.checkToFrom_close_eq box35051_12_gram9_run (by decide +kernel)

def box35051_12_gram3 : Tree 11 := .split 1 0xa953 1 9 (63215429981433) box35051_12_gram4 box35051_12_gram9
private theorem box35051_12_gram3_checked : box35051_12_gram3.checkToFrom row35051Orientation.signs (fun _ => false) box35051_12_gram2_left = true :=
  Tree.checkToFrom_split_eq box35051_12_gram3_run box35051_12_gram3_left_eq box35051_12_gram3_right_eq box35051_12_gram4_checked box35051_12_gram9_checked

private theorem box35051_12_gram10_run : box35051_12_gram2_right.bind (run row35051Orientation.signs 0 0x0) = box35051_12_gram2_right :=
  run_from_zero row35051Orientation.signs 0 box35051_12_gram2_right

private def box35051_12_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_12_gram2_right 0 0 1 9 (63215429981433) false).map Grid.toRows)
private def box35051_12_gram10_left : Option (Grid 11) := box35051_12_gram10_leftRows.map Grid.ofRows
private theorem box35051_12_gram10_left_eq : splitChild? row35051Orientation.signs box35051_12_gram2_right 0 0 1 9 (63215429981433) false = box35051_12_gram10_left := by decide +kernel

private def box35051_12_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_12_gram2_right 0 0 1 9 (63215429981433) true).map Grid.toRows)
private def box35051_12_gram10_right : Option (Grid 11) := box35051_12_gram10_rightRows.map Grid.ofRows
private theorem box35051_12_gram10_right_eq : splitChild? row35051Orientation.signs box35051_12_gram2_right 0 0 1 9 (63215429981433) true = box35051_12_gram10_right := by decide +kernel

private def box35051_12_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram10_left.bind (run row35051Orientation.signs 8 0x804140318193a0838491439180919184849381934391918484919041))).map Grid.toRows)
private def box35051_12_gram11_run0 : Option (Grid 11) := box35051_12_gram11_run0Rows.map Grid.ofRows
private theorem box35051_12_gram11_run0_eq : (box35051_12_gram10_left.bind (run row35051Orientation.signs 8 0x804140318193a0838491439180919184849381934391918484919041)) = box35051_12_gram11_run0 := by decide +kernel

private def box35051_12_gram11_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram11_run0.bind (run row35051Orientation.signs 6 0x804140318193a08384914391))).map Grid.toRows)
private def box35051_12_gram11_run8 : Option (Grid 11) := box35051_12_gram11_run8Rows.map Grid.ofRows
private theorem box35051_12_gram11_run8_eq : (box35051_12_gram11_run0.bind (run row35051Orientation.signs 6 0x804140318193a08384914391)) = box35051_12_gram11_run8 := by decide +kernel

private theorem box35051_12_gram11_run : box35051_12_gram10_left.bind (run row35051Orientation.signs 14 0x804140318193a0838491439180919184849381934391918484919041) = box35051_12_gram11_run8 :=
  run_from_eq row35051Orientation.signs 8 6 0x804140318193a0838491439180919184849381934391918484919041 box35051_12_gram11_run0_eq (box35051_12_gram11_run8_eq)

private def box35051_12_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_12_gram11_run8 0 0 5 9 (-125243122861796) false).map Grid.toRows)
private def box35051_12_gram11_left : Option (Grid 11) := box35051_12_gram11_leftRows.map Grid.ofRows
private theorem box35051_12_gram11_left_eq : splitChild? row35051Orientation.signs box35051_12_gram11_run8 0 0 5 9 (-125243122861796) false = box35051_12_gram11_left := by decide +kernel

private def box35051_12_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_12_gram11_run8 0 0 5 9 (-125243122861796) true).map Grid.toRows)
private def box35051_12_gram11_right : Option (Grid 11) := box35051_12_gram11_rightRows.map Grid.ofRows
private theorem box35051_12_gram11_right_eq : splitChild? row35051Orientation.signs box35051_12_gram11_run8 0 0 5 9 (-125243122861796) true = box35051_12_gram11_right := by decide +kernel

private theorem box35051_12_gram12_run : box35051_12_gram11_left.bind (run row35051Orientation.signs 0 0x0) = box35051_12_gram11_left :=
  run_from_zero row35051Orientation.signs 0 box35051_12_gram11_left

private def box35051_12_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_12_gram11_left 0 0 1 9 (49870433304182) false).map Grid.toRows)
private def box35051_12_gram12_left : Option (Grid 11) := box35051_12_gram12_leftRows.map Grid.ofRows
private theorem box35051_12_gram12_left_eq : splitChild? row35051Orientation.signs box35051_12_gram11_left 0 0 1 9 (49870433304182) false = box35051_12_gram12_left := by decide +kernel

private def box35051_12_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_12_gram11_left 0 0 1 9 (49870433304182) true).map Grid.toRows)
private def box35051_12_gram12_right : Option (Grid 11) := box35051_12_gram12_rightRows.map Grid.ofRows
private theorem box35051_12_gram12_right_eq : splitChild? row35051Orientation.signs box35051_12_gram11_left 0 0 1 9 (49870433304182) true = box35051_12_gram12_right := by decide +kernel

private def box35051_12_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram12_left.bind (run row35051Orientation.signs 8 0xa398a0548193a08391434391809150419031403181939143549143919143439185318194918484919041))).map Grid.toRows)
private def box35051_12_gram13_run0 : Option (Grid 11) := box35051_12_gram13_run0Rows.map Grid.ofRows
private theorem box35051_12_gram13_run0_eq : (box35051_12_gram12_left.bind (run row35051Orientation.signs 8 0xa398a0548193a08391434391809150419031403181939143549143919143439185318194918484919041)) = box35051_12_gram13_run0 := by decide +kernel

private def box35051_12_gram13_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram13_run0.bind (run row35051Orientation.signs 8 0xa398a0548193a083914343918091504190314031819391435491))).map Grid.toRows)
private def box35051_12_gram13_run8 : Option (Grid 11) := box35051_12_gram13_run8Rows.map Grid.ofRows
private theorem box35051_12_gram13_run8_eq : (box35051_12_gram13_run0.bind (run row35051Orientation.signs 8 0xa398a0548193a083914343918091504190314031819391435491)) = box35051_12_gram13_run8 := by decide +kernel

private def box35051_12_gram13_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram13_run8.bind (run row35051Orientation.signs 5 0xa398a0548193a0839143))).map Grid.toRows)
private def box35051_12_gram13_run16 : Option (Grid 11) := box35051_12_gram13_run16Rows.map Grid.ofRows
private theorem box35051_12_gram13_run16_eq : (box35051_12_gram13_run8.bind (run row35051Orientation.signs 5 0xa398a0548193a0839143)) = box35051_12_gram13_run16 := by decide +kernel

private theorem box35051_12_gram13_run : box35051_12_gram12_left.bind (run row35051Orientation.signs 21 0xa398a0548193a08391434391809150419031403181939143549143919143439185318194918484919041) = box35051_12_gram13_run16 :=
  run_from_eq row35051Orientation.signs 8 13 0xa398a0548193a08391434391809150419031403181939143549143919143439185318194918484919041 box35051_12_gram13_run0_eq (run_from_eq row35051Orientation.signs 8 5 0xa398a0548193a083914343918091504190314031819391435491 box35051_12_gram13_run8_eq (box35051_12_gram13_run16_eq))

private def box35051_12_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_12_gram13_run16 0 0 5 9 (-137670265682879) false).map Grid.toRows)
private def box35051_12_gram13_left : Option (Grid 11) := box35051_12_gram13_leftRows.map Grid.ofRows
private theorem box35051_12_gram13_left_eq : splitChild? row35051Orientation.signs box35051_12_gram13_run16 0 0 5 9 (-137670265682879) false = box35051_12_gram13_left := by decide +kernel

private def box35051_12_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_12_gram13_run16 0 0 5 9 (-137670265682879) true).map Grid.toRows)
private def box35051_12_gram13_right : Option (Grid 11) := box35051_12_gram13_rightRows.map Grid.ofRows
private theorem box35051_12_gram13_right_eq : splitChild? row35051Orientation.signs box35051_12_gram13_run16 0 0 5 9 (-137670265682879) true = box35051_12_gram13_right := by decide +kernel

private def box35051_12_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram13_left.bind (run row35051Orientation.signs 8 0xa0747092a08297429281429021909280824042a7a2638261a480428021803210a386a695a0918261a9802180a186a695a054a083869180918261504190314031a4802180a940823086956195a0548493914354914391809150919031a480))).map Grid.toRows)
private def box35051_12_gram14_run0 : Option (Grid 11) := box35051_12_gram14_run0Rows.map Grid.ofRows
private theorem box35051_12_gram14_run0_eq : (box35051_12_gram13_left.bind (run row35051Orientation.signs 8 0xa0747092a08297429281429021909280824042a7a2638261a480428021803210a386a695a0918261a9802180a186a695a054a083869180918261504190314031a4802180a940823086956195a0548493914354914391809150919031a480)) = box35051_12_gram14_run0 := by decide +kernel

private def box35051_12_gram14_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram14_run0.bind (run row35051Orientation.signs 8 0xa0747092a08297429281429021909280824042a7a2638261a480428021803210a386a695a0918261a9802180a186a695a054a083869180918261504190314031a4802180a940823086956195a054))).map Grid.toRows)
private def box35051_12_gram14_run8 : Option (Grid 11) := box35051_12_gram14_run8Rows.map Grid.ofRows
private theorem box35051_12_gram14_run8_eq : (box35051_12_gram14_run0.bind (run row35051Orientation.signs 8 0xa0747092a08297429281429021909280824042a7a2638261a480428021803210a386a695a0918261a9802180a186a695a054a083869180918261504190314031a4802180a940823086956195a054)) = box35051_12_gram14_run8 := by decide +kernel

private def box35051_12_gram14_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram14_run8.bind (run row35051Orientation.signs 8 0xa0747092a08297429281429021909280824042a7a2638261a480428021803210a386a695a0918261a9802180a186a695a054a08386918091826150419031))).map Grid.toRows)
private def box35051_12_gram14_run16 : Option (Grid 11) := box35051_12_gram14_run16Rows.map Grid.ofRows
private theorem box35051_12_gram14_run16_eq : (box35051_12_gram14_run8.bind (run row35051Orientation.signs 8 0xa0747092a08297429281429021909280824042a7a2638261a480428021803210a386a695a0918261a9802180a186a695a054a08386918091826150419031)) = box35051_12_gram14_run16 := by decide +kernel

private def box35051_12_gram14_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram14_run16.bind (run row35051Orientation.signs 8 0xa0747092a08297429281429021909280824042a7a2638261a480428021803210a386a695a0918261a9802180a186))).map Grid.toRows)
private def box35051_12_gram14_run24 : Option (Grid 11) := box35051_12_gram14_run24Rows.map Grid.ofRows
private theorem box35051_12_gram14_run24_eq : (box35051_12_gram14_run16.bind (run row35051Orientation.signs 8 0xa0747092a08297429281429021909280824042a7a2638261a480428021803210a386a695a0918261a9802180a186)) = box35051_12_gram14_run24 := by decide +kernel

private def box35051_12_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram14_run24.bind (run row35051Orientation.signs 8 0xa0747092a08297429281429021909280824042a7a2638261a48042802180))).map Grid.toRows)
private def box35051_12_gram14_run32 : Option (Grid 11) := box35051_12_gram14_run32Rows.map Grid.ofRows
private theorem box35051_12_gram14_run32_eq : (box35051_12_gram14_run24.bind (run row35051Orientation.signs 8 0xa0747092a08297429281429021909280824042a7a2638261a48042802180)) = box35051_12_gram14_run32 := by decide +kernel

private def box35051_12_gram14_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram14_run32.bind (run row35051Orientation.signs 7 0xa0747092a0829742928142902190))).map Grid.toRows)
private def box35051_12_gram14_run40 : Option (Grid 11) := box35051_12_gram14_run40Rows.map Grid.ofRows
private theorem box35051_12_gram14_run40_eq : (box35051_12_gram14_run32.bind (run row35051Orientation.signs 7 0xa0747092a0829742928142902190)) = box35051_12_gram14_run40 := by decide +kernel

private theorem box35051_12_gram14_run : box35051_12_gram13_left.bind (run row35051Orientation.signs 47 0xa0747092a08297429281429021909280824042a7a2638261a480428021803210a386a695a0918261a9802180a186a695a054a083869180918261504190314031a4802180a940823086956195a0548493914354914391809150919031a480) = box35051_12_gram14_run40 :=
  run_from_eq row35051Orientation.signs 8 39 0xa0747092a08297429281429021909280824042a7a2638261a480428021803210a386a695a0918261a9802180a186a695a054a083869180918261504190314031a4802180a940823086956195a0548493914354914391809150919031a480 box35051_12_gram14_run0_eq (run_from_eq row35051Orientation.signs 8 31 0xa0747092a08297429281429021909280824042a7a2638261a480428021803210a386a695a0918261a9802180a186a695a054a083869180918261504190314031a4802180a940823086956195a054 box35051_12_gram14_run8_eq (run_from_eq row35051Orientation.signs 8 23 0xa0747092a08297429281429021909280824042a7a2638261a480428021803210a386a695a0918261a9802180a186a695a054a08386918091826150419031 box35051_12_gram14_run16_eq (run_from_eq row35051Orientation.signs 8 15 0xa0747092a08297429281429021909280824042a7a2638261a480428021803210a386a695a0918261a9802180a186 box35051_12_gram14_run24_eq (run_from_eq row35051Orientation.signs 8 7 0xa0747092a08297429281429021909280824042a7a2638261a48042802180 box35051_12_gram14_run32_eq (box35051_12_gram14_run40_eq)))))

def box35051_12_gram14 : Tree 11 := .close 47 0xa0747092a08297429281429021909280824042a7a2638261a480428021803210a386a695a0918261a9802180a186a695a054a083869180918261504190314031a4802180a940823086956195a0548493914354914391809150919031a480
private theorem box35051_12_gram14_checked : box35051_12_gram14.checkToFrom row35051Orientation.signs (fun _ => false) box35051_12_gram13_left = true :=
  Tree.checkToFrom_close_eq box35051_12_gram14_run (by decide +kernel)

private def box35051_12_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram13_right.bind (run row35051Orientation.signs 8 0xa274a263a6534253a4905490a48052603250a3956395a0956095a985859153915091))).map Grid.toRows)
private def box35051_12_gram15_run0 : Option (Grid 11) := box35051_12_gram15_run0Rows.map Grid.ofRows
private theorem box35051_12_gram15_run0_eq : (box35051_12_gram13_right.bind (run row35051Orientation.signs 8 0xa274a263a6534253a4905490a48052603250a3956395a0956095a985859153915091)) = box35051_12_gram15_run0 := by decide +kernel

private def box35051_12_gram15_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram15_run0.bind (run row35051Orientation.signs 8 0xa274a263a6534253a4905490a48052603250))).map Grid.toRows)
private def box35051_12_gram15_run8 : Option (Grid 11) := box35051_12_gram15_run8Rows.map Grid.ofRows
private theorem box35051_12_gram15_run8_eq : (box35051_12_gram15_run0.bind (run row35051Orientation.signs 8 0xa274a263a6534253a4905490a48052603250)) = box35051_12_gram15_run8 := by decide +kernel

private def box35051_12_gram15_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram15_run8.bind (run row35051Orientation.signs 1 0xa274))).map Grid.toRows)
private def box35051_12_gram15_run16 : Option (Grid 11) := box35051_12_gram15_run16Rows.map Grid.ofRows
private theorem box35051_12_gram15_run16_eq : (box35051_12_gram15_run8.bind (run row35051Orientation.signs 1 0xa274)) = box35051_12_gram15_run16 := by decide +kernel

private theorem box35051_12_gram15_run : box35051_12_gram13_right.bind (run row35051Orientation.signs 17 0xa274a263a6534253a4905490a48052603250a3956395a0956095a985859153915091) = box35051_12_gram15_run16 :=
  run_from_eq row35051Orientation.signs 8 9 0xa274a263a6534253a4905490a48052603250a3956395a0956095a985859153915091 box35051_12_gram15_run0_eq (run_from_eq row35051Orientation.signs 8 1 0xa274a263a6534253a4905490a48052603250 box35051_12_gram15_run8_eq (box35051_12_gram15_run16_eq))

def box35051_12_gram15 : Tree 11 := .close 17 0xa274a263a6534253a4905490a48052603250a3956395a0956095a985859153915091
private theorem box35051_12_gram15_checked : box35051_12_gram15.checkToFrom row35051Orientation.signs (fun _ => false) box35051_12_gram13_right = true :=
  Tree.checkToFrom_close_eq box35051_12_gram15_run (by decide +kernel)

def box35051_12_gram13 : Tree 11 := .split 21 0xa398a0548193a08391434391809150419031403181939143549143919143439185318194918484919041 5 9 (-137670265682879) box35051_12_gram14 box35051_12_gram15
private theorem box35051_12_gram13_checked : box35051_12_gram13.checkToFrom row35051Orientation.signs (fun _ => false) box35051_12_gram12_left = true :=
  Tree.checkToFrom_split_eq box35051_12_gram13_run box35051_12_gram13_left_eq box35051_12_gram13_right_eq box35051_12_gram14_checked box35051_12_gram15_checked

private def box35051_12_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram12_right.bind (run row35051Orientation.signs 5 0x80918230819354919031))).map Grid.toRows)
private def box35051_12_gram16_run0 : Option (Grid 11) := box35051_12_gram16_run0Rows.map Grid.ofRows
private theorem box35051_12_gram16_run0_eq : (box35051_12_gram12_right.bind (run row35051Orientation.signs 5 0x80918230819354919031)) = box35051_12_gram16_run0 := by decide +kernel

private theorem box35051_12_gram16_run : box35051_12_gram12_right.bind (run row35051Orientation.signs 5 0x80918230819354919031) = box35051_12_gram16_run0 :=
  box35051_12_gram16_run0_eq

private def box35051_12_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_12_gram16_run0 0 0 5 9 (-137670265682879) false).map Grid.toRows)
private def box35051_12_gram16_left : Option (Grid 11) := box35051_12_gram16_leftRows.map Grid.ofRows
private theorem box35051_12_gram16_left_eq : splitChild? row35051Orientation.signs box35051_12_gram16_run0 0 0 5 9 (-137670265682879) false = box35051_12_gram16_left := by decide +kernel

private def box35051_12_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_12_gram16_run0 0 0 5 9 (-137670265682879) true).map Grid.toRows)
private def box35051_12_gram16_right : Option (Grid 11) := box35051_12_gram16_rightRows.map Grid.ofRows
private theorem box35051_12_gram16_right_eq : splitChild? row35051Orientation.signs box35051_12_gram16_run0 0 0 5 9 (-137670265682879) true = box35051_12_gram16_right := by decide +kernel

private def box35051_12_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram16_left.bind (run row35051Orientation.signs 8 0x8261218082612180a98382612180a386a695a98382612180a3868261218082612180826121808261218082612180a3818261a1868691a69586956195))).map Grid.toRows)
private def box35051_12_gram17_run0 : Option (Grid 11) := box35051_12_gram17_run0Rows.map Grid.ofRows
private theorem box35051_12_gram17_run0_eq : (box35051_12_gram16_left.bind (run row35051Orientation.signs 8 0x8261218082612180a98382612180a386a695a98382612180a3868261218082612180826121808261218082612180a3818261a1868691a69586956195)) = box35051_12_gram17_run0 := by decide +kernel

private def box35051_12_gram17_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram17_run0.bind (run row35051Orientation.signs 8 0x8261218082612180a98382612180a386a695a98382612180a386826121808261218082612180826121808261))).map Grid.toRows)
private def box35051_12_gram17_run8 : Option (Grid 11) := box35051_12_gram17_run8Rows.map Grid.ofRows
private theorem box35051_12_gram17_run8_eq : (box35051_12_gram17_run0.bind (run row35051Orientation.signs 8 0x8261218082612180a98382612180a386a695a98382612180a386826121808261218082612180826121808261)) = box35051_12_gram17_run8 := by decide +kernel

private def box35051_12_gram17_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram17_run8.bind (run row35051Orientation.signs 8 0x8261218082612180a98382612180a386a695a98382612180a3868261))).map Grid.toRows)
private def box35051_12_gram17_run16 : Option (Grid 11) := box35051_12_gram17_run16Rows.map Grid.ofRows
private theorem box35051_12_gram17_run16_eq : (box35051_12_gram17_run8.bind (run row35051Orientation.signs 8 0x8261218082612180a98382612180a386a695a98382612180a3868261)) = box35051_12_gram17_run16 := by decide +kernel

private def box35051_12_gram17_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram17_run16.bind (run row35051Orientation.signs 6 0x8261218082612180a9838261))).map Grid.toRows)
private def box35051_12_gram17_run24 : Option (Grid 11) := box35051_12_gram17_run24Rows.map Grid.ofRows
private theorem box35051_12_gram17_run24_eq : (box35051_12_gram17_run16.bind (run row35051Orientation.signs 6 0x8261218082612180a9838261)) = box35051_12_gram17_run24 := by decide +kernel

private theorem box35051_12_gram17_run : box35051_12_gram16_left.bind (run row35051Orientation.signs 30 0x8261218082612180a98382612180a386a695a98382612180a3868261218082612180826121808261218082612180a3818261a1868691a69586956195) = box35051_12_gram17_run24 :=
  run_from_eq row35051Orientation.signs 8 22 0x8261218082612180a98382612180a386a695a98382612180a3868261218082612180826121808261218082612180a3818261a1868691a69586956195 box35051_12_gram17_run0_eq (run_from_eq row35051Orientation.signs 8 14 0x8261218082612180a98382612180a386a695a98382612180a386826121808261218082612180826121808261 box35051_12_gram17_run8_eq (run_from_eq row35051Orientation.signs 8 6 0x8261218082612180a98382612180a386a695a98382612180a3868261 box35051_12_gram17_run16_eq (box35051_12_gram17_run24_eq)))

private def box35051_12_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_12_gram17_run24 0 0 1 9 (56542931642807) false).map Grid.toRows)
private def box35051_12_gram17_left : Option (Grid 11) := box35051_12_gram17_leftRows.map Grid.ofRows
private theorem box35051_12_gram17_left_eq : splitChild? row35051Orientation.signs box35051_12_gram17_run24 0 0 1 9 (56542931642807) false = box35051_12_gram17_left := by decide +kernel

private def box35051_12_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_12_gram17_run24 0 0 1 9 (56542931642807) true).map Grid.toRows)
private def box35051_12_gram17_right : Option (Grid 11) := box35051_12_gram17_rightRows.map Grid.ofRows
private theorem box35051_12_gram17_right_eq : splitChild? row35051Orientation.signs box35051_12_gram17_run24 0 0 1 9 (56542931642807) true = box35051_12_gram17_right := by decide +kernel

private def box35051_12_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram17_left.bind (run row35051Orientation.signs 8 0xa9833210a386a6532180a38682614280218080918261403184938193a08386914391809150919031))).map Grid.toRows)
private def box35051_12_gram18_run0 : Option (Grid 11) := box35051_12_gram18_run0Rows.map Grid.ofRows
private theorem box35051_12_gram18_run0_eq : (box35051_12_gram17_left.bind (run row35051Orientation.signs 8 0xa9833210a386a6532180a38682614280218080918261403184938193a08386914391809150919031)) = box35051_12_gram18_run0 := by decide +kernel

private def box35051_12_gram18_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram18_run0.bind (run row35051Orientation.signs 8 0xa9833210a386a6532180a386826142802180809182614031))).map Grid.toRows)
private def box35051_12_gram18_run8 : Option (Grid 11) := box35051_12_gram18_run8Rows.map Grid.ofRows
private theorem box35051_12_gram18_run8_eq : (box35051_12_gram18_run0.bind (run row35051Orientation.signs 8 0xa9833210a386a6532180a386826142802180809182614031)) = box35051_12_gram18_run8 := by decide +kernel

private def box35051_12_gram18_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram18_run8.bind (run row35051Orientation.signs 4 0xa9833210a386a653))).map Grid.toRows)
private def box35051_12_gram18_run16 : Option (Grid 11) := box35051_12_gram18_run16Rows.map Grid.ofRows
private theorem box35051_12_gram18_run16_eq : (box35051_12_gram18_run8.bind (run row35051Orientation.signs 4 0xa9833210a386a653)) = box35051_12_gram18_run16 := by decide +kernel

private theorem box35051_12_gram18_run : box35051_12_gram17_left.bind (run row35051Orientation.signs 20 0xa9833210a386a6532180a38682614280218080918261403184938193a08386914391809150919031) = box35051_12_gram18_run16 :=
  run_from_eq row35051Orientation.signs 8 12 0xa9833210a386a6532180a38682614280218080918261403184938193a08386914391809150919031 box35051_12_gram18_run0_eq (run_from_eq row35051Orientation.signs 8 4 0xa9833210a386a6532180a386826142802180809182614031 box35051_12_gram18_run8_eq (box35051_12_gram18_run16_eq))

private def box35051_12_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_12_gram18_run16 0 0 5 9 (-143883837093420) false).map Grid.toRows)
private def box35051_12_gram18_left : Option (Grid 11) := box35051_12_gram18_leftRows.map Grid.ofRows
private theorem box35051_12_gram18_left_eq : splitChild? row35051Orientation.signs box35051_12_gram18_run16 0 0 5 9 (-143883837093420) false = box35051_12_gram18_left := by decide +kernel

private def box35051_12_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_12_gram18_run16 0 0 5 9 (-143883837093420) true).map Grid.toRows)
private def box35051_12_gram18_right : Option (Grid 11) := box35051_12_gram18_rightRows.map Grid.ofRows
private theorem box35051_12_gram18_right_eq : splitChild? row35051Orientation.signs box35051_12_gram18_run16 0 0 5 9 (-143883837093420) true = box35051_12_gram18_right := by decide +kernel

private def box35051_12_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram18_left.bind (run row35051Orientation.signs 8 0x40323241423121909240321042a7a263a653a45321909280824042a7a386a26386918261a480a6956195a095a95354915091))).map Grid.toRows)
private def box35051_12_gram19_run0 : Option (Grid 11) := box35051_12_gram19_run0Rows.map Grid.ofRows
private theorem box35051_12_gram19_run0_eq : (box35051_12_gram18_left.bind (run row35051Orientation.signs 8 0x40323241423121909240321042a7a263a653a45321909280824042a7a386a26386918261a480a6956195a095a95354915091)) = box35051_12_gram19_run0 := by decide +kernel

private def box35051_12_gram19_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram19_run0.bind (run row35051Orientation.signs 8 0x40323241423121909240321042a7a263a653a45321909280824042a7a386a2638691))).map Grid.toRows)
private def box35051_12_gram19_run8 : Option (Grid 11) := box35051_12_gram19_run8Rows.map Grid.ofRows
private theorem box35051_12_gram19_run8_eq : (box35051_12_gram19_run0.bind (run row35051Orientation.signs 8 0x40323241423121909240321042a7a263a653a45321909280824042a7a386a2638691)) = box35051_12_gram19_run8 := by decide +kernel

private def box35051_12_gram19_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram19_run8.bind (run row35051Orientation.signs 8 0x40323241423121909240321042a7a263a653))).map Grid.toRows)
private def box35051_12_gram19_run16 : Option (Grid 11) := box35051_12_gram19_run16Rows.map Grid.ofRows
private theorem box35051_12_gram19_run16_eq : (box35051_12_gram19_run8.bind (run row35051Orientation.signs 8 0x40323241423121909240321042a7a263a653)) = box35051_12_gram19_run16 := by decide +kernel

private def box35051_12_gram19_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram19_run16.bind (run row35051Orientation.signs 1 0x4032))).map Grid.toRows)
private def box35051_12_gram19_run24 : Option (Grid 11) := box35051_12_gram19_run24Rows.map Grid.ofRows
private theorem box35051_12_gram19_run24_eq : (box35051_12_gram19_run16.bind (run row35051Orientation.signs 1 0x4032)) = box35051_12_gram19_run24 := by decide +kernel

private theorem box35051_12_gram19_run : box35051_12_gram18_left.bind (run row35051Orientation.signs 25 0x40323241423121909240321042a7a263a653a45321909280824042a7a386a26386918261a480a6956195a095a95354915091) = box35051_12_gram19_run24 :=
  run_from_eq row35051Orientation.signs 8 17 0x40323241423121909240321042a7a263a653a45321909280824042a7a386a26386918261a480a6956195a095a95354915091 box35051_12_gram19_run0_eq (run_from_eq row35051Orientation.signs 8 9 0x40323241423121909240321042a7a263a653a45321909280824042a7a386a2638691 box35051_12_gram19_run8_eq (run_from_eq row35051Orientation.signs 8 1 0x40323241423121909240321042a7a263a653 box35051_12_gram19_run16_eq (box35051_12_gram19_run24_eq)))

def box35051_12_gram19 : Tree 11 := .close 25 0x40323241423121909240321042a7a263a653a45321909280824042a7a386a26386918261a480a6956195a095a95354915091
private theorem box35051_12_gram19_checked : box35051_12_gram19.checkToFrom row35051Orientation.signs (fun _ => false) box35051_12_gram18_left = true :=
  Tree.checkToFrom_close_eq box35051_12_gram19_run (by decide +kernel)

private def box35051_12_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram18_right.bind (run row35051Orientation.signs 8 0x5420509842a7a48585935493a2635263a6535391))).map Grid.toRows)
private def box35051_12_gram20_run0 : Option (Grid 11) := box35051_12_gram20_run0Rows.map Grid.ofRows
private theorem box35051_12_gram20_run0_eq : (box35051_12_gram18_right.bind (run row35051Orientation.signs 8 0x5420509842a7a48585935493a2635263a6535391)) = box35051_12_gram20_run0 := by decide +kernel

private def box35051_12_gram20_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram20_run0.bind (run row35051Orientation.signs 2 0x54205098))).map Grid.toRows)
private def box35051_12_gram20_run8 : Option (Grid 11) := box35051_12_gram20_run8Rows.map Grid.ofRows
private theorem box35051_12_gram20_run8_eq : (box35051_12_gram20_run0.bind (run row35051Orientation.signs 2 0x54205098)) = box35051_12_gram20_run8 := by decide +kernel

private theorem box35051_12_gram20_run : box35051_12_gram18_right.bind (run row35051Orientation.signs 10 0x5420509842a7a48585935493a2635263a6535391) = box35051_12_gram20_run8 :=
  run_from_eq row35051Orientation.signs 8 2 0x5420509842a7a48585935493a2635263a6535391 box35051_12_gram20_run0_eq (box35051_12_gram20_run8_eq)

def box35051_12_gram20 : Tree 11 := .close 10 0x5420509842a7a48585935493a2635263a6535391
private theorem box35051_12_gram20_checked : box35051_12_gram20.checkToFrom row35051Orientation.signs (fun _ => false) box35051_12_gram18_right = true :=
  Tree.checkToFrom_close_eq box35051_12_gram20_run (by decide +kernel)

def box35051_12_gram18 : Tree 11 := .split 20 0xa9833210a386a6532180a38682614280218080918261403184938193a08386914391809150919031 5 9 (-143883837093420) box35051_12_gram19 box35051_12_gram20
private theorem box35051_12_gram18_checked : box35051_12_gram18.checkToFrom row35051Orientation.signs (fun _ => false) box35051_12_gram17_left = true :=
  Tree.checkToFrom_split_eq box35051_12_gram18_run box35051_12_gram18_left_eq box35051_12_gram18_right_eq box35051_12_gram19_checked box35051_12_gram20_checked

private def box35051_12_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram17_right.bind (run row35051Orientation.signs 8 0xa0747092a082974242312180924082408230321042a7a263a653a4539281219092808240321042a7a386a263a653a4538261428021803210a386a69586918491809182614031a98021806195a0548193a0835491439180915091826190312180))).map Grid.toRows)
private def box35051_12_gram21_run0 : Option (Grid 11) := box35051_12_gram21_run0Rows.map Grid.ofRows
private theorem box35051_12_gram21_run0_eq : (box35051_12_gram17_right.bind (run row35051Orientation.signs 8 0xa0747092a082974242312180924082408230321042a7a263a653a4539281219092808240321042a7a386a263a653a4538261428021803210a386a69586918491809182614031a98021806195a0548193a0835491439180915091826190312180)) = box35051_12_gram21_run0 := by decide +kernel

private def box35051_12_gram21_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram21_run0.bind (run row35051Orientation.signs 8 0xa0747092a082974242312180924082408230321042a7a263a653a4539281219092808240321042a7a386a263a653a4538261428021803210a386a69586918491809182614031a98021806195a0548193))).map Grid.toRows)
private def box35051_12_gram21_run8 : Option (Grid 11) := box35051_12_gram21_run8Rows.map Grid.ofRows
private theorem box35051_12_gram21_run8_eq : (box35051_12_gram21_run0.bind (run row35051Orientation.signs 8 0xa0747092a082974242312180924082408230321042a7a263a653a4539281219092808240321042a7a386a263a653a4538261428021803210a386a69586918491809182614031a98021806195a0548193)) = box35051_12_gram21_run8 := by decide +kernel

private def box35051_12_gram21_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram21_run8.bind (run row35051Orientation.signs 8 0xa0747092a082974242312180924082408230321042a7a263a653a4539281219092808240321042a7a386a263a653a4538261428021803210a386a69586918491))).map Grid.toRows)
private def box35051_12_gram21_run16 : Option (Grid 11) := box35051_12_gram21_run16Rows.map Grid.ofRows
private theorem box35051_12_gram21_run16_eq : (box35051_12_gram21_run8.bind (run row35051Orientation.signs 8 0xa0747092a082974242312180924082408230321042a7a263a653a4539281219092808240321042a7a386a263a653a4538261428021803210a386a69586918491)) = box35051_12_gram21_run16 := by decide +kernel

private def box35051_12_gram21_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram21_run16.bind (run row35051Orientation.signs 8 0xa0747092a082974242312180924082408230321042a7a263a653a4539281219092808240321042a7a386a263a653a453))).map Grid.toRows)
private def box35051_12_gram21_run24 : Option (Grid 11) := box35051_12_gram21_run24Rows.map Grid.ofRows
private theorem box35051_12_gram21_run24_eq : (box35051_12_gram21_run16.bind (run row35051Orientation.signs 8 0xa0747092a082974242312180924082408230321042a7a263a653a4539281219092808240321042a7a386a263a653a453)) = box35051_12_gram21_run24 := by decide +kernel

private def box35051_12_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram21_run24.bind (run row35051Orientation.signs 8 0xa0747092a082974242312180924082408230321042a7a263a653a45392812190))).map Grid.toRows)
private def box35051_12_gram21_run32 : Option (Grid 11) := box35051_12_gram21_run32Rows.map Grid.ofRows
private theorem box35051_12_gram21_run32_eq : (box35051_12_gram21_run24.bind (run row35051Orientation.signs 8 0xa0747092a082974242312180924082408230321042a7a263a653a45392812190)) = box35051_12_gram21_run32 := by decide +kernel

private def box35051_12_gram21_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram21_run32.bind (run row35051Orientation.signs 8 0xa0747092a08297424231218092408240))).map Grid.toRows)
private def box35051_12_gram21_run40 : Option (Grid 11) := box35051_12_gram21_run40Rows.map Grid.ofRows
private theorem box35051_12_gram21_run40_eq : (box35051_12_gram21_run32.bind (run row35051Orientation.signs 8 0xa0747092a08297424231218092408240)) = box35051_12_gram21_run40 := by decide +kernel

private theorem box35051_12_gram21_run : box35051_12_gram17_right.bind (run row35051Orientation.signs 48 0xa0747092a082974242312180924082408230321042a7a263a653a4539281219092808240321042a7a386a263a653a4538261428021803210a386a69586918491809182614031a98021806195a0548193a0835491439180915091826190312180) = box35051_12_gram21_run40 :=
  run_from_eq row35051Orientation.signs 8 40 0xa0747092a082974242312180924082408230321042a7a263a653a4539281219092808240321042a7a386a263a653a4538261428021803210a386a69586918491809182614031a98021806195a0548193a0835491439180915091826190312180 box35051_12_gram21_run0_eq (run_from_eq row35051Orientation.signs 8 32 0xa0747092a082974242312180924082408230321042a7a263a653a4539281219092808240321042a7a386a263a653a4538261428021803210a386a69586918491809182614031a98021806195a0548193 box35051_12_gram21_run8_eq (run_from_eq row35051Orientation.signs 8 24 0xa0747092a082974242312180924082408230321042a7a263a653a4539281219092808240321042a7a386a263a653a4538261428021803210a386a69586918491 box35051_12_gram21_run16_eq (run_from_eq row35051Orientation.signs 8 16 0xa0747092a082974242312180924082408230321042a7a263a653a4539281219092808240321042a7a386a263a653a453 box35051_12_gram21_run24_eq (run_from_eq row35051Orientation.signs 8 8 0xa0747092a082974242312180924082408230321042a7a263a653a45392812190 box35051_12_gram21_run32_eq (box35051_12_gram21_run40_eq)))))

def box35051_12_gram21 : Tree 11 := .close 48 0xa0747092a082974242312180924082408230321042a7a263a653a4539281219092808240321042a7a386a263a653a4538261428021803210a386a69586918491809182614031a98021806195a0548193a0835491439180915091826190312180
private theorem box35051_12_gram21_checked : box35051_12_gram21.checkToFrom row35051Orientation.signs (fun _ => false) box35051_12_gram17_right = true :=
  Tree.checkToFrom_close_eq box35051_12_gram21_run (by decide +kernel)

def box35051_12_gram17 : Tree 11 := .split 30 0x8261218082612180a98382612180a386a695a98382612180a3868261218082612180826121808261218082612180a3818261a1868691a69586956195 1 9 (56542931642807) box35051_12_gram18 box35051_12_gram21
private theorem box35051_12_gram17_checked : box35051_12_gram17.checkToFrom row35051Orientation.signs (fun _ => false) box35051_12_gram16_left = true :=
  Tree.checkToFrom_split_eq box35051_12_gram17_run box35051_12_gram17_left_eq box35051_12_gram17_right_eq box35051_12_gram18_checked box35051_12_gram21_checked

private def box35051_12_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram16_right.bind (run row35051Orientation.signs 8 0xa274a263a653a472a480425032505420541042a7a3868695a095a985a2635263a653a453859150915031a386a6958695a3956395a985859354935391))).map Grid.toRows)
private def box35051_12_gram22_run0 : Option (Grid 11) := box35051_12_gram22_run0Rows.map Grid.ofRows
private theorem box35051_12_gram22_run0_eq : (box35051_12_gram16_right.bind (run row35051Orientation.signs 8 0xa274a263a653a472a480425032505420541042a7a3868695a095a985a2635263a653a453859150915031a386a6958695a3956395a985859354935391)) = box35051_12_gram22_run0 := by decide +kernel

private def box35051_12_gram22_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram22_run0.bind (run row35051Orientation.signs 8 0xa274a263a653a472a480425032505420541042a7a3868695a095a985a2635263a653a453859150915031a386))).map Grid.toRows)
private def box35051_12_gram22_run8 : Option (Grid 11) := box35051_12_gram22_run8Rows.map Grid.ofRows
private theorem box35051_12_gram22_run8_eq : (box35051_12_gram22_run0.bind (run row35051Orientation.signs 8 0xa274a263a653a472a480425032505420541042a7a3868695a095a985a2635263a653a453859150915031a386)) = box35051_12_gram22_run8 := by decide +kernel

private def box35051_12_gram22_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram22_run8.bind (run row35051Orientation.signs 8 0xa274a263a653a472a480425032505420541042a7a3868695a095a985))).map Grid.toRows)
private def box35051_12_gram22_run16 : Option (Grid 11) := box35051_12_gram22_run16Rows.map Grid.ofRows
private theorem box35051_12_gram22_run16_eq : (box35051_12_gram22_run8.bind (run row35051Orientation.signs 8 0xa274a263a653a472a480425032505420541042a7a3868695a095a985)) = box35051_12_gram22_run16 := by decide +kernel

private def box35051_12_gram22_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram22_run16.bind (run row35051Orientation.signs 6 0xa274a263a653a472a4804250))).map Grid.toRows)
private def box35051_12_gram22_run24 : Option (Grid 11) := box35051_12_gram22_run24Rows.map Grid.ofRows
private theorem box35051_12_gram22_run24_eq : (box35051_12_gram22_run16.bind (run row35051Orientation.signs 6 0xa274a263a653a472a4804250)) = box35051_12_gram22_run24 := by decide +kernel

private theorem box35051_12_gram22_run : box35051_12_gram16_right.bind (run row35051Orientation.signs 30 0xa274a263a653a472a480425032505420541042a7a3868695a095a985a2635263a653a453859150915031a386a6958695a3956395a985859354935391) = box35051_12_gram22_run24 :=
  run_from_eq row35051Orientation.signs 8 22 0xa274a263a653a472a480425032505420541042a7a3868695a095a985a2635263a653a453859150915031a386a6958695a3956395a985859354935391 box35051_12_gram22_run0_eq (run_from_eq row35051Orientation.signs 8 14 0xa274a263a653a472a480425032505420541042a7a3868695a095a985a2635263a653a453859150915031a386 box35051_12_gram22_run8_eq (run_from_eq row35051Orientation.signs 8 6 0xa274a263a653a472a480425032505420541042a7a3868695a095a985 box35051_12_gram22_run16_eq (box35051_12_gram22_run24_eq)))

def box35051_12_gram22 : Tree 11 := .close 30 0xa274a263a653a472a480425032505420541042a7a3868695a095a985a2635263a653a453859150915031a386a6958695a3956395a985859354935391
private theorem box35051_12_gram22_checked : box35051_12_gram22.checkToFrom row35051Orientation.signs (fun _ => false) box35051_12_gram16_right = true :=
  Tree.checkToFrom_close_eq box35051_12_gram22_run (by decide +kernel)

def box35051_12_gram16 : Tree 11 := .split 5 0x80918230819354919031 5 9 (-137670265682879) box35051_12_gram17 box35051_12_gram22
private theorem box35051_12_gram16_checked : box35051_12_gram16.checkToFrom row35051Orientation.signs (fun _ => false) box35051_12_gram12_right = true :=
  Tree.checkToFrom_split_eq box35051_12_gram16_run box35051_12_gram16_left_eq box35051_12_gram16_right_eq box35051_12_gram17_checked box35051_12_gram22_checked

def box35051_12_gram12 : Tree 11 := .split 0 0x0 1 9 (49870433304182) box35051_12_gram13 box35051_12_gram16
private theorem box35051_12_gram12_checked : box35051_12_gram12.checkToFrom row35051Orientation.signs (fun _ => false) box35051_12_gram11_left = true :=
  Tree.checkToFrom_split_eq box35051_12_gram12_run box35051_12_gram12_left_eq box35051_12_gram12_right_eq box35051_12_gram13_checked box35051_12_gram16_checked

private def box35051_12_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram11_right.bind (run row35051Orientation.signs 8 0xa47242a7a253425052969250325052965341504154909250a398a985854150415490504154915490a480a095a9855091503185935391))).map Grid.toRows)
private def box35051_12_gram23_run0 : Option (Grid 11) := box35051_12_gram23_run0Rows.map Grid.ofRows
private theorem box35051_12_gram23_run0_eq : (box35051_12_gram11_right.bind (run row35051Orientation.signs 8 0xa47242a7a253425052969250325052965341504154909250a398a985854150415490504154915490a480a095a9855091503185935391)) = box35051_12_gram23_run0 := by decide +kernel

private def box35051_12_gram23_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram23_run0.bind (run row35051Orientation.signs 8 0xa47242a7a253425052969250325052965341504154909250a398a98585415041549050415491))).map Grid.toRows)
private def box35051_12_gram23_run8 : Option (Grid 11) := box35051_12_gram23_run8Rows.map Grid.ofRows
private theorem box35051_12_gram23_run8_eq : (box35051_12_gram23_run0.bind (run row35051Orientation.signs 8 0xa47242a7a253425052969250325052965341504154909250a398a98585415041549050415491)) = box35051_12_gram23_run8 := by decide +kernel

private def box35051_12_gram23_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram23_run8.bind (run row35051Orientation.signs 8 0xa47242a7a25342505296925032505296534150415490))).map Grid.toRows)
private def box35051_12_gram23_run16 : Option (Grid 11) := box35051_12_gram23_run16Rows.map Grid.ofRows
private theorem box35051_12_gram23_run16_eq : (box35051_12_gram23_run8.bind (run row35051Orientation.signs 8 0xa47242a7a25342505296925032505296534150415490)) = box35051_12_gram23_run16 := by decide +kernel

private def box35051_12_gram23_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram23_run16.bind (run row35051Orientation.signs 3 0xa47242a7a253))).map Grid.toRows)
private def box35051_12_gram23_run24 : Option (Grid 11) := box35051_12_gram23_run24Rows.map Grid.ofRows
private theorem box35051_12_gram23_run24_eq : (box35051_12_gram23_run16.bind (run row35051Orientation.signs 3 0xa47242a7a253)) = box35051_12_gram23_run24 := by decide +kernel

private theorem box35051_12_gram23_run : box35051_12_gram11_right.bind (run row35051Orientation.signs 27 0xa47242a7a253425052969250325052965341504154909250a398a985854150415490504154915490a480a095a9855091503185935391) = box35051_12_gram23_run24 :=
  run_from_eq row35051Orientation.signs 8 19 0xa47242a7a253425052969250325052965341504154909250a398a985854150415490504154915490a480a095a9855091503185935391 box35051_12_gram23_run0_eq (run_from_eq row35051Orientation.signs 8 11 0xa47242a7a253425052969250325052965341504154909250a398a98585415041549050415491 box35051_12_gram23_run8_eq (run_from_eq row35051Orientation.signs 8 3 0xa47242a7a25342505296925032505296534150415490 box35051_12_gram23_run16_eq (box35051_12_gram23_run24_eq)))

private def box35051_12_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_12_gram23_run24 0 0 1 9 (49870433304182) false).map Grid.toRows)
private def box35051_12_gram23_left : Option (Grid 11) := box35051_12_gram23_leftRows.map Grid.ofRows
private theorem box35051_12_gram23_left_eq : splitChild? row35051Orientation.signs box35051_12_gram23_run24 0 0 1 9 (49870433304182) false = box35051_12_gram23_left := by decide +kernel

private def box35051_12_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_12_gram23_run24 0 0 1 9 (49870433304182) true).map Grid.toRows)
private def box35051_12_gram23_right : Option (Grid 11) := box35051_12_gram23_rightRows.map Grid.ofRows
private theorem box35051_12_gram23_right_eq : splitChild? row35051Orientation.signs box35051_12_gram23_run24 0 0 1 9 (49870433304182) true = box35051_12_gram23_right := by decide +kernel

private def box35051_12_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram23_left.bind (run row35051Orientation.signs 8 0xa274a253a472a481534142503250a19581945491439150919041a190))).map Grid.toRows)
private def box35051_12_gram24_run0 : Option (Grid 11) := box35051_12_gram24_run0Rows.map Grid.ofRows
private theorem box35051_12_gram24_run0_eq : (box35051_12_gram23_left.bind (run row35051Orientation.signs 8 0xa274a253a472a481534142503250a19581945491439150919041a190)) = box35051_12_gram24_run0 := by decide +kernel

private def box35051_12_gram24_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram24_run0.bind (run row35051Orientation.signs 6 0xa274a253a472a48153414250))).map Grid.toRows)
private def box35051_12_gram24_run8 : Option (Grid 11) := box35051_12_gram24_run8Rows.map Grid.ofRows
private theorem box35051_12_gram24_run8_eq : (box35051_12_gram24_run0.bind (run row35051Orientation.signs 6 0xa274a253a472a48153414250)) = box35051_12_gram24_run8 := by decide +kernel

private theorem box35051_12_gram24_run : box35051_12_gram23_left.bind (run row35051Orientation.signs 14 0xa274a253a472a481534142503250a19581945491439150919041a190) = box35051_12_gram24_run8 :=
  run_from_eq row35051Orientation.signs 8 6 0xa274a253a472a481534142503250a19581945491439150919041a190 box35051_12_gram24_run0_eq (box35051_12_gram24_run8_eq)

def box35051_12_gram24 : Tree 11 := .close 14 0xa274a253a472a481534142503250a19581945491439150919041a190
private theorem box35051_12_gram24_checked : box35051_12_gram24.checkToFrom row35051Orientation.signs (fun _ => false) box35051_12_gram23_left = true :=
  Tree.checkToFrom_close_eq box35051_12_gram24_run (by decide +kernel)

private def box35051_12_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram23_right.bind (run row35051Orientation.signs 8 0x82a585a4a2748254a47284918291a48192504250823042a75296a195a985a1548193a253925385915491539150919031))).map Grid.toRows)
private def box35051_12_gram25_run0 : Option (Grid 11) := box35051_12_gram25_run0Rows.map Grid.ofRows
private theorem box35051_12_gram25_run0_eq : (box35051_12_gram23_right.bind (run row35051Orientation.signs 8 0x82a585a4a2748254a47284918291a48192504250823042a75296a195a985a1548193a253925385915491539150919031)) = box35051_12_gram25_run0 := by decide +kernel

private def box35051_12_gram25_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram25_run0.bind (run row35051Orientation.signs 8 0x82a585a4a2748254a47284918291a48192504250823042a75296a195a985a154))).map Grid.toRows)
private def box35051_12_gram25_run8 : Option (Grid 11) := box35051_12_gram25_run8Rows.map Grid.ofRows
private theorem box35051_12_gram25_run8_eq : (box35051_12_gram25_run0.bind (run row35051Orientation.signs 8 0x82a585a4a2748254a47284918291a48192504250823042a75296a195a985a154)) = box35051_12_gram25_run8 := by decide +kernel

private def box35051_12_gram25_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram25_run8.bind (run row35051Orientation.signs 8 0x82a585a4a2748254a47284918291a481))).map Grid.toRows)
private def box35051_12_gram25_run16 : Option (Grid 11) := box35051_12_gram25_run16Rows.map Grid.ofRows
private theorem box35051_12_gram25_run16_eq : (box35051_12_gram25_run8.bind (run row35051Orientation.signs 8 0x82a585a4a2748254a47284918291a481)) = box35051_12_gram25_run16 := by decide +kernel

private theorem box35051_12_gram25_run : box35051_12_gram23_right.bind (run row35051Orientation.signs 24 0x82a585a4a2748254a47284918291a48192504250823042a75296a195a985a1548193a253925385915491539150919031) = box35051_12_gram25_run16 :=
  run_from_eq row35051Orientation.signs 8 16 0x82a585a4a2748254a47284918291a48192504250823042a75296a195a985a1548193a253925385915491539150919031 box35051_12_gram25_run0_eq (run_from_eq row35051Orientation.signs 8 8 0x82a585a4a2748254a47284918291a48192504250823042a75296a195a985a154 box35051_12_gram25_run8_eq (box35051_12_gram25_run16_eq))

def box35051_12_gram25 : Tree 11 := .close 24 0x82a585a4a2748254a47284918291a48192504250823042a75296a195a985a1548193a253925385915491539150919031
private theorem box35051_12_gram25_checked : box35051_12_gram25.checkToFrom row35051Orientation.signs (fun _ => false) box35051_12_gram23_right = true :=
  Tree.checkToFrom_close_eq box35051_12_gram25_run (by decide +kernel)

def box35051_12_gram23 : Tree 11 := .split 27 0xa47242a7a253425052969250325052965341504154909250a398a985854150415490504154915490a480a095a9855091503185935391 1 9 (49870433304182) box35051_12_gram24 box35051_12_gram25
private theorem box35051_12_gram23_checked : box35051_12_gram23.checkToFrom row35051Orientation.signs (fun _ => false) box35051_12_gram11_right = true :=
  Tree.checkToFrom_split_eq box35051_12_gram23_run box35051_12_gram23_left_eq box35051_12_gram23_right_eq box35051_12_gram24_checked box35051_12_gram25_checked

def box35051_12_gram11 : Tree 11 := .split 14 0x804140318193a0838491439180919184849381934391918484919041 5 9 (-125243122861796) box35051_12_gram12 box35051_12_gram23
private theorem box35051_12_gram11_checked : box35051_12_gram11.checkToFrom row35051Orientation.signs (fun _ => false) box35051_12_gram10_left = true :=
  Tree.checkToFrom_split_eq box35051_12_gram11_run box35051_12_gram11_left_eq box35051_12_gram11_right_eq box35051_12_gram12_checked box35051_12_gram23_checked

private theorem box35051_12_gram26_run : box35051_12_gram10_right.bind (run row35051Orientation.signs 0 0x0) = box35051_12_gram10_right :=
  run_from_zero row35051Orientation.signs 0 box35051_12_gram10_right

private def box35051_12_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_12_gram10_right 0 0 5 9 (-125243122861796) false).map Grid.toRows)
private def box35051_12_gram26_left : Option (Grid 11) := box35051_12_gram26_leftRows.map Grid.ofRows
private theorem box35051_12_gram26_left_eq : splitChild? row35051Orientation.signs box35051_12_gram10_right 0 0 5 9 (-125243122861796) false = box35051_12_gram26_left := by decide +kernel

private def box35051_12_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_12_gram10_right 0 0 5 9 (-125243122861796) true).map Grid.toRows)
private def box35051_12_gram26_right : Option (Grid 11) := box35051_12_gram26_rightRows.map Grid.ofRows
private theorem box35051_12_gram26_right_eq : splitChild? row35051Orientation.signs box35051_12_gram10_right 0 0 5 9 (-125243122861796) true = box35051_12_gram26_right := by decide +kernel

private theorem box35051_12_gram27_run : box35051_12_gram26_left.bind (run row35051Orientation.signs 0 0x0) = box35051_12_gram26_left :=
  run_from_zero row35051Orientation.signs 0 box35051_12_gram26_left

private def box35051_12_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_12_gram26_left 0 0 1 9 (77989331548940) false).map Grid.toRows)
private def box35051_12_gram27_left : Option (Grid 11) := box35051_12_gram27_leftRows.map Grid.ofRows
private theorem box35051_12_gram27_left_eq : splitChild? row35051Orientation.signs box35051_12_gram26_left 0 0 1 9 (77989331548940) false = box35051_12_gram27_left := by decide +kernel

private def box35051_12_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_12_gram26_left 0 0 1 9 (77989331548940) true).map Grid.toRows)
private def box35051_12_gram27_right : Option (Grid 11) := box35051_12_gram27_rightRows.map Grid.ofRows
private theorem box35051_12_gram27_right_eq : splitChild? row35051Orientation.signs box35051_12_gram26_left 0 0 1 9 (77989331548940) true = box35051_12_gram27_right := by decide +kernel

private def box35051_12_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram27_left.bind (run row35051Orientation.signs 8 0x84918091403182308193439180919031))).map Grid.toRows)
private def box35051_12_gram28_run0 : Option (Grid 11) := box35051_12_gram28_run0Rows.map Grid.ofRows
private theorem box35051_12_gram28_run0_eq : (box35051_12_gram27_left.bind (run row35051Orientation.signs 8 0x84918091403182308193439180919031)) = box35051_12_gram28_run0 := by decide +kernel

private theorem box35051_12_gram28_run : box35051_12_gram27_left.bind (run row35051Orientation.signs 8 0x84918091403182308193439180919031) = box35051_12_gram28_run0 :=
  box35051_12_gram28_run0_eq

private def box35051_12_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_12_gram28_run0 0 0 5 9 (-137670265682879) false).map Grid.toRows)
private def box35051_12_gram28_left : Option (Grid 11) := box35051_12_gram28_leftRows.map Grid.ofRows
private theorem box35051_12_gram28_left_eq : splitChild? row35051Orientation.signs box35051_12_gram28_run0 0 0 5 9 (-137670265682879) false = box35051_12_gram28_left := by decide +kernel

private def box35051_12_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_12_gram28_run0 0 0 5 9 (-137670265682879) true).map Grid.toRows)
private def box35051_12_gram28_right : Option (Grid 11) := box35051_12_gram28_rightRows.map Grid.ofRows
private theorem box35051_12_gram28_right_eq : splitChild? row35051Orientation.signs box35051_12_gram28_run0 0 0 5 9 (-137670265682879) true = box35051_12_gram28_right := by decide +kernel

private def box35051_12_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram28_left.bind (run row35051Orientation.signs 8 0x705475a370925092974273419231423140315421432171902190974092405240321042a7a386a263526370927062974276423291928192314231862121908240321042a7a263a653a45332919281219092808240321042a7a386a263a653a45321903210a386a653928182612190a386a653928182612180a386a6956094a98382612180a386a695a9838691a3818261a186a695869561956453859154915091))).map Grid.toRows)
private def box35051_12_gram29_run0 : Option (Grid 11) := box35051_12_gram29_run0Rows.map Grid.ofRows
private theorem box35051_12_gram29_run0_eq : (box35051_12_gram28_left.bind (run row35051Orientation.signs 8 0x705475a370925092974273419231423140315421432171902190974092405240321042a7a386a263526370927062974276423291928192314231862121908240321042a7a263a653a45332919281219092808240321042a7a386a263a653a45321903210a386a653928182612190a386a653928182612180a386a6956094a98382612180a386a695a9838691a3818261a186a695869561956453859154915091)) = box35051_12_gram29_run0 := by decide +kernel

private def box35051_12_gram29_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram29_run0.bind (run row35051Orientation.signs 8 0x705475a370925092974273419231423140315421432171902190974092405240321042a7a386a263526370927062974276423291928192314231862121908240321042a7a263a653a45332919281219092808240321042a7a386a263a653a45321903210a386a653928182612190a386a653928182612180a386a6956094a98382612180a386a695a9838691a3818261))).map Grid.toRows)
private def box35051_12_gram29_run8 : Option (Grid 11) := box35051_12_gram29_run8Rows.map Grid.ofRows
private theorem box35051_12_gram29_run8_eq : (box35051_12_gram29_run0.bind (run row35051Orientation.signs 8 0x705475a370925092974273419231423140315421432171902190974092405240321042a7a386a263526370927062974276423291928192314231862121908240321042a7a263a653a45332919281219092808240321042a7a386a263a653a45321903210a386a653928182612190a386a653928182612180a386a6956094a98382612180a386a695a9838691a3818261)) = box35051_12_gram29_run8 := by decide +kernel

private def box35051_12_gram29_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram29_run8.bind (run row35051Orientation.signs 8 0x705475a370925092974273419231423140315421432171902190974092405240321042a7a386a263526370927062974276423291928192314231862121908240321042a7a263a653a45332919281219092808240321042a7a386a263a653a45321903210a386a653928182612190a386a653928182612180a386a6956094a983))).map Grid.toRows)
private def box35051_12_gram29_run16 : Option (Grid 11) := box35051_12_gram29_run16Rows.map Grid.ofRows
private theorem box35051_12_gram29_run16_eq : (box35051_12_gram29_run8.bind (run row35051Orientation.signs 8 0x705475a370925092974273419231423140315421432171902190974092405240321042a7a386a263526370927062974276423291928192314231862121908240321042a7a263a653a45332919281219092808240321042a7a386a263a653a45321903210a386a653928182612190a386a653928182612180a386a6956094a983)) = box35051_12_gram29_run16 := by decide +kernel

private def box35051_12_gram29_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram29_run16.bind (run row35051Orientation.signs 8 0x705475a370925092974273419231423140315421432171902190974092405240321042a7a386a263526370927062974276423291928192314231862121908240321042a7a263a653a45332919281219092808240321042a7a386a263a653a45321903210a386a653928182612190a386))).map Grid.toRows)
private def box35051_12_gram29_run24 : Option (Grid 11) := box35051_12_gram29_run24Rows.map Grid.ofRows
private theorem box35051_12_gram29_run24_eq : (box35051_12_gram29_run16.bind (run row35051Orientation.signs 8 0x705475a370925092974273419231423140315421432171902190974092405240321042a7a386a263526370927062974276423291928192314231862121908240321042a7a263a653a45332919281219092808240321042a7a386a263a653a45321903210a386a653928182612190a386)) = box35051_12_gram29_run24 := by decide +kernel

private def box35051_12_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram29_run24.bind (run row35051Orientation.signs 8 0x705475a370925092974273419231423140315421432171902190974092405240321042a7a386a263526370927062974276423291928192314231862121908240321042a7a263a653a45332919281219092808240321042a7a386a263a653a453))).map Grid.toRows)
private def box35051_12_gram29_run32 : Option (Grid 11) := box35051_12_gram29_run32Rows.map Grid.ofRows
private theorem box35051_12_gram29_run32_eq : (box35051_12_gram29_run24.bind (run row35051Orientation.signs 8 0x705475a370925092974273419231423140315421432171902190974092405240321042a7a386a263526370927062974276423291928192314231862121908240321042a7a263a653a45332919281219092808240321042a7a386a263a653a453)) = box35051_12_gram29_run32 := by decide +kernel

private def box35051_12_gram29_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram29_run32.bind (run row35051Orientation.signs 8 0x705475a370925092974273419231423140315421432171902190974092405240321042a7a386a263526370927062974276423291928192314231862121908240321042a7a263a653a453329192812190))).map Grid.toRows)
private def box35051_12_gram29_run40 : Option (Grid 11) := box35051_12_gram29_run40Rows.map Grid.ofRows
private theorem box35051_12_gram29_run40_eq : (box35051_12_gram29_run32.bind (run row35051Orientation.signs 8 0x705475a370925092974273419231423140315421432171902190974092405240321042a7a386a263526370927062974276423291928192314231862121908240321042a7a263a653a453329192812190)) = box35051_12_gram29_run40 := by decide +kernel

private def box35051_12_gram29_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram29_run40.bind (run row35051Orientation.signs 8 0x705475a370925092974273419231423140315421432171902190974092405240321042a7a386a263526370927062974276423291928192314231862121908240))).map Grid.toRows)
private def box35051_12_gram29_run48 : Option (Grid 11) := box35051_12_gram29_run48Rows.map Grid.ofRows
private theorem box35051_12_gram29_run48_eq : (box35051_12_gram29_run40.bind (run row35051Orientation.signs 8 0x705475a370925092974273419231423140315421432171902190974092405240321042a7a386a263526370927062974276423291928192314231862121908240)) = box35051_12_gram29_run48 := by decide +kernel

private def box35051_12_gram29_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram29_run48.bind (run row35051Orientation.signs 8 0x705475a370925092974273419231423140315421432171902190974092405240321042a7a386a2635263709270629742))).map Grid.toRows)
private def box35051_12_gram29_run56 : Option (Grid 11) := box35051_12_gram29_run56Rows.map Grid.ofRows
private theorem box35051_12_gram29_run56_eq : (box35051_12_gram29_run48.bind (run row35051Orientation.signs 8 0x705475a370925092974273419231423140315421432171902190974092405240321042a7a386a2635263709270629742)) = box35051_12_gram29_run56 := by decide +kernel

private def box35051_12_gram29_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram29_run56.bind (run row35051Orientation.signs 8 0x705475a370925092974273419231423140315421432171902190974092405240))).map Grid.toRows)
private def box35051_12_gram29_run64 : Option (Grid 11) := box35051_12_gram29_run64Rows.map Grid.ofRows
private theorem box35051_12_gram29_run64_eq : (box35051_12_gram29_run56.bind (run row35051Orientation.signs 8 0x705475a370925092974273419231423140315421432171902190974092405240)) = box35051_12_gram29_run64 := by decide +kernel

private def box35051_12_gram29_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram29_run64.bind (run row35051Orientation.signs 8 0x705475a3709250929742734192314231))).map Grid.toRows)
private def box35051_12_gram29_run72 : Option (Grid 11) := box35051_12_gram29_run72Rows.map Grid.ofRows
private theorem box35051_12_gram29_run72_eq : (box35051_12_gram29_run64.bind (run row35051Orientation.signs 8 0x705475a3709250929742734192314231)) = box35051_12_gram29_run72 := by decide +kernel

private theorem box35051_12_gram29_run : box35051_12_gram28_left.bind (run row35051Orientation.signs 80 0x705475a370925092974273419231423140315421432171902190974092405240321042a7a386a263526370927062974276423291928192314231862121908240321042a7a263a653a45332919281219092808240321042a7a386a263a653a45321903210a386a653928182612190a386a653928182612180a386a6956094a98382612180a386a695a9838691a3818261a186a695869561956453859154915091) = box35051_12_gram29_run72 :=
  run_from_eq row35051Orientation.signs 8 72 0x705475a370925092974273419231423140315421432171902190974092405240321042a7a386a263526370927062974276423291928192314231862121908240321042a7a263a653a45332919281219092808240321042a7a386a263a653a45321903210a386a653928182612190a386a653928182612180a386a6956094a98382612180a386a695a9838691a3818261a186a695869561956453859154915091 box35051_12_gram29_run0_eq (run_from_eq row35051Orientation.signs 8 64 0x705475a370925092974273419231423140315421432171902190974092405240321042a7a386a263526370927062974276423291928192314231862121908240321042a7a263a653a45332919281219092808240321042a7a386a263a653a45321903210a386a653928182612190a386a653928182612180a386a6956094a98382612180a386a695a9838691a3818261 box35051_12_gram29_run8_eq (run_from_eq row35051Orientation.signs 8 56 0x705475a370925092974273419231423140315421432171902190974092405240321042a7a386a263526370927062974276423291928192314231862121908240321042a7a263a653a45332919281219092808240321042a7a386a263a653a45321903210a386a653928182612190a386a653928182612180a386a6956094a983 box35051_12_gram29_run16_eq (run_from_eq row35051Orientation.signs 8 48 0x705475a370925092974273419231423140315421432171902190974092405240321042a7a386a263526370927062974276423291928192314231862121908240321042a7a263a653a45332919281219092808240321042a7a386a263a653a45321903210a386a653928182612190a386 box35051_12_gram29_run24_eq (run_from_eq row35051Orientation.signs 8 40 0x705475a370925092974273419231423140315421432171902190974092405240321042a7a386a263526370927062974276423291928192314231862121908240321042a7a263a653a45332919281219092808240321042a7a386a263a653a453 box35051_12_gram29_run32_eq (run_from_eq row35051Orientation.signs 8 32 0x705475a370925092974273419231423140315421432171902190974092405240321042a7a386a263526370927062974276423291928192314231862121908240321042a7a263a653a453329192812190 box35051_12_gram29_run40_eq (run_from_eq row35051Orientation.signs 8 24 0x705475a370925092974273419231423140315421432171902190974092405240321042a7a386a263526370927062974276423291928192314231862121908240 box35051_12_gram29_run48_eq (run_from_eq row35051Orientation.signs 8 16 0x705475a370925092974273419231423140315421432171902190974092405240321042a7a386a2635263709270629742 box35051_12_gram29_run56_eq (run_from_eq row35051Orientation.signs 8 8 0x705475a370925092974273419231423140315421432171902190974092405240 box35051_12_gram29_run64_eq (box35051_12_gram29_run72_eq)))))))))

def box35051_12_gram29 : Tree 11 := .close 80 0x705475a370925092974273419231423140315421432171902190974092405240321042a7a386a263526370927062974276423291928192314231862121908240321042a7a263a653a45332919281219092808240321042a7a386a263a653a45321903210a386a653928182612190a386a653928182612180a386a6956094a98382612180a386a695a9838691a3818261a186a695869561956453859154915091
private theorem box35051_12_gram29_checked : box35051_12_gram29.checkToFrom row35051Orientation.signs (fun _ => false) box35051_12_gram28_left = true :=
  Tree.checkToFrom_close_eq box35051_12_gram29_run (by decide +kernel)

private def box35051_12_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram28_right.bind (run row35051Orientation.signs 3 0x869561958593))).map Grid.toRows)
private def box35051_12_gram30_run0 : Option (Grid 11) := box35051_12_gram30_run0Rows.map Grid.ofRows
private theorem box35051_12_gram30_run0_eq : (box35051_12_gram28_right.bind (run row35051Orientation.signs 3 0x869561958593)) = box35051_12_gram30_run0 := by decide +kernel

private theorem box35051_12_gram30_run : box35051_12_gram28_right.bind (run row35051Orientation.signs 3 0x869561958593) = box35051_12_gram30_run0 :=
  box35051_12_gram30_run0_eq

private def box35051_12_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_12_gram30_run0 0 0 1 9 (70602380765186) false).map Grid.toRows)
private def box35051_12_gram30_left : Option (Grid 11) := box35051_12_gram30_leftRows.map Grid.ofRows
private theorem box35051_12_gram30_left_eq : splitChild? row35051Orientation.signs box35051_12_gram30_run0 0 0 1 9 (70602380765186) false = box35051_12_gram30_left := by decide +kernel

private def box35051_12_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_12_gram30_run0 0 0 1 9 (70602380765186) true).map Grid.toRows)
private def box35051_12_gram30_right : Option (Grid 11) := box35051_12_gram30_rightRows.map Grid.ofRows
private theorem box35051_12_gram30_right_eq : splitChild? row35051Orientation.signs box35051_12_gram30_run0 0 0 1 9 (70602380765186) true = box35051_12_gram30_right := by decide +kernel

private def box35051_12_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram30_left.bind (run row35051Orientation.signs 8 0x3210a9802180a09182612180a186a695a98382612180a386a695a983869184918091a381826140318230a186a6958193a0838691439180919031))).map Grid.toRows)
private def box35051_12_gram31_run0 : Option (Grid 11) := box35051_12_gram31_run0Rows.map Grid.ofRows
private theorem box35051_12_gram31_run0_eq : (box35051_12_gram30_left.bind (run row35051Orientation.signs 8 0x3210a9802180a09182612180a186a695a98382612180a386a695a983869184918091a381826140318230a186a6958193a0838691439180919031)) = box35051_12_gram31_run0 := by decide +kernel

private def box35051_12_gram31_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram31_run0.bind (run row35051Orientation.signs 8 0x3210a9802180a09182612180a186a695a98382612180a386a695a983869184918091a381826140318230))).map Grid.toRows)
private def box35051_12_gram31_run8 : Option (Grid 11) := box35051_12_gram31_run8Rows.map Grid.ofRows
private theorem box35051_12_gram31_run8_eq : (box35051_12_gram31_run0.bind (run row35051Orientation.signs 8 0x3210a9802180a09182612180a186a695a98382612180a386a695a983869184918091a381826140318230)) = box35051_12_gram31_run8 := by decide +kernel

private def box35051_12_gram31_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram31_run8.bind (run row35051Orientation.signs 8 0x3210a9802180a09182612180a186a695a98382612180a386a695))).map Grid.toRows)
private def box35051_12_gram31_run16 : Option (Grid 11) := box35051_12_gram31_run16Rows.map Grid.ofRows
private theorem box35051_12_gram31_run16_eq : (box35051_12_gram31_run8.bind (run row35051Orientation.signs 8 0x3210a9802180a09182612180a186a695a98382612180a386a695)) = box35051_12_gram31_run16 := by decide +kernel

private def box35051_12_gram31_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram31_run16.bind (run row35051Orientation.signs 5 0x3210a9802180a0918261))).map Grid.toRows)
private def box35051_12_gram31_run24 : Option (Grid 11) := box35051_12_gram31_run24Rows.map Grid.ofRows
private theorem box35051_12_gram31_run24_eq : (box35051_12_gram31_run16.bind (run row35051Orientation.signs 5 0x3210a9802180a0918261)) = box35051_12_gram31_run24 := by decide +kernel

private theorem box35051_12_gram31_run : box35051_12_gram30_left.bind (run row35051Orientation.signs 29 0x3210a9802180a09182612180a186a695a98382612180a386a695a983869184918091a381826140318230a186a6958193a0838691439180919031) = box35051_12_gram31_run24 :=
  run_from_eq row35051Orientation.signs 8 21 0x3210a9802180a09182612180a186a695a98382612180a386a695a983869184918091a381826140318230a186a6958193a0838691439180919031 box35051_12_gram31_run0_eq (run_from_eq row35051Orientation.signs 8 13 0x3210a9802180a09182612180a186a695a98382612180a386a695a983869184918091a381826140318230 box35051_12_gram31_run8_eq (run_from_eq row35051Orientation.signs 8 5 0x3210a9802180a09182612180a186a695a98382612180a386a695 box35051_12_gram31_run16_eq (box35051_12_gram31_run24_eq)))

private def box35051_12_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_12_gram31_run24 0 0 5 9 (-131456694272338) false).map Grid.toRows)
private def box35051_12_gram31_left : Option (Grid 11) := box35051_12_gram31_leftRows.map Grid.ofRows
private theorem box35051_12_gram31_left_eq : splitChild? row35051Orientation.signs box35051_12_gram31_run24 0 0 5 9 (-131456694272338) false = box35051_12_gram31_left := by decide +kernel

private def box35051_12_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_12_gram31_run24 0 0 5 9 (-131456694272338) true).map Grid.toRows)
private def box35051_12_gram31_right : Option (Grid 11) := box35051_12_gram31_rightRows.map Grid.ofRows
private theorem box35051_12_gram31_right_eq : splitChild? row35051Orientation.signs box35051_12_gram31_run24 0 0 5 9 (-131456694272338) true = box35051_12_gram31_right := by decide +kernel

private def box35051_12_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram31_left.bind (run row35051Orientation.signs 8 0x32404230321042a7a283a453324121909280824042a7a386a2638691a480a386a69586956195a09554915091))).map Grid.toRows)
private def box35051_12_gram32_run0 : Option (Grid 11) := box35051_12_gram32_run0Rows.map Grid.ofRows
private theorem box35051_12_gram32_run0_eq : (box35051_12_gram31_left.bind (run row35051Orientation.signs 8 0x32404230321042a7a283a453324121909280824042a7a386a2638691a480a386a69586956195a09554915091)) = box35051_12_gram32_run0 := by decide +kernel

private def box35051_12_gram32_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram32_run0.bind (run row35051Orientation.signs 8 0x32404230321042a7a283a453324121909280824042a7a386a2638691))).map Grid.toRows)
private def box35051_12_gram32_run8 : Option (Grid 11) := box35051_12_gram32_run8Rows.map Grid.ofRows
private theorem box35051_12_gram32_run8_eq : (box35051_12_gram32_run0.bind (run row35051Orientation.signs 8 0x32404230321042a7a283a453324121909280824042a7a386a2638691)) = box35051_12_gram32_run8 := by decide +kernel

private def box35051_12_gram32_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram32_run8.bind (run row35051Orientation.signs 6 0x32404230321042a7a283a453))).map Grid.toRows)
private def box35051_12_gram32_run16 : Option (Grid 11) := box35051_12_gram32_run16Rows.map Grid.ofRows
private theorem box35051_12_gram32_run16_eq : (box35051_12_gram32_run8.bind (run row35051Orientation.signs 6 0x32404230321042a7a283a453)) = box35051_12_gram32_run16 := by decide +kernel

private theorem box35051_12_gram32_run : box35051_12_gram31_left.bind (run row35051Orientation.signs 22 0x32404230321042a7a283a453324121909280824042a7a386a2638691a480a386a69586956195a09554915091) = box35051_12_gram32_run16 :=
  run_from_eq row35051Orientation.signs 8 14 0x32404230321042a7a283a453324121909280824042a7a386a2638691a480a386a69586956195a09554915091 box35051_12_gram32_run0_eq (run_from_eq row35051Orientation.signs 8 6 0x32404230321042a7a283a453324121909280824042a7a386a2638691 box35051_12_gram32_run8_eq (box35051_12_gram32_run16_eq))

def box35051_12_gram32 : Tree 11 := .close 22 0x32404230321042a7a283a453324121909280824042a7a386a2638691a480a386a69586956195a09554915091
private theorem box35051_12_gram32_checked : box35051_12_gram32.checkToFrom row35051Orientation.signs (fun _ => false) box35051_12_gram31_left = true :=
  Tree.checkToFrom_close_eq box35051_12_gram32_run (by decide +kernel)

private def box35051_12_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram31_right.bind (run row35051Orientation.signs 8 0x542042a7a4855493a2635263a653859153915091))).map Grid.toRows)
private def box35051_12_gram33_run0 : Option (Grid 11) := box35051_12_gram33_run0Rows.map Grid.ofRows
private theorem box35051_12_gram33_run0_eq : (box35051_12_gram31_right.bind (run row35051Orientation.signs 8 0x542042a7a4855493a2635263a653859153915091)) = box35051_12_gram33_run0 := by decide +kernel

private def box35051_12_gram33_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram33_run0.bind (run row35051Orientation.signs 2 0x542042a7))).map Grid.toRows)
private def box35051_12_gram33_run8 : Option (Grid 11) := box35051_12_gram33_run8Rows.map Grid.ofRows
private theorem box35051_12_gram33_run8_eq : (box35051_12_gram33_run0.bind (run row35051Orientation.signs 2 0x542042a7)) = box35051_12_gram33_run8 := by decide +kernel

private theorem box35051_12_gram33_run : box35051_12_gram31_right.bind (run row35051Orientation.signs 10 0x542042a7a4855493a2635263a653859153915091) = box35051_12_gram33_run8 :=
  run_from_eq row35051Orientation.signs 8 2 0x542042a7a4855493a2635263a653859153915091 box35051_12_gram33_run0_eq (box35051_12_gram33_run8_eq)

def box35051_12_gram33 : Tree 11 := .close 10 0x542042a7a4855493a2635263a653859153915091
private theorem box35051_12_gram33_checked : box35051_12_gram33.checkToFrom row35051Orientation.signs (fun _ => false) box35051_12_gram31_right = true :=
  Tree.checkToFrom_close_eq box35051_12_gram33_run (by decide +kernel)

def box35051_12_gram31 : Tree 11 := .split 29 0x3210a9802180a09182612180a186a695a98382612180a386a695a983869184918091a381826140318230a186a6958193a0838691439180919031 5 9 (-131456694272338) box35051_12_gram32 box35051_12_gram33
private theorem box35051_12_gram31_checked : box35051_12_gram31.checkToFrom row35051Orientation.signs (fun _ => false) box35051_12_gram30_left = true :=
  Tree.checkToFrom_split_eq box35051_12_gram31_run box35051_12_gram31_left_eq box35051_12_gram31_right_eq box35051_12_gram32_checked box35051_12_gram33_checked

private def box35051_12_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram30_right.bind (run row35051Orientation.signs 8 0x32404230321042a7a263329192812190a480928042808240321042a7a386a695a263a051a980a48021803210a186a695a98382612180a386a695a983869184918091a3818261a05140318230a186a69561958193a0834391809150919031))).map Grid.toRows)
private def box35051_12_gram34_run0 : Option (Grid 11) := box35051_12_gram34_run0Rows.map Grid.ofRows
private theorem box35051_12_gram34_run0_eq : (box35051_12_gram30_right.bind (run row35051Orientation.signs 8 0x32404230321042a7a263329192812190a480928042808240321042a7a386a695a263a051a980a48021803210a186a695a98382612180a386a695a983869184918091a3818261a05140318230a186a69561958193a0834391809150919031)) = box35051_12_gram34_run0 := by decide +kernel

private def box35051_12_gram34_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram34_run0.bind (run row35051Orientation.signs 8 0x32404230321042a7a263329192812190a480928042808240321042a7a386a695a263a051a980a48021803210a186a695a98382612180a386a695a983869184918091a3818261a05140318230a186))).map Grid.toRows)
private def box35051_12_gram34_run8 : Option (Grid 11) := box35051_12_gram34_run8Rows.map Grid.ofRows
private theorem box35051_12_gram34_run8_eq : (box35051_12_gram34_run0.bind (run row35051Orientation.signs 8 0x32404230321042a7a263329192812190a480928042808240321042a7a386a695a263a051a980a48021803210a186a695a98382612180a386a695a983869184918091a3818261a05140318230a186)) = box35051_12_gram34_run8 := by decide +kernel

private def box35051_12_gram34_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram34_run8.bind (run row35051Orientation.signs 8 0x32404230321042a7a263329192812190a480928042808240321042a7a386a695a263a051a980a48021803210a186a695a98382612180a386a695a9838691))).map Grid.toRows)
private def box35051_12_gram34_run16 : Option (Grid 11) := box35051_12_gram34_run16Rows.map Grid.ofRows
private theorem box35051_12_gram34_run16_eq : (box35051_12_gram34_run8.bind (run row35051Orientation.signs 8 0x32404230321042a7a263329192812190a480928042808240321042a7a386a695a263a051a980a48021803210a186a695a98382612180a386a695a9838691)) = box35051_12_gram34_run16 := by decide +kernel

private def box35051_12_gram34_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram34_run16.bind (run row35051Orientation.signs 8 0x32404230321042a7a263329192812190a480928042808240321042a7a386a695a263a051a980a48021803210a186))).map Grid.toRows)
private def box35051_12_gram34_run24 : Option (Grid 11) := box35051_12_gram34_run24Rows.map Grid.ofRows
private theorem box35051_12_gram34_run24_eq : (box35051_12_gram34_run16.bind (run row35051Orientation.signs 8 0x32404230321042a7a263329192812190a480928042808240321042a7a386a695a263a051a980a48021803210a186)) = box35051_12_gram34_run24 := by decide +kernel

private def box35051_12_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram34_run24.bind (run row35051Orientation.signs 8 0x32404230321042a7a263329192812190a480928042808240321042a7a386))).map Grid.toRows)
private def box35051_12_gram34_run32 : Option (Grid 11) := box35051_12_gram34_run32Rows.map Grid.ofRows
private theorem box35051_12_gram34_run32_eq : (box35051_12_gram34_run24.bind (run row35051Orientation.signs 8 0x32404230321042a7a263329192812190a480928042808240321042a7a386)) = box35051_12_gram34_run32 := by decide +kernel

private def box35051_12_gram34_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram34_run32.bind (run row35051Orientation.signs 7 0x32404230321042a7a26332919281))).map Grid.toRows)
private def box35051_12_gram34_run40 : Option (Grid 11) := box35051_12_gram34_run40Rows.map Grid.ofRows
private theorem box35051_12_gram34_run40_eq : (box35051_12_gram34_run32.bind (run row35051Orientation.signs 7 0x32404230321042a7a26332919281)) = box35051_12_gram34_run40 := by decide +kernel

private theorem box35051_12_gram34_run : box35051_12_gram30_right.bind (run row35051Orientation.signs 47 0x32404230321042a7a263329192812190a480928042808240321042a7a386a695a263a051a980a48021803210a186a695a98382612180a386a695a983869184918091a3818261a05140318230a186a69561958193a0834391809150919031) = box35051_12_gram34_run40 :=
  run_from_eq row35051Orientation.signs 8 39 0x32404230321042a7a263329192812190a480928042808240321042a7a386a695a263a051a980a48021803210a186a695a98382612180a386a695a983869184918091a3818261a05140318230a186a69561958193a0834391809150919031 box35051_12_gram34_run0_eq (run_from_eq row35051Orientation.signs 8 31 0x32404230321042a7a263329192812190a480928042808240321042a7a386a695a263a051a980a48021803210a186a695a98382612180a386a695a983869184918091a3818261a05140318230a186 box35051_12_gram34_run8_eq (run_from_eq row35051Orientation.signs 8 23 0x32404230321042a7a263329192812190a480928042808240321042a7a386a695a263a051a980a48021803210a186a695a98382612180a386a695a9838691 box35051_12_gram34_run16_eq (run_from_eq row35051Orientation.signs 8 15 0x32404230321042a7a263329192812190a480928042808240321042a7a386a695a263a051a980a48021803210a186 box35051_12_gram34_run24_eq (run_from_eq row35051Orientation.signs 8 7 0x32404230321042a7a263329192812190a480928042808240321042a7a386 box35051_12_gram34_run32_eq (box35051_12_gram34_run40_eq)))))

def box35051_12_gram34 : Tree 11 := .close 47 0x32404230321042a7a263329192812190a480928042808240321042a7a386a695a263a051a980a48021803210a186a695a98382612180a386a695a983869184918091a3818261a05140318230a186a69561958193a0834391809150919031
private theorem box35051_12_gram34_checked : box35051_12_gram34.checkToFrom row35051Orientation.signs (fun _ => false) box35051_12_gram30_right = true :=
  Tree.checkToFrom_close_eq box35051_12_gram34_run (by decide +kernel)

def box35051_12_gram30 : Tree 11 := .split 3 0x869561958593 1 9 (70602380765186) box35051_12_gram31 box35051_12_gram34
private theorem box35051_12_gram30_checked : box35051_12_gram30.checkToFrom row35051Orientation.signs (fun _ => false) box35051_12_gram28_right = true :=
  Tree.checkToFrom_split_eq box35051_12_gram30_run box35051_12_gram30_left_eq box35051_12_gram30_right_eq box35051_12_gram31_checked box35051_12_gram34_checked

def box35051_12_gram28 : Tree 11 := .split 8 0x84918091403182308193439180919031 5 9 (-137670265682879) box35051_12_gram29 box35051_12_gram30
private theorem box35051_12_gram28_checked : box35051_12_gram28.checkToFrom row35051Orientation.signs (fun _ => false) box35051_12_gram27_left = true :=
  Tree.checkToFrom_split_eq box35051_12_gram28_run box35051_12_gram28_left_eq box35051_12_gram28_right_eq box35051_12_gram29_checked box35051_12_gram30_checked

private def box35051_12_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram27_right.bind (run row35051Orientation.signs 8 0xa381a186a695706286914031869561956094819364535491439140919031))).map Grid.toRows)
private def box35051_12_gram35_run0 : Option (Grid 11) := box35051_12_gram35_run0Rows.map Grid.ofRows
private theorem box35051_12_gram35_run0_eq : (box35051_12_gram27_right.bind (run row35051Orientation.signs 8 0xa381a186a695706286914031869561956094819364535491439140919031)) = box35051_12_gram35_run0 := by decide +kernel

private def box35051_12_gram35_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram35_run0.bind (run row35051Orientation.signs 7 0xa381a186a6957062869140318695))).map Grid.toRows)
private def box35051_12_gram35_run8 : Option (Grid 11) := box35051_12_gram35_run8Rows.map Grid.ofRows
private theorem box35051_12_gram35_run8_eq : (box35051_12_gram35_run0.bind (run row35051Orientation.signs 7 0xa381a186a6957062869140318695)) = box35051_12_gram35_run8 := by decide +kernel

private theorem box35051_12_gram35_run : box35051_12_gram27_right.bind (run row35051Orientation.signs 15 0xa381a186a695706286914031869561956094819364535491439140919031) = box35051_12_gram35_run8 :=
  run_from_eq row35051Orientation.signs 8 7 0xa381a186a695706286914031869561956094819364535491439140919031 box35051_12_gram35_run0_eq (box35051_12_gram35_run8_eq)

private def box35051_12_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_12_gram35_run8 0 0 5 9 (-137670265682879) false).map Grid.toRows)
private def box35051_12_gram35_left : Option (Grid 11) := box35051_12_gram35_leftRows.map Grid.ofRows
private theorem box35051_12_gram35_left_eq : splitChild? row35051Orientation.signs box35051_12_gram35_run8 0 0 5 9 (-137670265682879) false = box35051_12_gram35_left := by decide +kernel

private def box35051_12_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_12_gram35_run8 0 0 5 9 (-137670265682879) true).map Grid.toRows)
private def box35051_12_gram35_right : Option (Grid 11) := box35051_12_gram35_rightRows.map Grid.ofRows
private theorem box35051_12_gram35_right_eq : splitChild? row35051Orientation.signs box35051_12_gram35_run8 0 0 5 9 (-137670265682879) true = box35051_12_gram35_right := by decide +kernel

private def box35051_12_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram35_left.bind (run row35051Orientation.signs 1 0x9051))).map Grid.toRows)
private def box35051_12_gram36_run0 : Option (Grid 11) := box35051_12_gram36_run0Rows.map Grid.ofRows
private theorem box35051_12_gram36_run0_eq : (box35051_12_gram35_left.bind (run row35051Orientation.signs 1 0x9051)) = box35051_12_gram36_run0 := by decide +kernel

private theorem box35051_12_gram36_run : box35051_12_gram35_left.bind (run row35051Orientation.signs 1 0x9051) = box35051_12_gram36_run0 :=
  box35051_12_gram36_run0_eq

def box35051_12_gram36 : Tree 11 := .close 1 0x9051
private theorem box35051_12_gram36_checked : box35051_12_gram36.checkToFrom row35051Orientation.signs (fun _ => false) box35051_12_gram35_left = true :=
  Tree.checkToFrom_close_eq box35051_12_gram36_run (by decide +kernel)

private def box35051_12_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram35_right.bind (run row35051Orientation.signs 6 0xa695a983a386a69586916195))).map Grid.toRows)
private def box35051_12_gram37_run0 : Option (Grid 11) := box35051_12_gram37_run0Rows.map Grid.ofRows
private theorem box35051_12_gram37_run0_eq : (box35051_12_gram35_right.bind (run row35051Orientation.signs 6 0xa695a983a386a69586916195)) = box35051_12_gram37_run0 := by decide +kernel

private theorem box35051_12_gram37_run : box35051_12_gram35_right.bind (run row35051Orientation.signs 6 0xa695a983a386a69586916195) = box35051_12_gram37_run0 :=
  box35051_12_gram37_run0_eq

private def box35051_12_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_12_gram37_run0 0 0 1 9 (85376282332694) false).map Grid.toRows)
private def box35051_12_gram37_left : Option (Grid 11) := box35051_12_gram37_leftRows.map Grid.ofRows
private theorem box35051_12_gram37_left_eq : splitChild? row35051Orientation.signs box35051_12_gram37_run0 0 0 1 9 (85376282332694) false = box35051_12_gram37_left := by decide +kernel

private def box35051_12_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_12_gram37_run0 0 0 1 9 (85376282332694) true).map Grid.toRows)
private def box35051_12_gram37_right : Option (Grid 11) := box35051_12_gram37_rightRows.map Grid.ofRows
private theorem box35051_12_gram37_right_eq : splitChild? row35051Orientation.signs box35051_12_gram37_run0 0 0 1 9 (85376282332694) true = box35051_12_gram37_right := by decide +kernel

private def box35051_12_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram37_left.bind (run row35051Orientation.signs 8 0x328082403240321042a7a263a653a4902190a9803210a386a653809192818261a0514031216082306120a386a1866094819364538691549143918091509140919031))).map Grid.toRows)
private def box35051_12_gram38_run0 : Option (Grid 11) := box35051_12_gram38_run0Rows.map Grid.ofRows
private theorem box35051_12_gram38_run0_eq : (box35051_12_gram37_left.bind (run row35051Orientation.signs 8 0x328082403240321042a7a263a653a4902190a9803210a386a653809192818261a0514031216082306120a386a1866094819364538691549143918091509140919031)) = box35051_12_gram38_run0 := by decide +kernel

private def box35051_12_gram38_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram38_run0.bind (run row35051Orientation.signs 8 0x328082403240321042a7a263a653a4902190a9803210a386a653809192818261a0514031216082306120a386a18660948193))).map Grid.toRows)
private def box35051_12_gram38_run8 : Option (Grid 11) := box35051_12_gram38_run8Rows.map Grid.ofRows
private theorem box35051_12_gram38_run8_eq : (box35051_12_gram38_run0.bind (run row35051Orientation.signs 8 0x328082403240321042a7a263a653a4902190a9803210a386a653809192818261a0514031216082306120a386a18660948193)) = box35051_12_gram38_run8 := by decide +kernel

private def box35051_12_gram38_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram38_run8.bind (run row35051Orientation.signs 8 0x328082403240321042a7a263a653a4902190a9803210a386a653809192818261a051))).map Grid.toRows)
private def box35051_12_gram38_run16 : Option (Grid 11) := box35051_12_gram38_run16Rows.map Grid.ofRows
private theorem box35051_12_gram38_run16_eq : (box35051_12_gram38_run8.bind (run row35051Orientation.signs 8 0x328082403240321042a7a263a653a4902190a9803210a386a653809192818261a051)) = box35051_12_gram38_run16 := by decide +kernel

private def box35051_12_gram38_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram38_run16.bind (run row35051Orientation.signs 8 0x328082403240321042a7a263a653a4902190))).map Grid.toRows)
private def box35051_12_gram38_run24 : Option (Grid 11) := box35051_12_gram38_run24Rows.map Grid.ofRows
private theorem box35051_12_gram38_run24_eq : (box35051_12_gram38_run16.bind (run row35051Orientation.signs 8 0x328082403240321042a7a263a653a4902190)) = box35051_12_gram38_run24 := by decide +kernel

private def box35051_12_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram38_run24.bind (run row35051Orientation.signs 1 0x3280))).map Grid.toRows)
private def box35051_12_gram38_run32 : Option (Grid 11) := box35051_12_gram38_run32Rows.map Grid.ofRows
private theorem box35051_12_gram38_run32_eq : (box35051_12_gram38_run24.bind (run row35051Orientation.signs 1 0x3280)) = box35051_12_gram38_run32 := by decide +kernel

private theorem box35051_12_gram38_run : box35051_12_gram37_left.bind (run row35051Orientation.signs 33 0x328082403240321042a7a263a653a4902190a9803210a386a653809192818261a0514031216082306120a386a1866094819364538691549143918091509140919031) = box35051_12_gram38_run32 :=
  run_from_eq row35051Orientation.signs 8 25 0x328082403240321042a7a263a653a4902190a9803210a386a653809192818261a0514031216082306120a386a1866094819364538691549143918091509140919031 box35051_12_gram38_run0_eq (run_from_eq row35051Orientation.signs 8 17 0x328082403240321042a7a263a653a4902190a9803210a386a653809192818261a0514031216082306120a386a18660948193 box35051_12_gram38_run8_eq (run_from_eq row35051Orientation.signs 8 9 0x328082403240321042a7a263a653a4902190a9803210a386a653809192818261a051 box35051_12_gram38_run16_eq (run_from_eq row35051Orientation.signs 8 1 0x328082403240321042a7a263a653a4902190 box35051_12_gram38_run24_eq (box35051_12_gram38_run32_eq))))

def box35051_12_gram38 : Tree 11 := .close 33 0x328082403240321042a7a263a653a4902190a9803210a386a653809192818261a0514031216082306120a386a1866094819364538691549143918091509140919031
private theorem box35051_12_gram38_checked : box35051_12_gram38.checkToFrom row35051Orientation.signs (fun _ => false) box35051_12_gram37_left = true :=
  Tree.checkToFrom_close_eq box35051_12_gram38_run (by decide +kernel)

private def box35051_12_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram37_right.bind (run row35051Orientation.signs 8 0xa074a45370929261a051218097406120a386a18660949784869192818261874164315431403121508230521061957154849354914391809150919031))).map Grid.toRows)
private def box35051_12_gram39_run0 : Option (Grid 11) := box35051_12_gram39_run0Rows.map Grid.ofRows
private theorem box35051_12_gram39_run0_eq : (box35051_12_gram37_right.bind (run row35051Orientation.signs 8 0xa074a45370929261a051218097406120a386a18660949784869192818261874164315431403121508230521061957154849354914391809150919031)) = box35051_12_gram39_run0 := by decide +kernel

private def box35051_12_gram39_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram39_run0.bind (run row35051Orientation.signs 8 0xa074a45370929261a051218097406120a386a186609497848691928182618741643154314031215082305210))).map Grid.toRows)
private def box35051_12_gram39_run8 : Option (Grid 11) := box35051_12_gram39_run8Rows.map Grid.ofRows
private theorem box35051_12_gram39_run8_eq : (box35051_12_gram39_run0.bind (run row35051Orientation.signs 8 0xa074a45370929261a051218097406120a386a186609497848691928182618741643154314031215082305210)) = box35051_12_gram39_run8 := by decide +kernel

private def box35051_12_gram39_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram39_run8.bind (run row35051Orientation.signs 8 0xa074a45370929261a051218097406120a386a1866094978486919281))).map Grid.toRows)
private def box35051_12_gram39_run16 : Option (Grid 11) := box35051_12_gram39_run16Rows.map Grid.ofRows
private theorem box35051_12_gram39_run16_eq : (box35051_12_gram39_run8.bind (run row35051Orientation.signs 8 0xa074a45370929261a051218097406120a386a1866094978486919281)) = box35051_12_gram39_run16 := by decide +kernel

private def box35051_12_gram39_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram39_run16.bind (run row35051Orientation.signs 6 0xa074a45370929261a0512180))).map Grid.toRows)
private def box35051_12_gram39_run24 : Option (Grid 11) := box35051_12_gram39_run24Rows.map Grid.ofRows
private theorem box35051_12_gram39_run24_eq : (box35051_12_gram39_run16.bind (run row35051Orientation.signs 6 0xa074a45370929261a0512180)) = box35051_12_gram39_run24 := by decide +kernel

private theorem box35051_12_gram39_run : box35051_12_gram37_right.bind (run row35051Orientation.signs 30 0xa074a45370929261a051218097406120a386a18660949784869192818261874164315431403121508230521061957154849354914391809150919031) = box35051_12_gram39_run24 :=
  run_from_eq row35051Orientation.signs 8 22 0xa074a45370929261a051218097406120a386a18660949784869192818261874164315431403121508230521061957154849354914391809150919031 box35051_12_gram39_run0_eq (run_from_eq row35051Orientation.signs 8 14 0xa074a45370929261a051218097406120a386a186609497848691928182618741643154314031215082305210 box35051_12_gram39_run8_eq (run_from_eq row35051Orientation.signs 8 6 0xa074a45370929261a051218097406120a386a1866094978486919281 box35051_12_gram39_run16_eq (box35051_12_gram39_run24_eq)))

def box35051_12_gram39 : Tree 11 := .close 30 0xa074a45370929261a051218097406120a386a18660949784869192818261874164315431403121508230521061957154849354914391809150919031
private theorem box35051_12_gram39_checked : box35051_12_gram39.checkToFrom row35051Orientation.signs (fun _ => false) box35051_12_gram37_right = true :=
  Tree.checkToFrom_close_eq box35051_12_gram39_run (by decide +kernel)

def box35051_12_gram37 : Tree 11 := .split 6 0xa695a983a386a69586916195 1 9 (85376282332694) box35051_12_gram38 box35051_12_gram39
private theorem box35051_12_gram37_checked : box35051_12_gram37.checkToFrom row35051Orientation.signs (fun _ => false) box35051_12_gram35_right = true :=
  Tree.checkToFrom_split_eq box35051_12_gram37_run box35051_12_gram37_left_eq box35051_12_gram37_right_eq box35051_12_gram38_checked box35051_12_gram39_checked

def box35051_12_gram35 : Tree 11 := .split 15 0xa381a186a695706286914031869561956094819364535491439140919031 5 9 (-137670265682879) box35051_12_gram36 box35051_12_gram37
private theorem box35051_12_gram35_checked : box35051_12_gram35.checkToFrom row35051Orientation.signs (fun _ => false) box35051_12_gram27_right = true :=
  Tree.checkToFrom_split_eq box35051_12_gram35_run box35051_12_gram35_left_eq box35051_12_gram35_right_eq box35051_12_gram36_checked box35051_12_gram37_checked

def box35051_12_gram27 : Tree 11 := .split 0 0x0 1 9 (77989331548940) box35051_12_gram28 box35051_12_gram35
private theorem box35051_12_gram27_checked : box35051_12_gram27.checkToFrom row35051Orientation.signs (fun _ => false) box35051_12_gram26_left = true :=
  Tree.checkToFrom_split_eq box35051_12_gram27_run box35051_12_gram27_left_eq box35051_12_gram27_right_eq box35051_12_gram28_checked box35051_12_gram35_checked

private def box35051_12_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram26_right.bind (run row35051Orientation.signs 1 0x8593))).map Grid.toRows)
private def box35051_12_gram40_run0 : Option (Grid 11) := box35051_12_gram40_run0Rows.map Grid.ofRows
private theorem box35051_12_gram40_run0_eq : (box35051_12_gram26_right.bind (run row35051Orientation.signs 1 0x8593)) = box35051_12_gram40_run0 := by decide +kernel

private theorem box35051_12_gram40_run : box35051_12_gram26_right.bind (run row35051Orientation.signs 1 0x8593) = box35051_12_gram40_run0 :=
  box35051_12_gram40_run0_eq

private def box35051_12_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_12_gram40_run0 0 0 1 9 (77989331548940) false).map Grid.toRows)
private def box35051_12_gram40_left : Option (Grid 11) := box35051_12_gram40_leftRows.map Grid.ofRows
private theorem box35051_12_gram40_left_eq : splitChild? row35051Orientation.signs box35051_12_gram40_run0 0 0 1 9 (77989331548940) false = box35051_12_gram40_left := by decide +kernel

private def box35051_12_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_12_gram40_run0 0 0 1 9 (77989331548940) true).map Grid.toRows)
private def box35051_12_gram40_right : Option (Grid 11) := box35051_12_gram40_rightRows.map Grid.ofRows
private theorem box35051_12_gram40_right_eq : splitChild? row35051Orientation.signs box35051_12_gram40_run0 0 0 1 9 (77989331548940) true = box35051_12_gram40_right := by decide +kernel

private def box35051_12_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram40_left.bind (run row35051Orientation.signs 8 0x542042a75296a2635491a48092503250a398a695a095a985859180915091503140318193a0835391439180919031))).map Grid.toRows)
private def box35051_12_gram41_run0 : Option (Grid 11) := box35051_12_gram41_run0Rows.map Grid.ofRows
private theorem box35051_12_gram41_run0_eq : (box35051_12_gram40_left.bind (run row35051Orientation.signs 8 0x542042a75296a2635491a48092503250a398a695a095a985859180915091503140318193a0835391439180919031)) = box35051_12_gram41_run0 := by decide +kernel

private def box35051_12_gram41_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram41_run0.bind (run row35051Orientation.signs 8 0x542042a75296a2635491a48092503250a398a695a095a985859180915091))).map Grid.toRows)
private def box35051_12_gram41_run8 : Option (Grid 11) := box35051_12_gram41_run8Rows.map Grid.ofRows
private theorem box35051_12_gram41_run8_eq : (box35051_12_gram41_run0.bind (run row35051Orientation.signs 8 0x542042a75296a2635491a48092503250a398a695a095a985859180915091)) = box35051_12_gram41_run8 := by decide +kernel

private def box35051_12_gram41_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram41_run8.bind (run row35051Orientation.signs 7 0x542042a75296a2635491a4809250))).map Grid.toRows)
private def box35051_12_gram41_run16 : Option (Grid 11) := box35051_12_gram41_run16Rows.map Grid.ofRows
private theorem box35051_12_gram41_run16_eq : (box35051_12_gram41_run8.bind (run row35051Orientation.signs 7 0x542042a75296a2635491a4809250)) = box35051_12_gram41_run16 := by decide +kernel

private theorem box35051_12_gram41_run : box35051_12_gram40_left.bind (run row35051Orientation.signs 23 0x542042a75296a2635491a48092503250a398a695a095a985859180915091503140318193a0835391439180919031) = box35051_12_gram41_run16 :=
  run_from_eq row35051Orientation.signs 8 15 0x542042a75296a2635491a48092503250a398a695a095a985859180915091503140318193a0835391439180919031 box35051_12_gram41_run0_eq (run_from_eq row35051Orientation.signs 8 7 0x542042a75296a2635491a48092503250a398a695a095a985859180915091 box35051_12_gram41_run8_eq (box35051_12_gram41_run16_eq))

def box35051_12_gram41 : Tree 11 := .close 23 0x542042a75296a2635491a48092503250a398a695a095a985859180915091503140318193a0835391439180919031
private theorem box35051_12_gram41_checked : box35051_12_gram41.checkToFrom row35051Orientation.signs (fun _ => false) box35051_12_gram40_left = true :=
  Tree.checkToFrom_close_eq box35051_12_gram41_run (by decide +kernel)

private def box35051_12_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram40_right.bind (run row35051Orientation.signs 8 0x8491809140318193a0835491439180919031))).map Grid.toRows)
private def box35051_12_gram42_run0 : Option (Grid 11) := box35051_12_gram42_run0Rows.map Grid.ofRows
private theorem box35051_12_gram42_run0_eq : (box35051_12_gram40_right.bind (run row35051Orientation.signs 8 0x8491809140318193a0835491439180919031)) = box35051_12_gram42_run0 := by decide +kernel

private def box35051_12_gram42_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram42_run0.bind (run row35051Orientation.signs 1 0x8491))).map Grid.toRows)
private def box35051_12_gram42_run8 : Option (Grid 11) := box35051_12_gram42_run8Rows.map Grid.ofRows
private theorem box35051_12_gram42_run8_eq : (box35051_12_gram42_run0.bind (run row35051Orientation.signs 1 0x8491)) = box35051_12_gram42_run8 := by decide +kernel

private theorem box35051_12_gram42_run : box35051_12_gram40_right.bind (run row35051Orientation.signs 9 0x8491809140318193a0835491439180919031) = box35051_12_gram42_run8 :=
  run_from_eq row35051Orientation.signs 8 1 0x8491809140318193a0835491439180919031 box35051_12_gram42_run0_eq (box35051_12_gram42_run8_eq)

private def box35051_12_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_12_gram42_run8 0 0 5 9 (-112815980040714) false).map Grid.toRows)
private def box35051_12_gram42_left : Option (Grid 11) := box35051_12_gram42_leftRows.map Grid.ofRows
private theorem box35051_12_gram42_left_eq : splitChild? row35051Orientation.signs box35051_12_gram42_run8 0 0 5 9 (-112815980040714) false = box35051_12_gram42_left := by decide +kernel

private def box35051_12_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_12_gram42_run8 0 0 5 9 (-112815980040714) true).map Grid.toRows)
private def box35051_12_gram42_right : Option (Grid 11) := box35051_12_gram42_rightRows.map Grid.ofRows
private theorem box35051_12_gram42_right_eq : splitChild? row35051Orientation.signs box35051_12_gram42_run8 0 0 5 9 (-112815980040714) true = box35051_12_gram42_right := by decide +kernel

private def box35051_12_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram42_left.bind (run row35051Orientation.signs 5 0xa39886956195a9858593))).map Grid.toRows)
private def box35051_12_gram43_run0 : Option (Grid 11) := box35051_12_gram43_run0Rows.map Grid.ofRows
private theorem box35051_12_gram43_run0_eq : (box35051_12_gram42_left.bind (run row35051Orientation.signs 5 0xa39886956195a9858593)) = box35051_12_gram43_run0 := by decide +kernel

private theorem box35051_12_gram43_run : box35051_12_gram42_left.bind (run row35051Orientation.signs 5 0xa39886956195a9858593) = box35051_12_gram43_run0 :=
  box35051_12_gram43_run0_eq

private def box35051_12_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_12_gram43_run0 0 0 1 9 (85376282332694) false).map Grid.toRows)
private def box35051_12_gram43_left : Option (Grid 11) := box35051_12_gram43_leftRows.map Grid.ofRows
private theorem box35051_12_gram43_left_eq : splitChild? row35051Orientation.signs box35051_12_gram43_run0 0 0 1 9 (85376282332694) false = box35051_12_gram43_left := by decide +kernel

private def box35051_12_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_12_gram43_run0 0 0 1 9 (85376282332694) true).map Grid.toRows)
private def box35051_12_gram43_right : Option (Grid 11) := box35051_12_gram43_rightRows.map Grid.ofRows
private theorem box35051_12_gram43_right_eq : splitChild? row35051Orientation.signs box35051_12_gram43_run0 0 0 1 9 (85376282332694) true = box35051_12_gram43_right := by decide +kernel

private def box35051_12_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram43_left.bind (run row35051Orientation.signs 8 0x653252915341924132415421549021909280925082405240321042a7a2635263849180915091826150314031a49021608230a386a69586956395a095a98560948593819364536153549153914391509140919031))).map Grid.toRows)
private def box35051_12_gram44_run0 : Option (Grid 11) := box35051_12_gram44_run0Rows.map Grid.ofRows
private theorem box35051_12_gram44_run0_eq : (box35051_12_gram43_left.bind (run row35051Orientation.signs 8 0x653252915341924132415421549021909280925082405240321042a7a2635263849180915091826150314031a49021608230a386a69586956395a095a98560948593819364536153549153914391509140919031)) = box35051_12_gram44_run0 := by decide +kernel

private def box35051_12_gram44_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram44_run0.bind (run row35051Orientation.signs 8 0x653252915341924132415421549021909280925082405240321042a7a2635263849180915091826150314031a49021608230a386a69586956395a095a985609485938193))).map Grid.toRows)
private def box35051_12_gram44_run8 : Option (Grid 11) := box35051_12_gram44_run8Rows.map Grid.ofRows
private theorem box35051_12_gram44_run8_eq : (box35051_12_gram44_run0.bind (run row35051Orientation.signs 8 0x653252915341924132415421549021909280925082405240321042a7a2635263849180915091826150314031a49021608230a386a69586956395a095a985609485938193)) = box35051_12_gram44_run8 := by decide +kernel

private def box35051_12_gram44_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram44_run8.bind (run row35051Orientation.signs 8 0x653252915341924132415421549021909280925082405240321042a7a2635263849180915091826150314031a49021608230a386))).map Grid.toRows)
private def box35051_12_gram44_run16 : Option (Grid 11) := box35051_12_gram44_run16Rows.map Grid.ofRows
private theorem box35051_12_gram44_run16_eq : (box35051_12_gram44_run8.bind (run row35051Orientation.signs 8 0x653252915341924132415421549021909280925082405240321042a7a2635263849180915091826150314031a49021608230a386)) = box35051_12_gram44_run16 := by decide +kernel

private def box35051_12_gram44_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram44_run16.bind (run row35051Orientation.signs 8 0x653252915341924132415421549021909280925082405240321042a7a263526384918091))).map Grid.toRows)
private def box35051_12_gram44_run24 : Option (Grid 11) := box35051_12_gram44_run24Rows.map Grid.ofRows
private theorem box35051_12_gram44_run24_eq : (box35051_12_gram44_run16.bind (run row35051Orientation.signs 8 0x653252915341924132415421549021909280925082405240321042a7a263526384918091)) = box35051_12_gram44_run24 := by decide +kernel

private def box35051_12_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram44_run24.bind (run row35051Orientation.signs 8 0x6532529153419241324154215490219092809250))).map Grid.toRows)
private def box35051_12_gram44_run32 : Option (Grid 11) := box35051_12_gram44_run32Rows.map Grid.ofRows
private theorem box35051_12_gram44_run32_eq : (box35051_12_gram44_run24.bind (run row35051Orientation.signs 8 0x6532529153419241324154215490219092809250)) = box35051_12_gram44_run32 := by decide +kernel

private def box35051_12_gram44_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram44_run32.bind (run row35051Orientation.signs 2 0x65325291))).map Grid.toRows)
private def box35051_12_gram44_run40 : Option (Grid 11) := box35051_12_gram44_run40Rows.map Grid.ofRows
private theorem box35051_12_gram44_run40_eq : (box35051_12_gram44_run32.bind (run row35051Orientation.signs 2 0x65325291)) = box35051_12_gram44_run40 := by decide +kernel

private theorem box35051_12_gram44_run : box35051_12_gram43_left.bind (run row35051Orientation.signs 42 0x653252915341924132415421549021909280925082405240321042a7a2635263849180915091826150314031a49021608230a386a69586956395a095a98560948593819364536153549153914391509140919031) = box35051_12_gram44_run40 :=
  run_from_eq row35051Orientation.signs 8 34 0x653252915341924132415421549021909280925082405240321042a7a2635263849180915091826150314031a49021608230a386a69586956395a095a98560948593819364536153549153914391509140919031 box35051_12_gram44_run0_eq (run_from_eq row35051Orientation.signs 8 26 0x653252915341924132415421549021909280925082405240321042a7a2635263849180915091826150314031a49021608230a386a69586956395a095a985609485938193 box35051_12_gram44_run8_eq (run_from_eq row35051Orientation.signs 8 18 0x653252915341924132415421549021909280925082405240321042a7a2635263849180915091826150314031a49021608230a386 box35051_12_gram44_run16_eq (run_from_eq row35051Orientation.signs 8 10 0x653252915341924132415421549021909280925082405240321042a7a263526384918091 box35051_12_gram44_run24_eq (run_from_eq row35051Orientation.signs 8 2 0x6532529153419241324154215490219092809250 box35051_12_gram44_run32_eq (box35051_12_gram44_run40_eq)))))

def box35051_12_gram44 : Tree 11 := .close 42 0x653252915341924132415421549021909280925082405240321042a7a2635263849180915091826150314031a49021608230a386a69586956395a095a98560948593819364536153549153914391509140919031
private theorem box35051_12_gram44_checked : box35051_12_gram44.checkToFrom row35051Orientation.signs (fun _ => false) box35051_12_gram43_left = true :=
  Tree.checkToFrom_close_eq box35051_12_gram44_run (by decide +kernel)

private def box35051_12_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram43_right.bind (run row35051Orientation.signs 8 0x82408230321042a7a263a480218082303210a386a695a09582618490a98021606120a095609486918091648140318490a98082306195a0958493819386914391809150919031))).map Grid.toRows)
private def box35051_12_gram45_run0 : Option (Grid 11) := box35051_12_gram45_run0Rows.map Grid.ofRows
private theorem box35051_12_gram45_run0_eq : (box35051_12_gram43_right.bind (run row35051Orientation.signs 8 0x82408230321042a7a263a480218082303210a386a695a09582618490a98021606120a095609486918091648140318490a98082306195a0958493819386914391809150919031)) = box35051_12_gram45_run0 := by decide +kernel

private def box35051_12_gram45_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram45_run0.bind (run row35051Orientation.signs 8 0x82408230321042a7a263a480218082303210a386a695a09582618490a98021606120a095609486918091648140318490a98082306195))).map Grid.toRows)
private def box35051_12_gram45_run8 : Option (Grid 11) := box35051_12_gram45_run8Rows.map Grid.ofRows
private theorem box35051_12_gram45_run8_eq : (box35051_12_gram45_run0.bind (run row35051Orientation.signs 8 0x82408230321042a7a263a480218082303210a386a695a09582618490a98021606120a095609486918091648140318490a98082306195)) = box35051_12_gram45_run8 := by decide +kernel

private def box35051_12_gram45_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram45_run8.bind (run row35051Orientation.signs 8 0x82408230321042a7a263a480218082303210a386a695a09582618490a98021606120a0956094))).map Grid.toRows)
private def box35051_12_gram45_run16 : Option (Grid 11) := box35051_12_gram45_run16Rows.map Grid.ofRows
private theorem box35051_12_gram45_run16_eq : (box35051_12_gram45_run8.bind (run row35051Orientation.signs 8 0x82408230321042a7a263a480218082303210a386a695a09582618490a98021606120a0956094)) = box35051_12_gram45_run16 := by decide +kernel

private def box35051_12_gram45_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram45_run16.bind (run row35051Orientation.signs 8 0x82408230321042a7a263a480218082303210a386a695))).map Grid.toRows)
private def box35051_12_gram45_run24 : Option (Grid 11) := box35051_12_gram45_run24Rows.map Grid.ofRows
private theorem box35051_12_gram45_run24_eq : (box35051_12_gram45_run16.bind (run row35051Orientation.signs 8 0x82408230321042a7a263a480218082303210a386a695)) = box35051_12_gram45_run24 := by decide +kernel

private def box35051_12_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram45_run24.bind (run row35051Orientation.signs 3 0x824082303210))).map Grid.toRows)
private def box35051_12_gram45_run32 : Option (Grid 11) := box35051_12_gram45_run32Rows.map Grid.ofRows
private theorem box35051_12_gram45_run32_eq : (box35051_12_gram45_run24.bind (run row35051Orientation.signs 3 0x824082303210)) = box35051_12_gram45_run32 := by decide +kernel

private theorem box35051_12_gram45_run : box35051_12_gram43_right.bind (run row35051Orientation.signs 35 0x82408230321042a7a263a480218082303210a386a695a09582618490a98021606120a095609486918091648140318490a98082306195a0958493819386914391809150919031) = box35051_12_gram45_run32 :=
  run_from_eq row35051Orientation.signs 8 27 0x82408230321042a7a263a480218082303210a386a695a09582618490a98021606120a095609486918091648140318490a98082306195a0958493819386914391809150919031 box35051_12_gram45_run0_eq (run_from_eq row35051Orientation.signs 8 19 0x82408230321042a7a263a480218082303210a386a695a09582618490a98021606120a095609486918091648140318490a98082306195 box35051_12_gram45_run8_eq (run_from_eq row35051Orientation.signs 8 11 0x82408230321042a7a263a480218082303210a386a695a09582618490a98021606120a0956094 box35051_12_gram45_run16_eq (run_from_eq row35051Orientation.signs 8 3 0x82408230321042a7a263a480218082303210a386a695 box35051_12_gram45_run24_eq (box35051_12_gram45_run32_eq))))

def box35051_12_gram45 : Tree 11 := .close 35 0x82408230321042a7a263a480218082303210a386a695a09582618490a98021606120a095609486918091648140318490a98082306195a0958493819386914391809150919031
private theorem box35051_12_gram45_checked : box35051_12_gram45.checkToFrom row35051Orientation.signs (fun _ => false) box35051_12_gram43_right = true :=
  Tree.checkToFrom_close_eq box35051_12_gram45_run (by decide +kernel)

def box35051_12_gram43 : Tree 11 := .split 5 0xa39886956195a9858593 1 9 (85376282332694) box35051_12_gram44 box35051_12_gram45
private theorem box35051_12_gram43_checked : box35051_12_gram43.checkToFrom row35051Orientation.signs (fun _ => false) box35051_12_gram42_left = true :=
  Tree.checkToFrom_split_eq box35051_12_gram43_run box35051_12_gram43_left_eq box35051_12_gram43_right_eq box35051_12_gram44_checked box35051_12_gram45_checked

private def box35051_12_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram42_right.bind (run row35051Orientation.signs 8 0x42a7a296a695a274a980a48092504250a095a9855263859153915091))).map Grid.toRows)
private def box35051_12_gram46_run0 : Option (Grid 11) := box35051_12_gram46_run0Rows.map Grid.ofRows
private theorem box35051_12_gram46_run0_eq : (box35051_12_gram42_right.bind (run row35051Orientation.signs 8 0x42a7a296a695a274a980a48092504250a095a9855263859153915091)) = box35051_12_gram46_run0 := by decide +kernel

private def box35051_12_gram46_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram46_run0.bind (run row35051Orientation.signs 6 0x42a7a296a695a274a980a480))).map Grid.toRows)
private def box35051_12_gram46_run8 : Option (Grid 11) := box35051_12_gram46_run8Rows.map Grid.ofRows
private theorem box35051_12_gram46_run8_eq : (box35051_12_gram46_run0.bind (run row35051Orientation.signs 6 0x42a7a296a695a274a980a480)) = box35051_12_gram46_run8 := by decide +kernel

private theorem box35051_12_gram46_run : box35051_12_gram42_right.bind (run row35051Orientation.signs 14 0x42a7a296a695a274a980a48092504250a095a9855263859153915091) = box35051_12_gram46_run8 :=
  run_from_eq row35051Orientation.signs 8 6 0x42a7a296a695a274a980a48092504250a095a9855263859153915091 box35051_12_gram46_run0_eq (box35051_12_gram46_run8_eq)

def box35051_12_gram46 : Tree 11 := .close 14 0x42a7a296a695a274a980a48092504250a095a9855263859153915091
private theorem box35051_12_gram46_checked : box35051_12_gram46.checkToFrom row35051Orientation.signs (fun _ => false) box35051_12_gram42_right = true :=
  Tree.checkToFrom_close_eq box35051_12_gram46_run (by decide +kernel)

def box35051_12_gram42 : Tree 11 := .split 9 0x8491809140318193a0835491439180919031 5 9 (-112815980040714) box35051_12_gram43 box35051_12_gram46
private theorem box35051_12_gram42_checked : box35051_12_gram42.checkToFrom row35051Orientation.signs (fun _ => false) box35051_12_gram40_right = true :=
  Tree.checkToFrom_split_eq box35051_12_gram42_run box35051_12_gram42_left_eq box35051_12_gram42_right_eq box35051_12_gram43_checked box35051_12_gram46_checked

def box35051_12_gram40 : Tree 11 := .split 1 0x8593 1 9 (77989331548940) box35051_12_gram41 box35051_12_gram42
private theorem box35051_12_gram40_checked : box35051_12_gram40.checkToFrom row35051Orientation.signs (fun _ => false) box35051_12_gram26_right = true :=
  Tree.checkToFrom_split_eq box35051_12_gram40_run box35051_12_gram40_left_eq box35051_12_gram40_right_eq box35051_12_gram41_checked box35051_12_gram42_checked

def box35051_12_gram26 : Tree 11 := .split 0 0x0 5 9 (-125243122861796) box35051_12_gram27 box35051_12_gram40
private theorem box35051_12_gram26_checked : box35051_12_gram26.checkToFrom row35051Orientation.signs (fun _ => false) box35051_12_gram10_right = true :=
  Tree.checkToFrom_split_eq box35051_12_gram26_run box35051_12_gram26_left_eq box35051_12_gram26_right_eq box35051_12_gram27_checked box35051_12_gram40_checked

def box35051_12_gram10 : Tree 11 := .split 0 0x0 1 9 (63215429981433) box35051_12_gram11 box35051_12_gram26
private theorem box35051_12_gram10_checked : box35051_12_gram10.checkToFrom row35051Orientation.signs (fun _ => false) box35051_12_gram2_right = true :=
  Tree.checkToFrom_split_eq box35051_12_gram10_run box35051_12_gram10_left_eq box35051_12_gram10_right_eq box35051_12_gram11_checked box35051_12_gram26_checked

def box35051_12_gram2 : Tree 11 := .split 0 0x0 5 9 (-150097408503961) box35051_12_gram3 box35051_12_gram10
private theorem box35051_12_gram2_checked : box35051_12_gram2.checkToFrom row35051Orientation.signs (fun _ => false) box35051_12_gram1_left = true :=
  Tree.checkToFrom_split_eq box35051_12_gram2_run box35051_12_gram2_left_eq box35051_12_gram2_right_eq box35051_12_gram3_checked box35051_12_gram10_checked

private theorem box35051_12_gram47_run : box35051_12_gram1_right.bind (run row35051Orientation.signs 0 0x0) = box35051_12_gram1_right :=
  run_from_zero row35051Orientation.signs 0 box35051_12_gram1_right

private def box35051_12_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_12_gram1_right 0 0 5 9 (-131290526093280) false).map Grid.toRows)
private def box35051_12_gram47_left : Option (Grid 11) := box35051_12_gram47_leftRows.map Grid.ofRows
private theorem box35051_12_gram47_left_eq : splitChild? row35051Orientation.signs box35051_12_gram1_right 0 0 5 9 (-131290526093280) false = box35051_12_gram47_left := by decide +kernel

private def box35051_12_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_12_gram1_right 0 0 5 9 (-131290526093280) true).map Grid.toRows)
private def box35051_12_gram47_right : Option (Grid 11) := box35051_12_gram47_rightRows.map Grid.ofRows
private theorem box35051_12_gram47_right_eq : splitChild? row35051Orientation.signs box35051_12_gram1_right 0 0 5 9 (-131290526093280) true = box35051_12_gram47_right := by decide +kernel

private def box35051_12_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram47_left.bind (run row35051Orientation.signs 1 0x9051))).map Grid.toRows)
private def box35051_12_gram48_run0 : Option (Grid 11) := box35051_12_gram48_run0Rows.map Grid.ofRows
private theorem box35051_12_gram48_run0_eq : (box35051_12_gram47_left.bind (run row35051Orientation.signs 1 0x9051)) = box35051_12_gram48_run0 := by decide +kernel

private theorem box35051_12_gram48_run : box35051_12_gram47_left.bind (run row35051Orientation.signs 1 0x9051) = box35051_12_gram48_run0 :=
  box35051_12_gram48_run0_eq

def box35051_12_gram48 : Tree 11 := .close 1 0x9051
private theorem box35051_12_gram48_checked : box35051_12_gram48.checkToFrom row35051Orientation.signs (fun _ => false) box35051_12_gram47_left = true :=
  Tree.checkToFrom_close_eq box35051_12_gram48_run (by decide +kernel)

private theorem box35051_12_gram49_run : box35051_12_gram47_right.bind (run row35051Orientation.signs 0 0x0) = box35051_12_gram47_right :=
  run_from_zero row35051Orientation.signs 0 box35051_12_gram47_right

private def box35051_12_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_12_gram47_right 0 0 1 9 (122311036251463) false).map Grid.toRows)
private def box35051_12_gram49_left : Option (Grid 11) := box35051_12_gram49_leftRows.map Grid.ofRows
private theorem box35051_12_gram49_left_eq : splitChild? row35051Orientation.signs box35051_12_gram47_right 0 0 1 9 (122311036251463) false = box35051_12_gram49_left := by decide +kernel

private def box35051_12_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_12_gram47_right 0 0 1 9 (122311036251463) true).map Grid.toRows)
private def box35051_12_gram49_right : Option (Grid 11) := box35051_12_gram49_rightRows.map Grid.ofRows
private theorem box35051_12_gram49_right_eq : splitChild? row35051Orientation.signs box35051_12_gram47_right 0 0 1 9 (122311036251463) true = box35051_12_gram49_right := by decide +kernel

private def box35051_12_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram49_left.bind (run row35051Orientation.signs 5 0x40318193439150919031))).map Grid.toRows)
private def box35051_12_gram50_run0 : Option (Grid 11) := box35051_12_gram50_run0Rows.map Grid.ofRows
private theorem box35051_12_gram50_run0_eq : (box35051_12_gram49_left.bind (run row35051Orientation.signs 5 0x40318193439150919031)) = box35051_12_gram50_run0 := by decide +kernel

private theorem box35051_12_gram50_run : box35051_12_gram49_left.bind (run row35051Orientation.signs 5 0x40318193439150919031) = box35051_12_gram50_run0 :=
  box35051_12_gram50_run0_eq

private def box35051_12_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_12_gram50_run0 0 0 5 9 (-115839681656456) false).map Grid.toRows)
private def box35051_12_gram50_left : Option (Grid 11) := box35051_12_gram50_leftRows.map Grid.ofRows
private theorem box35051_12_gram50_left_eq : splitChild? row35051Orientation.signs box35051_12_gram50_run0 0 0 5 9 (-115839681656456) false = box35051_12_gram50_left := by decide +kernel

private def box35051_12_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_12_gram50_run0 0 0 5 9 (-115839681656456) true).map Grid.toRows)
private def box35051_12_gram50_right : Option (Grid 11) := box35051_12_gram50_rightRows.map Grid.ofRows
private theorem box35051_12_gram50_right_eq : splitChild? row35051Orientation.signs box35051_12_gram50_run0 0 0 5 9 (-115839681656456) true = box35051_12_gram50_right := by decide +kernel

private def box35051_12_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram50_left.bind (run row35051Orientation.signs 7 0x706260946481a695869561958593))).map Grid.toRows)
private def box35051_12_gram51_run0 : Option (Grid 11) := box35051_12_gram51_run0Rows.map Grid.ofRows
private theorem box35051_12_gram51_run0_eq : (box35051_12_gram50_left.bind (run row35051Orientation.signs 7 0x706260946481a695869561958593)) = box35051_12_gram51_run0 := by decide +kernel

private theorem box35051_12_gram51_run : box35051_12_gram50_left.bind (run row35051Orientation.signs 7 0x706260946481a695869561958593) = box35051_12_gram51_run0 :=
  box35051_12_gram51_run0_eq

private def box35051_12_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_12_gram51_run0 0 0 1 9 (107537134683955) false).map Grid.toRows)
private def box35051_12_gram51_left : Option (Grid 11) := box35051_12_gram51_leftRows.map Grid.ofRows
private theorem box35051_12_gram51_left_eq : splitChild? row35051Orientation.signs box35051_12_gram51_run0 0 0 1 9 (107537134683955) false = box35051_12_gram51_left := by decide +kernel

private def box35051_12_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_12_gram51_run0 0 0 1 9 (107537134683955) true).map Grid.toRows)
private def box35051_12_gram51_right : Option (Grid 11) := box35051_12_gram51_rightRows.map Grid.ofRows
private theorem box35051_12_gram51_right_eq : splitChild? row35051Orientation.signs box35051_12_gram51_run0 0 0 1 9 (107537134683955) true = box35051_12_gram51_right := by decide +kernel

private def box35051_12_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram51_left.bind (run row35051Orientation.signs 8 0x3240321032a882a742a7a297a287a2959281874192314231a49071902190a980a970974082408230321042a77194a074a263526370929281923132802180974082408230321042a7a695a983a2632190a4803210a386a695a983928182613261a0519231219061203210a386a186a6956094a9838691648192818261643192312180823061203210a386a6956094218082303210a6538691648182615341643154312190a0959784a983928182618490216087406120a386a6956094a98380916481a381a0515341403182305210a18684938193869154914391809150919031))).map Grid.toRows)
private def box35051_12_gram52_run0 : Option (Grid 11) := box35051_12_gram52_run0Rows.map Grid.ofRows
private theorem box35051_12_gram52_run0_eq : (box35051_12_gram51_left.bind (run row35051Orientation.signs 8 0x3240321032a882a742a7a297a287a2959281874192314231a49071902190a980a970974082408230321042a77194a074a263526370929281923132802180974082408230321042a7a695a983a2632190a4803210a386a695a983928182613261a0519231219061203210a386a186a6956094a9838691648192818261643192312180823061203210a386a6956094218082303210a6538691648182615341643154312190a0959784a983928182618490216087406120a386a6956094a98380916481a381a0515341403182305210a18684938193869154914391809150919031)) = box35051_12_gram52_run0 := by decide +kernel

private def box35051_12_gram52_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram52_run0.bind (run row35051Orientation.signs 8 0x3240321032a882a742a7a297a287a2959281874192314231a49071902190a980a970974082408230321042a77194a074a263526370929281923132802180974082408230321042a7a695a983a2632190a4803210a386a695a983928182613261a0519231219061203210a386a186a6956094a9838691648192818261643192312180823061203210a386a6956094218082303210a6538691648182615341643154312190a0959784a983928182618490216087406120a386a6956094a98380916481a381a0515341403182305210a186))).map Grid.toRows)
private def box35051_12_gram52_run8 : Option (Grid 11) := box35051_12_gram52_run8Rows.map Grid.ofRows
private theorem box35051_12_gram52_run8_eq : (box35051_12_gram52_run0.bind (run row35051Orientation.signs 8 0x3240321032a882a742a7a297a287a2959281874192314231a49071902190a980a970974082408230321042a77194a074a263526370929281923132802180974082408230321042a7a695a983a2632190a4803210a386a695a983928182613261a0519231219061203210a386a186a6956094a9838691648192818261643192312180823061203210a386a6956094218082303210a6538691648182615341643154312190a0959784a983928182618490216087406120a386a6956094a98380916481a381a0515341403182305210a186)) = box35051_12_gram52_run8 := by decide +kernel

private def box35051_12_gram52_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram52_run8.bind (run row35051Orientation.signs 8 0x3240321032a882a742a7a297a287a2959281874192314231a49071902190a980a970974082408230321042a77194a074a263526370929281923132802180974082408230321042a7a695a983a2632190a4803210a386a695a983928182613261a0519231219061203210a386a186a6956094a9838691648192818261643192312180823061203210a386a6956094218082303210a6538691648182615341643154312190a0959784a983928182618490216087406120a386a6956094a9838091))).map Grid.toRows)
private def box35051_12_gram52_run16 : Option (Grid 11) := box35051_12_gram52_run16Rows.map Grid.ofRows
private theorem box35051_12_gram52_run16_eq : (box35051_12_gram52_run8.bind (run row35051Orientation.signs 8 0x3240321032a882a742a7a297a287a2959281874192314231a49071902190a980a970974082408230321042a77194a074a263526370929281923132802180974082408230321042a7a695a983a2632190a4803210a386a695a983928182613261a0519231219061203210a386a186a6956094a9838691648192818261643192312180823061203210a386a6956094218082303210a6538691648182615341643154312190a0959784a983928182618490216087406120a386a6956094a9838091)) = box35051_12_gram52_run16 := by decide +kernel

private def box35051_12_gram52_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram52_run16.bind (run row35051Orientation.signs 8 0x3240321032a882a742a7a297a287a2959281874192314231a49071902190a980a970974082408230321042a77194a074a263526370929281923132802180974082408230321042a7a695a983a2632190a4803210a386a695a983928182613261a0519231219061203210a386a186a6956094a9838691648192818261643192312180823061203210a386a6956094218082303210a6538691648182615341643154312190a0959784a983928182618490))).map Grid.toRows)
private def box35051_12_gram52_run24 : Option (Grid 11) := box35051_12_gram52_run24Rows.map Grid.ofRows
private theorem box35051_12_gram52_run24_eq : (box35051_12_gram52_run16.bind (run row35051Orientation.signs 8 0x3240321032a882a742a7a297a287a2959281874192314231a49071902190a980a970974082408230321042a77194a074a263526370929281923132802180974082408230321042a7a695a983a2632190a4803210a386a695a983928182613261a0519231219061203210a386a186a6956094a9838691648192818261643192312180823061203210a386a6956094218082303210a6538691648182615341643154312190a0959784a983928182618490)) = box35051_12_gram52_run24 := by decide +kernel

private def box35051_12_gram52_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram52_run24.bind (run row35051Orientation.signs 8 0x3240321032a882a742a7a297a287a2959281874192314231a49071902190a980a970974082408230321042a77194a074a263526370929281923132802180974082408230321042a7a695a983a2632190a4803210a386a695a983928182613261a0519231219061203210a386a186a6956094a9838691648192818261643192312180823061203210a386a6956094218082303210a65386916481826153416431))).map Grid.toRows)
private def box35051_12_gram52_run32 : Option (Grid 11) := box35051_12_gram52_run32Rows.map Grid.ofRows
private theorem box35051_12_gram52_run32_eq : (box35051_12_gram52_run24.bind (run row35051Orientation.signs 8 0x3240321032a882a742a7a297a287a2959281874192314231a49071902190a980a970974082408230321042a77194a074a263526370929281923132802180974082408230321042a7a695a983a2632190a4803210a386a695a983928182613261a0519231219061203210a386a186a6956094a9838691648192818261643192312180823061203210a386a6956094218082303210a65386916481826153416431)) = box35051_12_gram52_run32 := by decide +kernel

private def box35051_12_gram52_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram52_run32.bind (run row35051Orientation.signs 8 0x3240321032a882a742a7a297a287a2959281874192314231a49071902190a980a970974082408230321042a77194a074a263526370929281923132802180974082408230321042a7a695a983a2632190a4803210a386a695a983928182613261a0519231219061203210a386a186a6956094a9838691648192818261643192312180823061203210a386a69560942180))).map Grid.toRows)
private def box35051_12_gram52_run40 : Option (Grid 11) := box35051_12_gram52_run40Rows.map Grid.ofRows
private theorem box35051_12_gram52_run40_eq : (box35051_12_gram52_run32.bind (run row35051Orientation.signs 8 0x3240321032a882a742a7a297a287a2959281874192314231a49071902190a980a970974082408230321042a77194a074a263526370929281923132802180974082408230321042a7a695a983a2632190a4803210a386a695a983928182613261a0519231219061203210a386a186a6956094a9838691648192818261643192312180823061203210a386a69560942180)) = box35051_12_gram52_run40 := by decide +kernel

private def box35051_12_gram52_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram52_run40.bind (run row35051Orientation.signs 8 0x3240321032a882a742a7a297a287a2959281874192314231a49071902190a980a970974082408230321042a77194a074a263526370929281923132802180974082408230321042a7a695a983a2632190a4803210a386a695a983928182613261a0519231219061203210a386a186a6956094a983869164819281826164319231))).map Grid.toRows)
private def box35051_12_gram52_run48 : Option (Grid 11) := box35051_12_gram52_run48Rows.map Grid.ofRows
private theorem box35051_12_gram52_run48_eq : (box35051_12_gram52_run40.bind (run row35051Orientation.signs 8 0x3240321032a882a742a7a297a287a2959281874192314231a49071902190a980a970974082408230321042a77194a074a263526370929281923132802180974082408230321042a7a695a983a2632190a4803210a386a695a983928182613261a0519231219061203210a386a186a6956094a983869164819281826164319231)) = box35051_12_gram52_run48 := by decide +kernel

private def box35051_12_gram52_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram52_run48.bind (run row35051Orientation.signs 8 0x3240321032a882a742a7a297a287a2959281874192314231a49071902190a980a970974082408230321042a77194a074a263526370929281923132802180974082408230321042a7a695a983a2632190a4803210a386a695a983928182613261a0519231219061203210a386a186a695))).map Grid.toRows)
private def box35051_12_gram52_run56 : Option (Grid 11) := box35051_12_gram52_run56Rows.map Grid.ofRows
private theorem box35051_12_gram52_run56_eq : (box35051_12_gram52_run48.bind (run row35051Orientation.signs 8 0x3240321032a882a742a7a297a287a2959281874192314231a49071902190a980a970974082408230321042a77194a074a263526370929281923132802180974082408230321042a7a695a983a2632190a4803210a386a695a983928182613261a0519231219061203210a386a186a695)) = box35051_12_gram52_run56 := by decide +kernel

private def box35051_12_gram52_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram52_run56.bind (run row35051Orientation.signs 8 0x3240321032a882a742a7a297a287a2959281874192314231a49071902190a980a970974082408230321042a77194a074a263526370929281923132802180974082408230321042a7a695a983a2632190a4803210a386a695a983928182613261))).map Grid.toRows)
private def box35051_12_gram52_run64 : Option (Grid 11) := box35051_12_gram52_run64Rows.map Grid.ofRows
private theorem box35051_12_gram52_run64_eq : (box35051_12_gram52_run56.bind (run row35051Orientation.signs 8 0x3240321032a882a742a7a297a287a2959281874192314231a49071902190a980a970974082408230321042a77194a074a263526370929281923132802180974082408230321042a7a695a983a2632190a4803210a386a695a983928182613261)) = box35051_12_gram52_run64 := by decide +kernel

private def box35051_12_gram52_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram52_run64.bind (run row35051Orientation.signs 8 0x3240321032a882a742a7a297a287a2959281874192314231a49071902190a980a970974082408230321042a77194a074a263526370929281923132802180974082408230321042a7a695a983a2632190))).map Grid.toRows)
private def box35051_12_gram52_run72 : Option (Grid 11) := box35051_12_gram52_run72Rows.map Grid.ofRows
private theorem box35051_12_gram52_run72_eq : (box35051_12_gram52_run64.bind (run row35051Orientation.signs 8 0x3240321032a882a742a7a297a287a2959281874192314231a49071902190a980a970974082408230321042a77194a074a263526370929281923132802180974082408230321042a7a695a983a2632190)) = box35051_12_gram52_run72 := by decide +kernel

private def box35051_12_gram52_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram52_run72.bind (run row35051Orientation.signs 8 0x3240321032a882a742a7a297a287a2959281874192314231a49071902190a980a970974082408230321042a77194a074a2635263709292819231328021809740))).map Grid.toRows)
private def box35051_12_gram52_run80 : Option (Grid 11) := box35051_12_gram52_run80Rows.map Grid.ofRows
private theorem box35051_12_gram52_run80_eq : (box35051_12_gram52_run72.bind (run row35051Orientation.signs 8 0x3240321032a882a742a7a297a287a2959281874192314231a49071902190a980a970974082408230321042a77194a074a2635263709292819231328021809740)) = box35051_12_gram52_run80 := by decide +kernel

private def box35051_12_gram52_run88Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram52_run80.bind (run row35051Orientation.signs 8 0x3240321032a882a742a7a297a287a2959281874192314231a49071902190a980a970974082408230321042a77194a074))).map Grid.toRows)
private def box35051_12_gram52_run88 : Option (Grid 11) := box35051_12_gram52_run88Rows.map Grid.ofRows
private theorem box35051_12_gram52_run88_eq : (box35051_12_gram52_run80.bind (run row35051Orientation.signs 8 0x3240321032a882a742a7a297a287a2959281874192314231a49071902190a980a970974082408230321042a77194a074)) = box35051_12_gram52_run88 := by decide +kernel

private def box35051_12_gram52_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram52_run88.bind (run row35051Orientation.signs 8 0x3240321032a882a742a7a297a287a2959281874192314231a49071902190a980))).map Grid.toRows)
private def box35051_12_gram52_run96 : Option (Grid 11) := box35051_12_gram52_run96Rows.map Grid.ofRows
private theorem box35051_12_gram52_run96_eq : (box35051_12_gram52_run88.bind (run row35051Orientation.signs 8 0x3240321032a882a742a7a297a287a2959281874192314231a49071902190a980)) = box35051_12_gram52_run96 := by decide +kernel

private def box35051_12_gram52_run104Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram52_run96.bind (run row35051Orientation.signs 8 0x3240321032a882a742a7a297a287a295))).map Grid.toRows)
private def box35051_12_gram52_run104 : Option (Grid 11) := box35051_12_gram52_run104Rows.map Grid.ofRows
private theorem box35051_12_gram52_run104_eq : (box35051_12_gram52_run96.bind (run row35051Orientation.signs 8 0x3240321032a882a742a7a297a287a295)) = box35051_12_gram52_run104 := by decide +kernel

private theorem box35051_12_gram52_run : box35051_12_gram51_left.bind (run row35051Orientation.signs 112 0x3240321032a882a742a7a297a287a2959281874192314231a49071902190a980a970974082408230321042a77194a074a263526370929281923132802180974082408230321042a7a695a983a2632190a4803210a386a695a983928182613261a0519231219061203210a386a186a6956094a9838691648192818261643192312180823061203210a386a6956094218082303210a6538691648182615341643154312190a0959784a983928182618490216087406120a386a6956094a98380916481a381a0515341403182305210a18684938193869154914391809150919031) = box35051_12_gram52_run104 :=
  run_from_eq row35051Orientation.signs 8 104 0x3240321032a882a742a7a297a287a2959281874192314231a49071902190a980a970974082408230321042a77194a074a263526370929281923132802180974082408230321042a7a695a983a2632190a4803210a386a695a983928182613261a0519231219061203210a386a186a6956094a9838691648192818261643192312180823061203210a386a6956094218082303210a6538691648182615341643154312190a0959784a983928182618490216087406120a386a6956094a98380916481a381a0515341403182305210a18684938193869154914391809150919031 box35051_12_gram52_run0_eq (run_from_eq row35051Orientation.signs 8 96 0x3240321032a882a742a7a297a287a2959281874192314231a49071902190a980a970974082408230321042a77194a074a263526370929281923132802180974082408230321042a7a695a983a2632190a4803210a386a695a983928182613261a0519231219061203210a386a186a6956094a9838691648192818261643192312180823061203210a386a6956094218082303210a6538691648182615341643154312190a0959784a983928182618490216087406120a386a6956094a98380916481a381a0515341403182305210a186 box35051_12_gram52_run8_eq (run_from_eq row35051Orientation.signs 8 88 0x3240321032a882a742a7a297a287a2959281874192314231a49071902190a980a970974082408230321042a77194a074a263526370929281923132802180974082408230321042a7a695a983a2632190a4803210a386a695a983928182613261a0519231219061203210a386a186a6956094a9838691648192818261643192312180823061203210a386a6956094218082303210a6538691648182615341643154312190a0959784a983928182618490216087406120a386a6956094a9838091 box35051_12_gram52_run16_eq (run_from_eq row35051Orientation.signs 8 80 0x3240321032a882a742a7a297a287a2959281874192314231a49071902190a980a970974082408230321042a77194a074a263526370929281923132802180974082408230321042a7a695a983a2632190a4803210a386a695a983928182613261a0519231219061203210a386a186a6956094a9838691648192818261643192312180823061203210a386a6956094218082303210a6538691648182615341643154312190a0959784a983928182618490 box35051_12_gram52_run24_eq (run_from_eq row35051Orientation.signs 8 72 0x3240321032a882a742a7a297a287a2959281874192314231a49071902190a980a970974082408230321042a77194a074a263526370929281923132802180974082408230321042a7a695a983a2632190a4803210a386a695a983928182613261a0519231219061203210a386a186a6956094a9838691648192818261643192312180823061203210a386a6956094218082303210a65386916481826153416431 box35051_12_gram52_run32_eq (run_from_eq row35051Orientation.signs 8 64 0x3240321032a882a742a7a297a287a2959281874192314231a49071902190a980a970974082408230321042a77194a074a263526370929281923132802180974082408230321042a7a695a983a2632190a4803210a386a695a983928182613261a0519231219061203210a386a186a6956094a9838691648192818261643192312180823061203210a386a69560942180 box35051_12_gram52_run40_eq (run_from_eq row35051Orientation.signs 8 56 0x3240321032a882a742a7a297a287a2959281874192314231a49071902190a980a970974082408230321042a77194a074a263526370929281923132802180974082408230321042a7a695a983a2632190a4803210a386a695a983928182613261a0519231219061203210a386a186a6956094a983869164819281826164319231 box35051_12_gram52_run48_eq (run_from_eq row35051Orientation.signs 8 48 0x3240321032a882a742a7a297a287a2959281874192314231a49071902190a980a970974082408230321042a77194a074a263526370929281923132802180974082408230321042a7a695a983a2632190a4803210a386a695a983928182613261a0519231219061203210a386a186a695 box35051_12_gram52_run56_eq (run_from_eq row35051Orientation.signs 8 40 0x3240321032a882a742a7a297a287a2959281874192314231a49071902190a980a970974082408230321042a77194a074a263526370929281923132802180974082408230321042a7a695a983a2632190a4803210a386a695a983928182613261 box35051_12_gram52_run64_eq (run_from_eq row35051Orientation.signs 8 32 0x3240321032a882a742a7a297a287a2959281874192314231a49071902190a980a970974082408230321042a77194a074a263526370929281923132802180974082408230321042a7a695a983a2632190 box35051_12_gram52_run72_eq (run_from_eq row35051Orientation.signs 8 24 0x3240321032a882a742a7a297a287a2959281874192314231a49071902190a980a970974082408230321042a77194a074a2635263709292819231328021809740 box35051_12_gram52_run80_eq (run_from_eq row35051Orientation.signs 8 16 0x3240321032a882a742a7a297a287a2959281874192314231a49071902190a980a970974082408230321042a77194a074 box35051_12_gram52_run88_eq (run_from_eq row35051Orientation.signs 8 8 0x3240321032a882a742a7a297a287a2959281874192314231a49071902190a980 box35051_12_gram52_run96_eq (box35051_12_gram52_run104_eq)))))))))))))

def box35051_12_gram52 : Tree 11 := .close 112 0x3240321032a882a742a7a297a287a2959281874192314231a49071902190a980a970974082408230321042a77194a074a263526370929281923132802180974082408230321042a7a695a983a2632190a4803210a386a695a983928182613261a0519231219061203210a386a186a6956094a9838691648192818261643192312180823061203210a386a6956094218082303210a6538691648182615341643154312190a0959784a983928182618490216087406120a386a6956094a98380916481a381a0515341403182305210a18684938193869154914391809150919031
private theorem box35051_12_gram52_checked : box35051_12_gram52.checkToFrom row35051Orientation.signs (fun _ => false) box35051_12_gram51_left = true :=
  Tree.checkToFrom_close_eq box35051_12_gram52_run (by decide +kernel)

private def box35051_12_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram51_right.bind (run row35051Orientation.signs 1 0x9051))).map Grid.toRows)
private def box35051_12_gram53_run0 : Option (Grid 11) := box35051_12_gram53_run0Rows.map Grid.ofRows
private theorem box35051_12_gram53_run0_eq : (box35051_12_gram51_right.bind (run row35051Orientation.signs 1 0x9051)) = box35051_12_gram53_run0 := by decide +kernel

private theorem box35051_12_gram53_run : box35051_12_gram51_right.bind (run row35051Orientation.signs 1 0x9051) = box35051_12_gram53_run0 :=
  box35051_12_gram53_run0_eq

def box35051_12_gram53 : Tree 11 := .close 1 0x9051
private theorem box35051_12_gram53_checked : box35051_12_gram53.checkToFrom row35051Orientation.signs (fun _ => false) box35051_12_gram51_right = true :=
  Tree.checkToFrom_close_eq box35051_12_gram53_run (by decide +kernel)

def box35051_12_gram51 : Tree 11 := .split 7 0x706260946481a695869561958593 1 9 (107537134683955) box35051_12_gram52 box35051_12_gram53
private theorem box35051_12_gram51_checked : box35051_12_gram51.checkToFrom row35051Orientation.signs (fun _ => false) box35051_12_gram50_left = true :=
  Tree.checkToFrom_split_eq box35051_12_gram51_run box35051_12_gram51_left_eq box35051_12_gram51_right_eq box35051_12_gram52_checked box35051_12_gram53_checked

private def box35051_12_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram50_right.bind (run row35051Orientation.signs 7 0xa051a186a69586956195a9858593))).map Grid.toRows)
private def box35051_12_gram54_run0 : Option (Grid 11) := box35051_12_gram54_run0Rows.map Grid.ofRows
private theorem box35051_12_gram54_run0_eq : (box35051_12_gram50_right.bind (run row35051Orientation.signs 7 0xa051a186a69586956195a9858593)) = box35051_12_gram54_run0 := by decide +kernel

private theorem box35051_12_gram54_run : box35051_12_gram50_right.bind (run row35051Orientation.signs 7 0xa051a186a69586956195a9858593) = box35051_12_gram54_run0 :=
  box35051_12_gram54_run0_eq

private def box35051_12_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_12_gram54_run0 0 0 1 9 (107537134683955) false).map Grid.toRows)
private def box35051_12_gram54_left : Option (Grid 11) := box35051_12_gram54_leftRows.map Grid.ofRows
private theorem box35051_12_gram54_left_eq : splitChild? row35051Orientation.signs box35051_12_gram54_run0 0 0 1 9 (107537134683955) false = box35051_12_gram54_left := by decide +kernel

private def box35051_12_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_12_gram54_run0 0 0 1 9 (107537134683955) true).map Grid.toRows)
private def box35051_12_gram54_right : Option (Grid 11) := box35051_12_gram54_rightRows.map Grid.ofRows
private theorem box35051_12_gram54_right_eq : splitChild? row35051Orientation.signs box35051_12_gram54_run0 0 0 1 9 (107537134683955) true = box35051_12_gram54_right := by decide +kernel

private def box35051_12_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram54_left.bind (run row35051Orientation.signs 8 0x8740706284906094809164814031819343919031))).map Grid.toRows)
private def box35051_12_gram55_run0 : Option (Grid 11) := box35051_12_gram55_run0Rows.map Grid.ofRows
private theorem box35051_12_gram55_run0_eq : (box35051_12_gram54_left.bind (run row35051Orientation.signs 8 0x8740706284906094809164814031819343919031)) = box35051_12_gram55_run0 := by decide +kernel

private def box35051_12_gram55_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram55_run0.bind (run row35051Orientation.signs 2 0x87407062))).map Grid.toRows)
private def box35051_12_gram55_run8 : Option (Grid 11) := box35051_12_gram55_run8Rows.map Grid.ofRows
private theorem box35051_12_gram55_run8_eq : (box35051_12_gram55_run0.bind (run row35051Orientation.signs 2 0x87407062)) = box35051_12_gram55_run8 := by decide +kernel

private theorem box35051_12_gram55_run : box35051_12_gram54_left.bind (run row35051Orientation.signs 10 0x8740706284906094809164814031819343919031) = box35051_12_gram55_run8 :=
  run_from_eq row35051Orientation.signs 8 2 0x8740706284906094809164814031819343919031 box35051_12_gram55_run0_eq (box35051_12_gram55_run8_eq)

private def box35051_12_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_12_gram55_run8 0 0 5 9 (-108114259438044) false).map Grid.toRows)
private def box35051_12_gram55_left : Option (Grid 11) := box35051_12_gram55_leftRows.map Grid.ofRows
private theorem box35051_12_gram55_left_eq : splitChild? row35051Orientation.signs box35051_12_gram55_run8 0 0 5 9 (-108114259438044) false = box35051_12_gram55_left := by decide +kernel

private def box35051_12_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_12_gram55_run8 0 0 5 9 (-108114259438044) true).map Grid.toRows)
private def box35051_12_gram55_right : Option (Grid 11) := box35051_12_gram55_rightRows.map Grid.ofRows
private theorem box35051_12_gram55_right_eq : splitChild? row35051Orientation.signs box35051_12_gram55_run8 0 0 5 9 (-108114259438044) true = box35051_12_gram55_right := by decide +kernel

private def box35051_12_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram55_left.bind (run row35051Orientation.signs 8 0x32808240324082a742a7a263a3813210a695a195a98021606120a09560946481a980a480869563956195a09585935091))).map Grid.toRows)
private def box35051_12_gram56_run0 : Option (Grid 11) := box35051_12_gram56_run0Rows.map Grid.ofRows
private theorem box35051_12_gram56_run0_eq : (box35051_12_gram55_left.bind (run row35051Orientation.signs 8 0x32808240324082a742a7a263a3813210a695a195a98021606120a09560946481a980a480869563956195a09585935091)) = box35051_12_gram56_run0 := by decide +kernel

private def box35051_12_gram56_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram56_run0.bind (run row35051Orientation.signs 8 0x32808240324082a742a7a263a3813210a695a195a98021606120a09560946481))).map Grid.toRows)
private def box35051_12_gram56_run8 : Option (Grid 11) := box35051_12_gram56_run8Rows.map Grid.ofRows
private theorem box35051_12_gram56_run8_eq : (box35051_12_gram56_run0.bind (run row35051Orientation.signs 8 0x32808240324082a742a7a263a3813210a695a195a98021606120a09560946481)) = box35051_12_gram56_run8 := by decide +kernel

private def box35051_12_gram56_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram56_run8.bind (run row35051Orientation.signs 8 0x32808240324082a742a7a263a3813210))).map Grid.toRows)
private def box35051_12_gram56_run16 : Option (Grid 11) := box35051_12_gram56_run16Rows.map Grid.ofRows
private theorem box35051_12_gram56_run16_eq : (box35051_12_gram56_run8.bind (run row35051Orientation.signs 8 0x32808240324082a742a7a263a3813210)) = box35051_12_gram56_run16 := by decide +kernel

private theorem box35051_12_gram56_run : box35051_12_gram55_left.bind (run row35051Orientation.signs 24 0x32808240324082a742a7a263a3813210a695a195a98021606120a09560946481a980a480869563956195a09585935091) = box35051_12_gram56_run16 :=
  run_from_eq row35051Orientation.signs 8 16 0x32808240324082a742a7a263a3813210a695a195a98021606120a09560946481a980a480869563956195a09585935091 box35051_12_gram56_run0_eq (run_from_eq row35051Orientation.signs 8 8 0x32808240324082a742a7a263a3813210a695a195a98021606120a09560946481 box35051_12_gram56_run8_eq (box35051_12_gram56_run16_eq))

def box35051_12_gram56 : Tree 11 := .close 24 0x32808240324082a742a7a263a3813210a695a195a98021606120a09560946481a980a480869563956195a09585935091
private theorem box35051_12_gram56_checked : box35051_12_gram56.checkToFrom row35051Orientation.signs (fun _ => false) box35051_12_gram55_left = true :=
  Tree.checkToFrom_close_eq box35051_12_gram56_run (by decide +kernel)

private def box35051_12_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram55_right.bind (run row35051Orientation.signs 8 0x32808240324082a742a7a2633210a398a695a980a4802160a095609461536481a980869563956195a0958593))).map Grid.toRows)
private def box35051_12_gram57_run0 : Option (Grid 11) := box35051_12_gram57_run0Rows.map Grid.ofRows
private theorem box35051_12_gram57_run0_eq : (box35051_12_gram55_right.bind (run row35051Orientation.signs 8 0x32808240324082a742a7a2633210a398a695a980a4802160a095609461536481a980869563956195a0958593)) = box35051_12_gram57_run0 := by decide +kernel

private def box35051_12_gram57_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram57_run0.bind (run row35051Orientation.signs 8 0x32808240324082a742a7a2633210a398a695a980a4802160a0956094))).map Grid.toRows)
private def box35051_12_gram57_run8 : Option (Grid 11) := box35051_12_gram57_run8Rows.map Grid.ofRows
private theorem box35051_12_gram57_run8_eq : (box35051_12_gram57_run0.bind (run row35051Orientation.signs 8 0x32808240324082a742a7a2633210a398a695a980a4802160a0956094)) = box35051_12_gram57_run8 := by decide +kernel

private def box35051_12_gram57_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram57_run8.bind (run row35051Orientation.signs 6 0x32808240324082a742a7a263))).map Grid.toRows)
private def box35051_12_gram57_run16 : Option (Grid 11) := box35051_12_gram57_run16Rows.map Grid.ofRows
private theorem box35051_12_gram57_run16_eq : (box35051_12_gram57_run8.bind (run row35051Orientation.signs 6 0x32808240324082a742a7a263)) = box35051_12_gram57_run16 := by decide +kernel

private theorem box35051_12_gram57_run : box35051_12_gram55_right.bind (run row35051Orientation.signs 22 0x32808240324082a742a7a2633210a398a695a980a4802160a095609461536481a980869563956195a0958593) = box35051_12_gram57_run16 :=
  run_from_eq row35051Orientation.signs 8 14 0x32808240324082a742a7a2633210a398a695a980a4802160a095609461536481a980869563956195a0958593 box35051_12_gram57_run0_eq (run_from_eq row35051Orientation.signs 8 6 0x32808240324082a742a7a2633210a398a695a980a4802160a0956094 box35051_12_gram57_run8_eq (box35051_12_gram57_run16_eq))

def box35051_12_gram57 : Tree 11 := .close 22 0x32808240324082a742a7a2633210a398a695a980a4802160a095609461536481a980869563956195a0958593
private theorem box35051_12_gram57_checked : box35051_12_gram57.checkToFrom row35051Orientation.signs (fun _ => false) box35051_12_gram55_right = true :=
  Tree.checkToFrom_close_eq box35051_12_gram57_run (by decide +kernel)

def box35051_12_gram55 : Tree 11 := .split 10 0x8740706284906094809164814031819343919031 5 9 (-108114259438044) box35051_12_gram56 box35051_12_gram57
private theorem box35051_12_gram55_checked : box35051_12_gram55.checkToFrom row35051Orientation.signs (fun _ => false) box35051_12_gram54_left = true :=
  Tree.checkToFrom_split_eq box35051_12_gram55_run box35051_12_gram55_left_eq box35051_12_gram55_right_eq box35051_12_gram56_checked box35051_12_gram57_checked

private def box35051_12_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram54_right.bind (run row35051Orientation.signs 8 0x32808240324082a742a7a263a48087403210a398a6956395706253414031a98021505210a09560948493645354914391809150919031))).map Grid.toRows)
private def box35051_12_gram58_run0 : Option (Grid 11) := box35051_12_gram58_run0Rows.map Grid.ofRows
private theorem box35051_12_gram58_run0_eq : (box35051_12_gram54_right.bind (run row35051Orientation.signs 8 0x32808240324082a742a7a263a48087403210a398a6956395706253414031a98021505210a09560948493645354914391809150919031)) = box35051_12_gram58_run0 := by decide +kernel

private def box35051_12_gram58_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram58_run0.bind (run row35051Orientation.signs 8 0x32808240324082a742a7a263a48087403210a398a6956395706253414031a98021505210a095))).map Grid.toRows)
private def box35051_12_gram58_run8 : Option (Grid 11) := box35051_12_gram58_run8Rows.map Grid.ofRows
private theorem box35051_12_gram58_run8_eq : (box35051_12_gram58_run0.bind (run row35051Orientation.signs 8 0x32808240324082a742a7a263a48087403210a398a6956395706253414031a98021505210a095)) = box35051_12_gram58_run8 := by decide +kernel

private def box35051_12_gram58_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram58_run8.bind (run row35051Orientation.signs 8 0x32808240324082a742a7a263a48087403210a398a695))).map Grid.toRows)
private def box35051_12_gram58_run16 : Option (Grid 11) := box35051_12_gram58_run16Rows.map Grid.ofRows
private theorem box35051_12_gram58_run16_eq : (box35051_12_gram58_run8.bind (run row35051Orientation.signs 8 0x32808240324082a742a7a263a48087403210a398a695)) = box35051_12_gram58_run16 := by decide +kernel

private def box35051_12_gram58_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram58_run16.bind (run row35051Orientation.signs 3 0x328082403240))).map Grid.toRows)
private def box35051_12_gram58_run24 : Option (Grid 11) := box35051_12_gram58_run24Rows.map Grid.ofRows
private theorem box35051_12_gram58_run24_eq : (box35051_12_gram58_run16.bind (run row35051Orientation.signs 3 0x328082403240)) = box35051_12_gram58_run24 := by decide +kernel

private theorem box35051_12_gram58_run : box35051_12_gram54_right.bind (run row35051Orientation.signs 27 0x32808240324082a742a7a263a48087403210a398a6956395706253414031a98021505210a09560948493645354914391809150919031) = box35051_12_gram58_run24 :=
  run_from_eq row35051Orientation.signs 8 19 0x32808240324082a742a7a263a48087403210a398a6956395706253414031a98021505210a09560948493645354914391809150919031 box35051_12_gram58_run0_eq (run_from_eq row35051Orientation.signs 8 11 0x32808240324082a742a7a263a48087403210a398a6956395706253414031a98021505210a095 box35051_12_gram58_run8_eq (run_from_eq row35051Orientation.signs 8 3 0x32808240324082a742a7a263a48087403210a398a695 box35051_12_gram58_run16_eq (box35051_12_gram58_run24_eq)))

def box35051_12_gram58 : Tree 11 := .close 27 0x32808240324082a742a7a263a48087403210a398a6956395706253414031a98021505210a09560948493645354914391809150919031
private theorem box35051_12_gram58_checked : box35051_12_gram58.checkToFrom row35051Orientation.signs (fun _ => false) box35051_12_gram54_right = true :=
  Tree.checkToFrom_close_eq box35051_12_gram58_run (by decide +kernel)

def box35051_12_gram54 : Tree 11 := .split 7 0xa051a186a69586956195a9858593 1 9 (107537134683955) box35051_12_gram55 box35051_12_gram58
private theorem box35051_12_gram54_checked : box35051_12_gram54.checkToFrom row35051Orientation.signs (fun _ => false) box35051_12_gram50_right = true :=
  Tree.checkToFrom_split_eq box35051_12_gram54_run box35051_12_gram54_left_eq box35051_12_gram54_right_eq box35051_12_gram55_checked box35051_12_gram58_checked

def box35051_12_gram50 : Tree 11 := .split 5 0x40318193439150919031 5 9 (-115839681656456) box35051_12_gram51 box35051_12_gram54
private theorem box35051_12_gram50_checked : box35051_12_gram50.checkToFrom row35051Orientation.signs (fun _ => false) box35051_12_gram49_left = true :=
  Tree.checkToFrom_split_eq box35051_12_gram50_run box35051_12_gram50_left_eq box35051_12_gram50_right_eq box35051_12_gram51_checked box35051_12_gram54_checked

private def box35051_12_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram49_right.bind (run row35051Orientation.signs 1 0x9051))).map Grid.toRows)
private def box35051_12_gram59_run0 : Option (Grid 11) := box35051_12_gram59_run0Rows.map Grid.ofRows
private theorem box35051_12_gram59_run0_eq : (box35051_12_gram49_right.bind (run row35051Orientation.signs 1 0x9051)) = box35051_12_gram59_run0 := by decide +kernel

private theorem box35051_12_gram59_run : box35051_12_gram49_right.bind (run row35051Orientation.signs 1 0x9051) = box35051_12_gram59_run0 :=
  box35051_12_gram59_run0_eq

def box35051_12_gram59 : Tree 11 := .close 1 0x9051
private theorem box35051_12_gram59_checked : box35051_12_gram59.checkToFrom row35051Orientation.signs (fun _ => false) box35051_12_gram49_right = true :=
  Tree.checkToFrom_close_eq box35051_12_gram59_run (by decide +kernel)

def box35051_12_gram49 : Tree 11 := .split 0 0x0 1 9 (122311036251463) box35051_12_gram50 box35051_12_gram59
private theorem box35051_12_gram49_checked : box35051_12_gram49.checkToFrom row35051Orientation.signs (fun _ => false) box35051_12_gram47_right = true :=
  Tree.checkToFrom_split_eq box35051_12_gram49_run box35051_12_gram49_left_eq box35051_12_gram49_right_eq box35051_12_gram50_checked box35051_12_gram59_checked

def box35051_12_gram47 : Tree 11 := .split 0 0x0 5 9 (-131290526093280) box35051_12_gram48 box35051_12_gram49
private theorem box35051_12_gram47_checked : box35051_12_gram47.checkToFrom row35051Orientation.signs (fun _ => false) box35051_12_gram1_right = true :=
  Tree.checkToFrom_split_eq box35051_12_gram47_run box35051_12_gram47_left_eq box35051_12_gram47_right_eq box35051_12_gram48_checked box35051_12_gram49_checked

def box35051_12_gram1 : Tree 11 := .split 2 0x52635296 1 9 (92763233116448) box35051_12_gram2 box35051_12_gram47
private theorem box35051_12_gram1_checked : box35051_12_gram1.checkToFrom row35051Orientation.signs (fun _ => false) box35051_12_gram0_left = true :=
  Tree.checkToFrom_split_eq box35051_12_gram1_run box35051_12_gram1_left_eq box35051_12_gram1_right_eq box35051_12_gram2_checked box35051_12_gram47_checked

private theorem box35051_12_gram60_run : box35051_12_gram0_right.bind (run row35051Orientation.signs 0 0x0) = box35051_12_gram0_right :=
  run_from_zero row35051Orientation.signs 0 box35051_12_gram0_right

private def box35051_12_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_12_gram0_right 0 0 1 9 (116736803317354) false).map Grid.toRows)
private def box35051_12_gram60_left : Option (Grid 11) := box35051_12_gram60_leftRows.map Grid.ofRows
private theorem box35051_12_gram60_left_eq : splitChild? row35051Orientation.signs box35051_12_gram0_right 0 0 1 9 (116736803317354) false = box35051_12_gram60_left := by decide +kernel

private def box35051_12_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_12_gram0_right 0 0 1 9 (116736803317354) true).map Grid.toRows)
private def box35051_12_gram60_right : Option (Grid 11) := box35051_12_gram60_rightRows.map Grid.ofRows
private theorem box35051_12_gram60_right_eq : splitChild? row35051Orientation.signs box35051_12_gram0_right 0 0 1 9 (116736803317354) true = box35051_12_gram60_right := by decide +kernel

private theorem box35051_12_gram61_run : box35051_12_gram60_left.bind (run row35051Orientation.signs 0 0x0) = box35051_12_gram60_left :=
  run_from_zero row35051Orientation.signs 0 box35051_12_gram60_left

private def box35051_12_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_12_gram60_left 0 0 5 9 (-50680265935301) false).map Grid.toRows)
private def box35051_12_gram61_left : Option (Grid 11) := box35051_12_gram61_leftRows.map Grid.ofRows
private theorem box35051_12_gram61_left_eq : splitChild? row35051Orientation.signs box35051_12_gram60_left 0 0 5 9 (-50680265935301) false = box35051_12_gram61_left := by decide +kernel

private def box35051_12_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_12_gram60_left 0 0 5 9 (-50680265935301) true).map Grid.toRows)
private def box35051_12_gram61_right : Option (Grid 11) := box35051_12_gram61_rightRows.map Grid.ofRows
private theorem box35051_12_gram61_right_eq : splitChild? row35051Orientation.signs box35051_12_gram60_left 0 0 5 9 (-50680265935301) true = box35051_12_gram61_right := by decide +kernel

private theorem box35051_12_gram62_run : box35051_12_gram61_left.bind (run row35051Orientation.signs 0 0x0) = box35051_12_gram61_left :=
  run_from_zero row35051Orientation.signs 0 box35051_12_gram61_left

private def box35051_12_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_12_gram61_left 0 0 1 9 (75202215081886) false).map Grid.toRows)
private def box35051_12_gram62_left : Option (Grid 11) := box35051_12_gram62_leftRows.map Grid.ofRows
private theorem box35051_12_gram62_left_eq : splitChild? row35051Orientation.signs box35051_12_gram61_left 0 0 1 9 (75202215081886) false = box35051_12_gram62_left := by decide +kernel

private def box35051_12_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_12_gram61_left 0 0 1 9 (75202215081886) true).map Grid.toRows)
private def box35051_12_gram62_right : Option (Grid 11) := box35051_12_gram62_rightRows.map Grid.ofRows
private theorem box35051_12_gram62_right_eq : splitChild? row35051Orientation.signs box35051_12_gram61_left 0 0 1 9 (75202215081886) true = box35051_12_gram62_right := by decide +kernel

private def box35051_12_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram62_left.bind (run row35051Orientation.signs 8 0x90314031a1908193a095a9859184849143918541903154908193a083809150919184))).map Grid.toRows)
private def box35051_12_gram63_run0 : Option (Grid 11) := box35051_12_gram63_run0Rows.map Grid.ofRows
private theorem box35051_12_gram63_run0_eq : (box35051_12_gram62_left.bind (run row35051Orientation.signs 8 0x90314031a1908193a095a9859184849143918541903154908193a083809150919184)) = box35051_12_gram63_run0 := by decide +kernel

private def box35051_12_gram63_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram63_run0.bind (run row35051Orientation.signs 8 0x90314031a1908193a095a985918484914391))).map Grid.toRows)
private def box35051_12_gram63_run8 : Option (Grid 11) := box35051_12_gram63_run8Rows.map Grid.ofRows
private theorem box35051_12_gram63_run8_eq : (box35051_12_gram63_run0.bind (run row35051Orientation.signs 8 0x90314031a1908193a095a985918484914391)) = box35051_12_gram63_run8 := by decide +kernel

private def box35051_12_gram63_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram63_run8.bind (run row35051Orientation.signs 1 0x9031))).map Grid.toRows)
private def box35051_12_gram63_run16 : Option (Grid 11) := box35051_12_gram63_run16Rows.map Grid.ofRows
private theorem box35051_12_gram63_run16_eq : (box35051_12_gram63_run8.bind (run row35051Orientation.signs 1 0x9031)) = box35051_12_gram63_run16 := by decide +kernel

private theorem box35051_12_gram63_run : box35051_12_gram62_left.bind (run row35051Orientation.signs 17 0x90314031a1908193a095a9859184849143918541903154908193a083809150919184) = box35051_12_gram63_run16 :=
  run_from_eq row35051Orientation.signs 8 9 0x90314031a1908193a095a9859184849143918541903154908193a083809150919184 box35051_12_gram63_run0_eq (run_from_eq row35051Orientation.signs 8 1 0x90314031a1908193a095a985918484914391 box35051_12_gram63_run8_eq (box35051_12_gram63_run16_eq))

private def box35051_12_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_12_gram63_run16 0 0 5 9 (-75534551577466) false).map Grid.toRows)
private def box35051_12_gram63_left : Option (Grid 11) := box35051_12_gram63_leftRows.map Grid.ofRows
private theorem box35051_12_gram63_left_eq : splitChild? row35051Orientation.signs box35051_12_gram63_run16 0 0 5 9 (-75534551577466) false = box35051_12_gram63_left := by decide +kernel

private def box35051_12_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_12_gram63_run16 0 0 5 9 (-75534551577466) true).map Grid.toRows)
private def box35051_12_gram63_right : Option (Grid 11) := box35051_12_gram63_rightRows.map Grid.ofRows
private theorem box35051_12_gram63_right_eq : splitChild? row35051Orientation.signs box35051_12_gram63_run16 0 0 5 9 (-75534551577466) true = box35051_12_gram63_right := by decide +kernel

private def box35051_12_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram63_left.bind (run row35051Orientation.signs 6 0x61988695a985859353415490))).map Grid.toRows)
private def box35051_12_gram64_run0 : Option (Grid 11) := box35051_12_gram64_run0Rows.map Grid.ofRows
private theorem box35051_12_gram64_run0_eq : (box35051_12_gram63_left.bind (run row35051Orientation.signs 6 0x61988695a985859353415490)) = box35051_12_gram64_run0 := by decide +kernel

private theorem box35051_12_gram64_run : box35051_12_gram63_left.bind (run row35051Orientation.signs 6 0x61988695a985859353415490) = box35051_12_gram64_run0 :=
  box35051_12_gram64_run0_eq

private def box35051_12_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_12_gram64_run0 0 0 1 9 (54731262843976) false).map Grid.toRows)
private def box35051_12_gram64_left : Option (Grid 11) := box35051_12_gram64_leftRows.map Grid.ofRows
private theorem box35051_12_gram64_left_eq : splitChild? row35051Orientation.signs box35051_12_gram64_run0 0 0 1 9 (54731262843976) false = box35051_12_gram64_left := by decide +kernel

private def box35051_12_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_12_gram64_run0 0 0 1 9 (54731262843976) true).map Grid.toRows)
private def box35051_12_gram64_right : Option (Grid 11) := box35051_12_gram64_rightRows.map Grid.ofRows
private theorem box35051_12_gram64_right_eq : splitChild? row35051Orientation.signs box35051_12_gram64_run0 0 0 1 9 (54731262843976) true = box35051_12_gram64_right := by decide +kernel

private def box35051_12_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram64_left.bind (run row35051Orientation.signs 8 0x542042a7a296a6955263a981a481925032505210a19550919041))).map Grid.toRows)
private def box35051_12_gram65_run0 : Option (Grid 11) := box35051_12_gram65_run0Rows.map Grid.ofRows
private theorem box35051_12_gram65_run0_eq : (box35051_12_gram64_left.bind (run row35051Orientation.signs 8 0x542042a7a296a6955263a981a481925032505210a19550919041)) = box35051_12_gram65_run0 := by decide +kernel

private def box35051_12_gram65_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram65_run0.bind (run row35051Orientation.signs 5 0x542042a7a296a6955263))).map Grid.toRows)
private def box35051_12_gram65_run8 : Option (Grid 11) := box35051_12_gram65_run8Rows.map Grid.ofRows
private theorem box35051_12_gram65_run8_eq : (box35051_12_gram65_run0.bind (run row35051Orientation.signs 5 0x542042a7a296a6955263)) = box35051_12_gram65_run8 := by decide +kernel

private theorem box35051_12_gram65_run : box35051_12_gram64_left.bind (run row35051Orientation.signs 13 0x542042a7a296a6955263a981a481925032505210a19550919041) = box35051_12_gram65_run8 :=
  run_from_eq row35051Orientation.signs 8 5 0x542042a7a296a6955263a981a481925032505210a19550919041 box35051_12_gram65_run0_eq (box35051_12_gram65_run8_eq)

def box35051_12_gram65 : Tree 11 := .close 13 0x542042a7a296a6955263a981a481925032505210a19550919041
private theorem box35051_12_gram65_checked : box35051_12_gram65.checkToFrom row35051Orientation.signs (fun _ => false) box35051_12_gram64_left = true :=
  Tree.checkToFrom_close_eq box35051_12_gram65_run (by decide +kernel)

private def box35051_12_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram64_right.bind (run row35051Orientation.signs 8 0x542042a7a26352633250a398a6955263a981a48152616198a19561958193))).map Grid.toRows)
private def box35051_12_gram66_run0 : Option (Grid 11) := box35051_12_gram66_run0Rows.map Grid.ofRows
private theorem box35051_12_gram66_run0_eq : (box35051_12_gram64_right.bind (run row35051Orientation.signs 8 0x542042a7a26352633250a398a6955263a981a48152616198a19561958193)) = box35051_12_gram66_run0 := by decide +kernel

private def box35051_12_gram66_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram66_run0.bind (run row35051Orientation.signs 7 0x542042a7a26352633250a398a695))).map Grid.toRows)
private def box35051_12_gram66_run8 : Option (Grid 11) := box35051_12_gram66_run8Rows.map Grid.ofRows
private theorem box35051_12_gram66_run8_eq : (box35051_12_gram66_run0.bind (run row35051Orientation.signs 7 0x542042a7a26352633250a398a695)) = box35051_12_gram66_run8 := by decide +kernel

private theorem box35051_12_gram66_run : box35051_12_gram64_right.bind (run row35051Orientation.signs 15 0x542042a7a26352633250a398a6955263a981a48152616198a19561958193) = box35051_12_gram66_run8 :=
  run_from_eq row35051Orientation.signs 8 7 0x542042a7a26352633250a398a6955263a981a48152616198a19561958193 box35051_12_gram66_run0_eq (box35051_12_gram66_run8_eq)

def box35051_12_gram66 : Tree 11 := .close 15 0x542042a7a26352633250a398a6955263a981a48152616198a19561958193
private theorem box35051_12_gram66_checked : box35051_12_gram66.checkToFrom row35051Orientation.signs (fun _ => false) box35051_12_gram64_right = true :=
  Tree.checkToFrom_close_eq box35051_12_gram66_run (by decide +kernel)

def box35051_12_gram64 : Tree 11 := .split 6 0x61988695a985859353415490 1 9 (54731262843976) box35051_12_gram65 box35051_12_gram66
private theorem box35051_12_gram64_checked : box35051_12_gram64.checkToFrom row35051Orientation.signs (fun _ => false) box35051_12_gram63_left = true :=
  Tree.checkToFrom_split_eq box35051_12_gram64_run box35051_12_gram64_left_eq box35051_12_gram64_right_eq box35051_12_gram65_checked box35051_12_gram66_checked

private def box35051_12_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram63_right.bind (run row35051Orientation.signs 8 0x6041642042a7a2956195526392536053a981a481534154903250521061988695a1956095a98585939053509153415490))).map Grid.toRows)
private def box35051_12_gram67_run0 : Option (Grid 11) := box35051_12_gram67_run0Rows.map Grid.ofRows
private theorem box35051_12_gram67_run0_eq : (box35051_12_gram63_right.bind (run row35051Orientation.signs 8 0x6041642042a7a2956195526392536053a981a481534154903250521061988695a1956095a98585939053509153415490)) = box35051_12_gram67_run0 := by decide +kernel

private def box35051_12_gram67_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram67_run0.bind (run row35051Orientation.signs 8 0x6041642042a7a2956195526392536053a981a481534154903250521061988695))).map Grid.toRows)
private def box35051_12_gram67_run8 : Option (Grid 11) := box35051_12_gram67_run8Rows.map Grid.ofRows
private theorem box35051_12_gram67_run8_eq : (box35051_12_gram67_run0.bind (run row35051Orientation.signs 8 0x6041642042a7a2956195526392536053a981a481534154903250521061988695)) = box35051_12_gram67_run8 := by decide +kernel

private def box35051_12_gram67_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram67_run8.bind (run row35051Orientation.signs 8 0x6041642042a7a2956195526392536053))).map Grid.toRows)
private def box35051_12_gram67_run16 : Option (Grid 11) := box35051_12_gram67_run16Rows.map Grid.ofRows
private theorem box35051_12_gram67_run16_eq : (box35051_12_gram67_run8.bind (run row35051Orientation.signs 8 0x6041642042a7a2956195526392536053)) = box35051_12_gram67_run16 := by decide +kernel

private theorem box35051_12_gram67_run : box35051_12_gram63_right.bind (run row35051Orientation.signs 24 0x6041642042a7a2956195526392536053a981a481534154903250521061988695a1956095a98585939053509153415490) = box35051_12_gram67_run16 :=
  run_from_eq row35051Orientation.signs 8 16 0x6041642042a7a2956195526392536053a981a481534154903250521061988695a1956095a98585939053509153415490 box35051_12_gram67_run0_eq (run_from_eq row35051Orientation.signs 8 8 0x6041642042a7a2956195526392536053a981a481534154903250521061988695 box35051_12_gram67_run8_eq (box35051_12_gram67_run16_eq))

def box35051_12_gram67 : Tree 11 := .close 24 0x6041642042a7a2956195526392536053a981a481534154903250521061988695a1956095a98585939053509153415490
private theorem box35051_12_gram67_checked : box35051_12_gram67.checkToFrom row35051Orientation.signs (fun _ => false) box35051_12_gram63_right = true :=
  Tree.checkToFrom_close_eq box35051_12_gram67_run (by decide +kernel)

def box35051_12_gram63 : Tree 11 := .split 17 0x90314031a1908193a095a9859184849143918541903154908193a083809150919184 5 9 (-75534551577466) box35051_12_gram64 box35051_12_gram67
private theorem box35051_12_gram63_checked : box35051_12_gram63.checkToFrom row35051Orientation.signs (fun _ => false) box35051_12_gram62_left = true :=
  Tree.checkToFrom_split_eq box35051_12_gram63_run box35051_12_gram63_left_eq box35051_12_gram63_right_eq box35051_12_gram64_checked box35051_12_gram67_checked

private def box35051_12_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram62_right.bind (run row35051Orientation.signs 5 0x40318193609343919031))).map Grid.toRows)
private def box35051_12_gram68_run0 : Option (Grid 11) := box35051_12_gram68_run0Rows.map Grid.ofRows
private theorem box35051_12_gram68_run0_eq : (box35051_12_gram62_right.bind (run row35051Orientation.signs 5 0x40318193609343919031)) = box35051_12_gram68_run0 := by decide +kernel

private theorem box35051_12_gram68_run : box35051_12_gram62_right.bind (run row35051Orientation.signs 5 0x40318193609343919031) = box35051_12_gram68_run0 :=
  box35051_12_gram68_run0_eq

private def box35051_12_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_12_gram68_run0 0 0 5 9 (-75534551577466) false).map Grid.toRows)
private def box35051_12_gram68_left : Option (Grid 11) := box35051_12_gram68_leftRows.map Grid.ofRows
private theorem box35051_12_gram68_left_eq : splitChild? row35051Orientation.signs box35051_12_gram68_run0 0 0 5 9 (-75534551577466) false = box35051_12_gram68_left := by decide +kernel

private def box35051_12_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_12_gram68_run0 0 0 5 9 (-75534551577466) true).map Grid.toRows)
private def box35051_12_gram68_right : Option (Grid 11) := box35051_12_gram68_rightRows.map Grid.ofRows
private theorem box35051_12_gram68_right_eq : splitChild? row35051Orientation.signs box35051_12_gram68_run0 0 0 5 9 (-75534551577466) true = box35051_12_gram68_right := by decide +kernel

private theorem box35051_12_gram69_run : box35051_12_gram68_left.bind (run row35051Orientation.signs 0 0x0) = box35051_12_gram68_left :=
  run_from_zero row35051Orientation.signs 0 box35051_12_gram68_left

private def box35051_12_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_12_gram68_left 0 0 1 9 (95969509199620) false).map Grid.toRows)
private def box35051_12_gram69_left : Option (Grid 11) := box35051_12_gram69_leftRows.map Grid.ofRows
private theorem box35051_12_gram69_left_eq : splitChild? row35051Orientation.signs box35051_12_gram68_left 0 0 1 9 (95969509199620) false = box35051_12_gram69_left := by decide +kernel

private def box35051_12_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_12_gram68_left 0 0 1 9 (95969509199620) true).map Grid.toRows)
private def box35051_12_gram69_right : Option (Grid 11) := box35051_12_gram69_rightRows.map Grid.ofRows
private theorem box35051_12_gram69_right_eq : splitChild? row35051Orientation.signs box35051_12_gram68_left 0 0 1 9 (95969509199620) true = box35051_12_gram69_right := by decide +kernel

private def box35051_12_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram69_left.bind (run row35051Orientation.signs 8 0xa398a695a095a981a193a398a9815261a1956195a193a39861988695a395a9858541534140315490a190a095a985859384938193a0834391809150919031))).map Grid.toRows)
private def box35051_12_gram70_run0 : Option (Grid 11) := box35051_12_gram70_run0Rows.map Grid.ofRows
private theorem box35051_12_gram70_run0_eq : (box35051_12_gram69_left.bind (run row35051Orientation.signs 8 0xa398a695a095a981a193a398a9815261a1956195a193a39861988695a395a9858541534140315490a190a095a985859384938193a0834391809150919031)) = box35051_12_gram70_run0 := by decide +kernel

private def box35051_12_gram70_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram70_run0.bind (run row35051Orientation.signs 8 0xa398a695a095a981a193a398a9815261a1956195a193a39861988695a395a9858541534140315490a190a095a985))).map Grid.toRows)
private def box35051_12_gram70_run8 : Option (Grid 11) := box35051_12_gram70_run8Rows.map Grid.ofRows
private theorem box35051_12_gram70_run8_eq : (box35051_12_gram70_run0.bind (run row35051Orientation.signs 8 0xa398a695a095a981a193a398a9815261a1956195a193a39861988695a395a9858541534140315490a190a095a985)) = box35051_12_gram70_run8 := by decide +kernel

private def box35051_12_gram70_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram70_run8.bind (run row35051Orientation.signs 8 0xa398a695a095a981a193a398a9815261a1956195a193a39861988695a395))).map Grid.toRows)
private def box35051_12_gram70_run16 : Option (Grid 11) := box35051_12_gram70_run16Rows.map Grid.ofRows
private theorem box35051_12_gram70_run16_eq : (box35051_12_gram70_run8.bind (run row35051Orientation.signs 8 0xa398a695a095a981a193a398a9815261a1956195a193a39861988695a395)) = box35051_12_gram70_run16 := by decide +kernel

private def box35051_12_gram70_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram70_run16.bind (run row35051Orientation.signs 7 0xa398a695a095a981a193a398a981))).map Grid.toRows)
private def box35051_12_gram70_run24 : Option (Grid 11) := box35051_12_gram70_run24Rows.map Grid.ofRows
private theorem box35051_12_gram70_run24_eq : (box35051_12_gram70_run16.bind (run row35051Orientation.signs 7 0xa398a695a095a981a193a398a981)) = box35051_12_gram70_run24 := by decide +kernel

private theorem box35051_12_gram70_run : box35051_12_gram69_left.bind (run row35051Orientation.signs 31 0xa398a695a095a981a193a398a9815261a1956195a193a39861988695a395a9858541534140315490a190a095a985859384938193a0834391809150919031) = box35051_12_gram70_run24 :=
  run_from_eq row35051Orientation.signs 8 23 0xa398a695a095a981a193a398a9815261a1956195a193a39861988695a395a9858541534140315490a190a095a985859384938193a0834391809150919031 box35051_12_gram70_run0_eq (run_from_eq row35051Orientation.signs 8 15 0xa398a695a095a981a193a398a9815261a1956195a193a39861988695a395a9858541534140315490a190a095a985 box35051_12_gram70_run8_eq (run_from_eq row35051Orientation.signs 8 7 0xa398a695a095a981a193a398a9815261a1956195a193a39861988695a395 box35051_12_gram70_run16_eq (box35051_12_gram70_run24_eq)))

private def box35051_12_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_12_gram70_run24 0 0 5 9 (-87961694398549) false).map Grid.toRows)
private def box35051_12_gram70_left : Option (Grid 11) := box35051_12_gram70_leftRows.map Grid.ofRows
private theorem box35051_12_gram70_left_eq : splitChild? row35051Orientation.signs box35051_12_gram70_run24 0 0 5 9 (-87961694398549) false = box35051_12_gram70_left := by decide +kernel

private def box35051_12_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_12_gram70_run24 0 0 5 9 (-87961694398549) true).map Grid.toRows)
private def box35051_12_gram70_right : Option (Grid 11) := box35051_12_gram70_rightRows.map Grid.ofRows
private theorem box35051_12_gram70_right_eq : splitChild? row35051Orientation.signs box35051_12_gram70_run24 0 0 5 9 (-87961694398549) true = box35051_12_gram70_right := by decide +kernel

private def box35051_12_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram70_left.bind (run row35051Orientation.signs 8 0x5062605260425261645121605240642042a761956095a26364535091a4905490))).map Grid.toRows)
private def box35051_12_gram71_run0 : Option (Grid 11) := box35051_12_gram71_run0Rows.map Grid.ofRows
private theorem box35051_12_gram71_run0_eq : (box35051_12_gram70_left.bind (run row35051Orientation.signs 8 0x5062605260425261645121605240642042a761956095a26364535091a4905490)) = box35051_12_gram71_run0 := by decide +kernel

private def box35051_12_gram71_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram71_run0.bind (run row35051Orientation.signs 8 0x50626052604252616451216052406420))).map Grid.toRows)
private def box35051_12_gram71_run8 : Option (Grid 11) := box35051_12_gram71_run8Rows.map Grid.ofRows
private theorem box35051_12_gram71_run8_eq : (box35051_12_gram71_run0.bind (run row35051Orientation.signs 8 0x50626052604252616451216052406420)) = box35051_12_gram71_run8 := by decide +kernel

private theorem box35051_12_gram71_run : box35051_12_gram70_left.bind (run row35051Orientation.signs 16 0x5062605260425261645121605240642042a761956095a26364535091a4905490) = box35051_12_gram71_run8 :=
  run_from_eq row35051Orientation.signs 8 8 0x5062605260425261645121605240642042a761956095a26364535091a4905490 box35051_12_gram71_run0_eq (box35051_12_gram71_run8_eq)

def box35051_12_gram71 : Tree 11 := .close 16 0x5062605260425261645121605240642042a761956095a26364535091a4905490
private theorem box35051_12_gram71_checked : box35051_12_gram71.checkToFrom row35051Orientation.signs (fun _ => false) box35051_12_gram70_left = true :=
  Tree.checkToFrom_close_eq box35051_12_gram71_run (by decide +kernel)

private def box35051_12_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram70_right.bind (run row35051Orientation.signs 8 0x6342643264514231216032505240642042a75296639561956095a263a65350915341a49054909250))).map Grid.toRows)
private def box35051_12_gram72_run0 : Option (Grid 11) := box35051_12_gram72_run0Rows.map Grid.ofRows
private theorem box35051_12_gram72_run0_eq : (box35051_12_gram70_right.bind (run row35051Orientation.signs 8 0x6342643264514231216032505240642042a75296639561956095a263a65350915341a49054909250)) = box35051_12_gram72_run0 := by decide +kernel

private def box35051_12_gram72_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram72_run0.bind (run row35051Orientation.signs 8 0x6342643264514231216032505240642042a7529663956195))).map Grid.toRows)
private def box35051_12_gram72_run8 : Option (Grid 11) := box35051_12_gram72_run8Rows.map Grid.ofRows
private theorem box35051_12_gram72_run8_eq : (box35051_12_gram72_run0.bind (run row35051Orientation.signs 8 0x6342643264514231216032505240642042a7529663956195)) = box35051_12_gram72_run8 := by decide +kernel

private def box35051_12_gram72_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram72_run8.bind (run row35051Orientation.signs 4 0x6342643264514231))).map Grid.toRows)
private def box35051_12_gram72_run16 : Option (Grid 11) := box35051_12_gram72_run16Rows.map Grid.ofRows
private theorem box35051_12_gram72_run16_eq : (box35051_12_gram72_run8.bind (run row35051Orientation.signs 4 0x6342643264514231)) = box35051_12_gram72_run16 := by decide +kernel

private theorem box35051_12_gram72_run : box35051_12_gram70_right.bind (run row35051Orientation.signs 20 0x6342643264514231216032505240642042a75296639561956095a263a65350915341a49054909250) = box35051_12_gram72_run16 :=
  run_from_eq row35051Orientation.signs 8 12 0x6342643264514231216032505240642042a75296639561956095a263a65350915341a49054909250 box35051_12_gram72_run0_eq (run_from_eq row35051Orientation.signs 8 4 0x6342643264514231216032505240642042a7529663956195 box35051_12_gram72_run8_eq (box35051_12_gram72_run16_eq))

def box35051_12_gram72 : Tree 11 := .close 20 0x6342643264514231216032505240642042a75296639561956095a263a65350915341a49054909250
private theorem box35051_12_gram72_checked : box35051_12_gram72.checkToFrom row35051Orientation.signs (fun _ => false) box35051_12_gram70_right = true :=
  Tree.checkToFrom_close_eq box35051_12_gram72_run (by decide +kernel)

def box35051_12_gram70 : Tree 11 := .split 31 0xa398a695a095a981a193a398a9815261a1956195a193a39861988695a395a9858541534140315490a190a095a985859384938193a0834391809150919031 5 9 (-87961694398549) box35051_12_gram71 box35051_12_gram72
private theorem box35051_12_gram70_checked : box35051_12_gram70.checkToFrom row35051Orientation.signs (fun _ => false) box35051_12_gram69_left = true :=
  Tree.checkToFrom_split_eq box35051_12_gram70_run box35051_12_gram70_left_eq box35051_12_gram70_right_eq box35051_12_gram71_checked box35051_12_gram72_checked

private def box35051_12_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram69_right.bind (run row35051Orientation.signs 8 0x8490809140318193a083439180919031))).map Grid.toRows)
private def box35051_12_gram73_run0 : Option (Grid 11) := box35051_12_gram73_run0Rows.map Grid.ofRows
private theorem box35051_12_gram73_run0_eq : (box35051_12_gram69_right.bind (run row35051Orientation.signs 8 0x8490809140318193a083439180919031)) = box35051_12_gram73_run0 := by decide +kernel

private theorem box35051_12_gram73_run : box35051_12_gram69_right.bind (run row35051Orientation.signs 8 0x8490809140318193a083439180919031) = box35051_12_gram73_run0 :=
  box35051_12_gram73_run0_eq

private def box35051_12_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_12_gram73_run0 0 0 5 9 (-87961694398549) false).map Grid.toRows)
private def box35051_12_gram73_left : Option (Grid 11) := box35051_12_gram73_leftRows.map Grid.ofRows
private theorem box35051_12_gram73_left_eq : splitChild? row35051Orientation.signs box35051_12_gram73_run0 0 0 5 9 (-87961694398549) false = box35051_12_gram73_left := by decide +kernel

private def box35051_12_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_12_gram73_run0 0 0 5 9 (-87961694398549) true).map Grid.toRows)
private def box35051_12_gram73_right : Option (Grid 11) := box35051_12_gram73_rightRows.map Grid.ofRows
private theorem box35051_12_gram73_right_eq : splitChild? row35051Orientation.signs box35051_12_gram73_run0 0 0 5 9 (-87961694398549) true = box35051_12_gram73_right := by decide +kernel

private def box35051_12_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram73_left.bind (run row35051Orientation.signs 2 0xa9858593))).map Grid.toRows)
private def box35051_12_gram74_run0 : Option (Grid 11) := box35051_12_gram74_run0Rows.map Grid.ofRows
private theorem box35051_12_gram74_run0_eq : (box35051_12_gram73_left.bind (run row35051Orientation.signs 2 0xa9858593)) = box35051_12_gram74_run0 := by decide +kernel

private theorem box35051_12_gram74_run : box35051_12_gram73_left.bind (run row35051Orientation.signs 2 0xa9858593) = box35051_12_gram74_run0 :=
  box35051_12_gram74_run0_eq

private def box35051_12_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_12_gram74_run0 0 0 1 9 (106353156258487) false).map Grid.toRows)
private def box35051_12_gram74_left : Option (Grid 11) := box35051_12_gram74_leftRows.map Grid.ofRows
private theorem box35051_12_gram74_left_eq : splitChild? row35051Orientation.signs box35051_12_gram74_run0 0 0 1 9 (106353156258487) false = box35051_12_gram74_left := by decide +kernel

private def box35051_12_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_12_gram74_run0 0 0 1 9 (106353156258487) true).map Grid.toRows)
private def box35051_12_gram74_right : Option (Grid 11) := box35051_12_gram74_rightRows.map Grid.ofRows
private theorem box35051_12_gram74_right_eq : splitChild? row35051Orientation.signs box35051_12_gram74_run0 0 0 1 9 (106353156258487) true = box35051_12_gram74_right := by decide +kernel

private def box35051_12_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram74_left.bind (run row35051Orientation.signs 8 0x542042a7a2965296a69554914031a980a4809250a0954391809150919031))).map Grid.toRows)
private def box35051_12_gram75_run0 : Option (Grid 11) := box35051_12_gram75_run0Rows.map Grid.ofRows
private theorem box35051_12_gram75_run0_eq : (box35051_12_gram74_left.bind (run row35051Orientation.signs 8 0x542042a7a2965296a69554914031a980a4809250a0954391809150919031)) = box35051_12_gram75_run0 := by decide +kernel

private def box35051_12_gram75_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram75_run0.bind (run row35051Orientation.signs 7 0x542042a7a2965296a69554914031))).map Grid.toRows)
private def box35051_12_gram75_run8 : Option (Grid 11) := box35051_12_gram75_run8Rows.map Grid.ofRows
private theorem box35051_12_gram75_run8_eq : (box35051_12_gram75_run0.bind (run row35051Orientation.signs 7 0x542042a7a2965296a69554914031)) = box35051_12_gram75_run8 := by decide +kernel

private theorem box35051_12_gram75_run : box35051_12_gram74_left.bind (run row35051Orientation.signs 15 0x542042a7a2965296a69554914031a980a4809250a0954391809150919031) = box35051_12_gram75_run8 :=
  run_from_eq row35051Orientation.signs 8 7 0x542042a7a2965296a69554914031a980a4809250a0954391809150919031 box35051_12_gram75_run0_eq (box35051_12_gram75_run8_eq)

def box35051_12_gram75 : Tree 11 := .close 15 0x542042a7a2965296a69554914031a980a4809250a0954391809150919031
private theorem box35051_12_gram75_checked : box35051_12_gram75.checkToFrom row35051Orientation.signs (fun _ => false) box35051_12_gram74_left = true :=
  Tree.checkToFrom_close_eq box35051_12_gram75_run (by decide +kernel)

private def box35051_12_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram74_right.bind (run row35051Orientation.signs 8 0x32808240324082a742a7a2638740a398a695639570625341a980a480a0956094645354914391809150919031))).map Grid.toRows)
private def box35051_12_gram76_run0 : Option (Grid 11) := box35051_12_gram76_run0Rows.map Grid.ofRows
private theorem box35051_12_gram76_run0_eq : (box35051_12_gram74_right.bind (run row35051Orientation.signs 8 0x32808240324082a742a7a2638740a398a695639570625341a980a480a0956094645354914391809150919031)) = box35051_12_gram76_run0 := by decide +kernel

private def box35051_12_gram76_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram76_run0.bind (run row35051Orientation.signs 8 0x32808240324082a742a7a2638740a398a695639570625341a980a480))).map Grid.toRows)
private def box35051_12_gram76_run8 : Option (Grid 11) := box35051_12_gram76_run8Rows.map Grid.ofRows
private theorem box35051_12_gram76_run8_eq : (box35051_12_gram76_run0.bind (run row35051Orientation.signs 8 0x32808240324082a742a7a2638740a398a695639570625341a980a480)) = box35051_12_gram76_run8 := by decide +kernel

private def box35051_12_gram76_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram76_run8.bind (run row35051Orientation.signs 6 0x32808240324082a742a7a263))).map Grid.toRows)
private def box35051_12_gram76_run16 : Option (Grid 11) := box35051_12_gram76_run16Rows.map Grid.ofRows
private theorem box35051_12_gram76_run16_eq : (box35051_12_gram76_run8.bind (run row35051Orientation.signs 6 0x32808240324082a742a7a263)) = box35051_12_gram76_run16 := by decide +kernel

private theorem box35051_12_gram76_run : box35051_12_gram74_right.bind (run row35051Orientation.signs 22 0x32808240324082a742a7a2638740a398a695639570625341a980a480a0956094645354914391809150919031) = box35051_12_gram76_run16 :=
  run_from_eq row35051Orientation.signs 8 14 0x32808240324082a742a7a2638740a398a695639570625341a980a480a0956094645354914391809150919031 box35051_12_gram76_run0_eq (run_from_eq row35051Orientation.signs 8 6 0x32808240324082a742a7a2638740a398a695639570625341a980a480 box35051_12_gram76_run8_eq (box35051_12_gram76_run16_eq))

def box35051_12_gram76 : Tree 11 := .close 22 0x32808240324082a742a7a2638740a398a695639570625341a980a480a0956094645354914391809150919031
private theorem box35051_12_gram76_checked : box35051_12_gram76.checkToFrom row35051Orientation.signs (fun _ => false) box35051_12_gram74_right = true :=
  Tree.checkToFrom_close_eq box35051_12_gram76_run (by decide +kernel)

def box35051_12_gram74 : Tree 11 := .split 2 0xa9858593 1 9 (106353156258487) box35051_12_gram75 box35051_12_gram76
private theorem box35051_12_gram74_checked : box35051_12_gram74.checkToFrom row35051Orientation.signs (fun _ => false) box35051_12_gram73_left = true :=
  Tree.checkToFrom_split_eq box35051_12_gram74_run box35051_12_gram74_left_eq box35051_12_gram74_right_eq box35051_12_gram75_checked box35051_12_gram76_checked

private def box35051_12_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram73_right.bind (run row35051Orientation.signs 8 0x42636453425332406420321042a7a2635263a4902160a39861985296a6958695a3956395a095a98585415341925061956095549150915490))).map Grid.toRows)
private def box35051_12_gram77_run0 : Option (Grid 11) := box35051_12_gram77_run0Rows.map Grid.ofRows
private theorem box35051_12_gram77_run0_eq : (box35051_12_gram73_right.bind (run row35051Orientation.signs 8 0x42636453425332406420321042a7a2635263a4902160a39861985296a6958695a3956395a095a98585415341925061956095549150915490)) = box35051_12_gram77_run0 := by decide +kernel

private def box35051_12_gram77_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram77_run0.bind (run row35051Orientation.signs 8 0x42636453425332406420321042a7a2635263a4902160a39861985296a6958695a3956395a095a985))).map Grid.toRows)
private def box35051_12_gram77_run8 : Option (Grid 11) := box35051_12_gram77_run8Rows.map Grid.ofRows
private theorem box35051_12_gram77_run8_eq : (box35051_12_gram77_run0.bind (run row35051Orientation.signs 8 0x42636453425332406420321042a7a2635263a4902160a39861985296a6958695a3956395a095a985)) = box35051_12_gram77_run8 := by decide +kernel

private def box35051_12_gram77_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram77_run8.bind (run row35051Orientation.signs 8 0x42636453425332406420321042a7a2635263a4902160a398))).map Grid.toRows)
private def box35051_12_gram77_run16 : Option (Grid 11) := box35051_12_gram77_run16Rows.map Grid.ofRows
private theorem box35051_12_gram77_run16_eq : (box35051_12_gram77_run8.bind (run row35051Orientation.signs 8 0x42636453425332406420321042a7a2635263a4902160a398)) = box35051_12_gram77_run16 := by decide +kernel

private def box35051_12_gram77_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram77_run16.bind (run row35051Orientation.signs 4 0x4263645342533240))).map Grid.toRows)
private def box35051_12_gram77_run24 : Option (Grid 11) := box35051_12_gram77_run24Rows.map Grid.ofRows
private theorem box35051_12_gram77_run24_eq : (box35051_12_gram77_run16.bind (run row35051Orientation.signs 4 0x4263645342533240)) = box35051_12_gram77_run24 := by decide +kernel

private theorem box35051_12_gram77_run : box35051_12_gram73_right.bind (run row35051Orientation.signs 28 0x42636453425332406420321042a7a2635263a4902160a39861985296a6958695a3956395a095a98585415341925061956095549150915490) = box35051_12_gram77_run24 :=
  run_from_eq row35051Orientation.signs 8 20 0x42636453425332406420321042a7a2635263a4902160a39861985296a6958695a3956395a095a98585415341925061956095549150915490 box35051_12_gram77_run0_eq (run_from_eq row35051Orientation.signs 8 12 0x42636453425332406420321042a7a2635263a4902160a39861985296a6958695a3956395a095a985 box35051_12_gram77_run8_eq (run_from_eq row35051Orientation.signs 8 4 0x42636453425332406420321042a7a2635263a4902160a398 box35051_12_gram77_run16_eq (box35051_12_gram77_run24_eq)))

def box35051_12_gram77 : Tree 11 := .close 28 0x42636453425332406420321042a7a2635263a4902160a39861985296a6958695a3956395a095a98585415341925061956095549150915490
private theorem box35051_12_gram77_checked : box35051_12_gram77.checkToFrom row35051Orientation.signs (fun _ => false) box35051_12_gram73_right = true :=
  Tree.checkToFrom_close_eq box35051_12_gram77_run (by decide +kernel)

def box35051_12_gram73 : Tree 11 := .split 8 0x8490809140318193a083439180919031 5 9 (-87961694398549) box35051_12_gram74 box35051_12_gram77
private theorem box35051_12_gram73_checked : box35051_12_gram73.checkToFrom row35051Orientation.signs (fun _ => false) box35051_12_gram69_right = true :=
  Tree.checkToFrom_split_eq box35051_12_gram73_run box35051_12_gram73_left_eq box35051_12_gram73_right_eq box35051_12_gram74_checked box35051_12_gram77_checked

def box35051_12_gram69 : Tree 11 := .split 0 0x0 1 9 (95969509199620) box35051_12_gram70 box35051_12_gram73
private theorem box35051_12_gram69_checked : box35051_12_gram69.checkToFrom row35051Orientation.signs (fun _ => false) box35051_12_gram68_left = true :=
  Tree.checkToFrom_split_eq box35051_12_gram69_run box35051_12_gram69_left_eq box35051_12_gram69_right_eq box35051_12_gram70_checked box35051_12_gram73_checked

private def box35051_12_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram68_right.bind (run row35051Orientation.signs 8 0x509660727062709476a397a17320a398739471947094a983a65397a1a398719497a17194a193a98397a1a398719497a171a4a193a983a481a398a193a983a398a983a398a695a395a195a193a983a398a395a98585935341549060535091))).map Grid.toRows)
private def box35051_12_gram78_run0 : Option (Grid 11) := box35051_12_gram78_run0Rows.map Grid.ofRows
private theorem box35051_12_gram78_run0_eq : (box35051_12_gram68_right.bind (run row35051Orientation.signs 8 0x509660727062709476a397a17320a398739471947094a983a65397a1a398719497a17194a193a98397a1a398719497a171a4a193a983a481a398a193a983a398a983a398a695a395a195a193a983a398a395a98585935341549060535091)) = box35051_12_gram78_run0 := by decide +kernel

private def box35051_12_gram78_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram78_run0.bind (run row35051Orientation.signs 8 0x509660727062709476a397a17320a398739471947094a983a65397a1a398719497a17194a193a98397a1a398719497a171a4a193a983a481a398a193a983a398a983a398a695a395a195a193a983))).map Grid.toRows)
private def box35051_12_gram78_run8 : Option (Grid 11) := box35051_12_gram78_run8Rows.map Grid.ofRows
private theorem box35051_12_gram78_run8_eq : (box35051_12_gram78_run0.bind (run row35051Orientation.signs 8 0x509660727062709476a397a17320a398739471947094a983a65397a1a398719497a17194a193a98397a1a398719497a171a4a193a983a481a398a193a983a398a983a398a695a395a195a193a983)) = box35051_12_gram78_run8 := by decide +kernel

private def box35051_12_gram78_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram78_run8.bind (run row35051Orientation.signs 8 0x509660727062709476a397a17320a398739471947094a983a65397a1a398719497a17194a193a98397a1a398719497a171a4a193a983a481a398a193a983))).map Grid.toRows)
private def box35051_12_gram78_run16 : Option (Grid 11) := box35051_12_gram78_run16Rows.map Grid.ofRows
private theorem box35051_12_gram78_run16_eq : (box35051_12_gram78_run8.bind (run row35051Orientation.signs 8 0x509660727062709476a397a17320a398739471947094a983a65397a1a398719497a17194a193a98397a1a398719497a171a4a193a983a481a398a193a983)) = box35051_12_gram78_run16 := by decide +kernel

private def box35051_12_gram78_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram78_run16.bind (run row35051Orientation.signs 8 0x509660727062709476a397a17320a398739471947094a983a65397a1a398719497a17194a193a98397a1a3987194))).map Grid.toRows)
private def box35051_12_gram78_run24 : Option (Grid 11) := box35051_12_gram78_run24Rows.map Grid.ofRows
private theorem box35051_12_gram78_run24_eq : (box35051_12_gram78_run16.bind (run row35051Orientation.signs 8 0x509660727062709476a397a17320a398739471947094a983a65397a1a398719497a17194a193a98397a1a3987194)) = box35051_12_gram78_run24 := by decide +kernel

private def box35051_12_gram78_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram78_run24.bind (run row35051Orientation.signs 8 0x509660727062709476a397a17320a398739471947094a983a65397a1a398))).map Grid.toRows)
private def box35051_12_gram78_run32 : Option (Grid 11) := box35051_12_gram78_run32Rows.map Grid.ofRows
private theorem box35051_12_gram78_run32_eq : (box35051_12_gram78_run24.bind (run row35051Orientation.signs 8 0x509660727062709476a397a17320a398739471947094a983a65397a1a398)) = box35051_12_gram78_run32 := by decide +kernel

private def box35051_12_gram78_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram78_run32.bind (run row35051Orientation.signs 7 0x509660727062709476a397a17320))).map Grid.toRows)
private def box35051_12_gram78_run40 : Option (Grid 11) := box35051_12_gram78_run40Rows.map Grid.ofRows
private theorem box35051_12_gram78_run40_eq : (box35051_12_gram78_run32.bind (run row35051Orientation.signs 7 0x509660727062709476a397a17320)) = box35051_12_gram78_run40 := by decide +kernel

private theorem box35051_12_gram78_run : box35051_12_gram68_right.bind (run row35051Orientation.signs 47 0x509660727062709476a397a17320a398739471947094a983a65397a1a398719497a17194a193a98397a1a398719497a171a4a193a983a481a398a193a983a398a983a398a695a395a195a193a983a398a395a98585935341549060535091) = box35051_12_gram78_run40 :=
  run_from_eq row35051Orientation.signs 8 39 0x509660727062709476a397a17320a398739471947094a983a65397a1a398719497a17194a193a98397a1a398719497a171a4a193a983a481a398a193a983a398a983a398a695a395a195a193a983a398a395a98585935341549060535091 box35051_12_gram78_run0_eq (run_from_eq row35051Orientation.signs 8 31 0x509660727062709476a397a17320a398739471947094a983a65397a1a398719497a17194a193a98397a1a398719497a171a4a193a983a481a398a193a983a398a983a398a695a395a195a193a983 box35051_12_gram78_run8_eq (run_from_eq row35051Orientation.signs 8 23 0x509660727062709476a397a17320a398739471947094a983a65397a1a398719497a17194a193a98397a1a398719497a171a4a193a983a481a398a193a983 box35051_12_gram78_run16_eq (run_from_eq row35051Orientation.signs 8 15 0x509660727062709476a397a17320a398739471947094a983a65397a1a398719497a17194a193a98397a1a3987194 box35051_12_gram78_run24_eq (run_from_eq row35051Orientation.signs 8 7 0x509660727062709476a397a17320a398739471947094a983a65397a1a398 box35051_12_gram78_run32_eq (box35051_12_gram78_run40_eq)))))

private def box35051_12_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_12_gram78_run40 0 0 1 9 (95969509199620) false).map Grid.toRows)
private def box35051_12_gram78_left : Option (Grid 11) := box35051_12_gram78_leftRows.map Grid.ofRows
private theorem box35051_12_gram78_left_eq : splitChild? row35051Orientation.signs box35051_12_gram78_run40 0 0 1 9 (95969509199620) false = box35051_12_gram78_left := by decide +kernel

private def box35051_12_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_12_gram78_run40 0 0 1 9 (95969509199620) true).map Grid.toRows)
private def box35051_12_gram78_right : Option (Grid 11) := box35051_12_gram78_rightRows.map Grid.ofRows
private theorem box35051_12_gram78_right_eq : splitChild? row35051Orientation.signs box35051_12_gram78_run40 0 0 1 9 (95969509199620) true = box35051_12_gram78_right := by decide +kernel

private def box35051_12_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram78_left.bind (run row35051Orientation.signs 3 0x905190319150))).map Grid.toRows)
private def box35051_12_gram79_run0 : Option (Grid 11) := box35051_12_gram79_run0Rows.map Grid.ofRows
private theorem box35051_12_gram79_run0_eq : (box35051_12_gram78_left.bind (run row35051Orientation.signs 3 0x905190319150)) = box35051_12_gram79_run0 := by decide +kernel

private theorem box35051_12_gram79_run : box35051_12_gram78_left.bind (run row35051Orientation.signs 3 0x905190319150) = box35051_12_gram79_run0 :=
  box35051_12_gram79_run0_eq

def box35051_12_gram79 : Tree 11 := .close 3 0x905190319150
private theorem box35051_12_gram79_checked : box35051_12_gram79.checkToFrom row35051Orientation.signs (fun _ => false) box35051_12_gram78_left = true :=
  Tree.checkToFrom_close_eq box35051_12_gram79_run (by decide +kernel)

private def box35051_12_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram78_right.bind (run row35051Orientation.signs 1 0x9510))).map Grid.toRows)
private def box35051_12_gram80_run0 : Option (Grid 11) := box35051_12_gram80_run0Rows.map Grid.ofRows
private theorem box35051_12_gram80_run0_eq : (box35051_12_gram78_right.bind (run row35051Orientation.signs 1 0x9510)) = box35051_12_gram80_run0 := by decide +kernel

private theorem box35051_12_gram80_run : box35051_12_gram78_right.bind (run row35051Orientation.signs 1 0x9510) = box35051_12_gram80_run0 :=
  box35051_12_gram80_run0_eq

def box35051_12_gram80 : Tree 11 := .close 1 0x9510
private theorem box35051_12_gram80_checked : box35051_12_gram80.checkToFrom row35051Orientation.signs (fun _ => false) box35051_12_gram78_right = true :=
  Tree.checkToFrom_close_eq box35051_12_gram80_run (by decide +kernel)

def box35051_12_gram78 : Tree 11 := .split 47 0x509660727062709476a397a17320a398739471947094a983a65397a1a398719497a17194a193a98397a1a398719497a171a4a193a983a481a398a193a983a398a983a398a695a395a195a193a983a398a395a98585935341549060535091 1 9 (95969509199620) box35051_12_gram79 box35051_12_gram80
private theorem box35051_12_gram78_checked : box35051_12_gram78.checkToFrom row35051Orientation.signs (fun _ => false) box35051_12_gram68_right = true :=
  Tree.checkToFrom_split_eq box35051_12_gram78_run box35051_12_gram78_left_eq box35051_12_gram78_right_eq box35051_12_gram79_checked box35051_12_gram80_checked

def box35051_12_gram68 : Tree 11 := .split 5 0x40318193609343919031 5 9 (-75534551577466) box35051_12_gram69 box35051_12_gram78
private theorem box35051_12_gram68_checked : box35051_12_gram68.checkToFrom row35051Orientation.signs (fun _ => false) box35051_12_gram62_right = true :=
  Tree.checkToFrom_split_eq box35051_12_gram68_run box35051_12_gram68_left_eq box35051_12_gram68_right_eq box35051_12_gram69_checked box35051_12_gram78_checked

def box35051_12_gram62 : Tree 11 := .split 0 0x0 1 9 (75202215081886) box35051_12_gram63 box35051_12_gram68
private theorem box35051_12_gram62_checked : box35051_12_gram62.checkToFrom row35051Orientation.signs (fun _ => false) box35051_12_gram61_left = true :=
  Tree.checkToFrom_split_eq box35051_12_gram62_run box35051_12_gram62_left_eq box35051_12_gram62_right_eq box35051_12_gram63_checked box35051_12_gram68_checked

private def box35051_12_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram61_right.bind (run row35051Orientation.signs 8 0xa398a983a398a685a365a69586958593))).map Grid.toRows)
private def box35051_12_gram81_run0 : Option (Grid 11) := box35051_12_gram81_run0Rows.map Grid.ofRows
private theorem box35051_12_gram81_run0_eq : (box35051_12_gram61_right.bind (run row35051Orientation.signs 8 0xa398a983a398a685a365a69586958593)) = box35051_12_gram81_run0 := by decide +kernel

private theorem box35051_12_gram81_run : box35051_12_gram61_right.bind (run row35051Orientation.signs 8 0xa398a983a398a685a365a69586958593) = box35051_12_gram81_run0 :=
  box35051_12_gram81_run0_eq

private def box35051_12_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_12_gram81_run0 0 0 1 9 (75202215081886) false).map Grid.toRows)
private def box35051_12_gram81_left : Option (Grid 11) := box35051_12_gram81_leftRows.map Grid.ofRows
private theorem box35051_12_gram81_left_eq : splitChild? row35051Orientation.signs box35051_12_gram81_run0 0 0 1 9 (75202215081886) false = box35051_12_gram81_left := by decide +kernel

private def box35051_12_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_12_gram81_run0 0 0 1 9 (75202215081886) true).map Grid.toRows)
private def box35051_12_gram81_right : Option (Grid 11) := box35051_12_gram81_rightRows.map Grid.ofRows
private theorem box35051_12_gram81_right_eq : splitChild? row35051Orientation.signs box35051_12_gram81_run0 0 0 1 9 (75202215081886) true = box35051_12_gram81_right := by decide +kernel

private def box35051_12_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram81_left.bind (run row35051Orientation.signs 8 0x642042a7a295609552636053a981a4816451403154903250a195a1658193a9835263325052106198918443915091))).map Grid.toRows)
private def box35051_12_gram82_run0 : Option (Grid 11) := box35051_12_gram82_run0Rows.map Grid.ofRows
private theorem box35051_12_gram82_run0_eq : (box35051_12_gram81_left.bind (run row35051Orientation.signs 8 0x642042a7a295609552636053a981a4816451403154903250a195a1658193a9835263325052106198918443915091)) = box35051_12_gram82_run0 := by decide +kernel

private def box35051_12_gram82_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram82_run0.bind (run row35051Orientation.signs 8 0x642042a7a295609552636053a981a4816451403154903250a195a1658193))).map Grid.toRows)
private def box35051_12_gram82_run8 : Option (Grid 11) := box35051_12_gram82_run8Rows.map Grid.ofRows
private theorem box35051_12_gram82_run8_eq : (box35051_12_gram82_run0.bind (run row35051Orientation.signs 8 0x642042a7a295609552636053a981a4816451403154903250a195a1658193)) = box35051_12_gram82_run8 := by decide +kernel

private def box35051_12_gram82_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram82_run8.bind (run row35051Orientation.signs 7 0x642042a7a295609552636053a981))).map Grid.toRows)
private def box35051_12_gram82_run16 : Option (Grid 11) := box35051_12_gram82_run16Rows.map Grid.ofRows
private theorem box35051_12_gram82_run16_eq : (box35051_12_gram82_run8.bind (run row35051Orientation.signs 7 0x642042a7a295609552636053a981)) = box35051_12_gram82_run16 := by decide +kernel

private theorem box35051_12_gram82_run : box35051_12_gram81_left.bind (run row35051Orientation.signs 23 0x642042a7a295609552636053a981a4816451403154903250a195a1658193a9835263325052106198918443915091) = box35051_12_gram82_run16 :=
  run_from_eq row35051Orientation.signs 8 15 0x642042a7a295609552636053a981a4816451403154903250a195a1658193a9835263325052106198918443915091 box35051_12_gram82_run0_eq (run_from_eq row35051Orientation.signs 8 7 0x642042a7a295609552636053a981a4816451403154903250a195a1658193 box35051_12_gram82_run8_eq (box35051_12_gram82_run16_eq))

def box35051_12_gram82 : Tree 11 := .close 23 0x642042a7a295609552636053a981a4816451403154903250a195a1658193a9835263325052106198918443915091
private theorem box35051_12_gram82_checked : box35051_12_gram82.checkToFrom row35051Orientation.signs (fun _ => false) box35051_12_gram81_left = true :=
  Tree.checkToFrom_close_eq box35051_12_gram82_run (by decide +kernel)

private def box35051_12_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram81_right.bind (run row35051Orientation.signs 8 0x953153a9a39891a595a3a193a983a398a395a983a398a395a981a195a165a9839563a39861988695a395a965a365a653854153415490a3988193a98343915091))).map Grid.toRows)
private def box35051_12_gram83_run0 : Option (Grid 11) := box35051_12_gram83_run0Rows.map Grid.ofRows
private theorem box35051_12_gram83_run0_eq : (box35051_12_gram81_right.bind (run row35051Orientation.signs 8 0x953153a9a39891a595a3a193a983a398a395a983a398a395a981a195a165a9839563a39861988695a395a965a365a653854153415490a3988193a98343915091)) = box35051_12_gram83_run0 := by decide +kernel

private def box35051_12_gram83_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram83_run0.bind (run row35051Orientation.signs 8 0x953153a9a39891a595a3a193a983a398a395a983a398a395a981a195a165a9839563a39861988695a395a965a365a653))).map Grid.toRows)
private def box35051_12_gram83_run8 : Option (Grid 11) := box35051_12_gram83_run8Rows.map Grid.ofRows
private theorem box35051_12_gram83_run8_eq : (box35051_12_gram83_run0.bind (run row35051Orientation.signs 8 0x953153a9a39891a595a3a193a983a398a395a983a398a395a981a195a165a9839563a39861988695a395a965a365a653)) = box35051_12_gram83_run8 := by decide +kernel

private def box35051_12_gram83_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram83_run8.bind (run row35051Orientation.signs 8 0x953153a9a39891a595a3a193a983a398a395a983a398a395a981a195a165a983))).map Grid.toRows)
private def box35051_12_gram83_run16 : Option (Grid 11) := box35051_12_gram83_run16Rows.map Grid.ofRows
private theorem box35051_12_gram83_run16_eq : (box35051_12_gram83_run8.bind (run row35051Orientation.signs 8 0x953153a9a39891a595a3a193a983a398a395a983a398a395a981a195a165a983)) = box35051_12_gram83_run16 := by decide +kernel

private def box35051_12_gram83_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram83_run16.bind (run row35051Orientation.signs 8 0x953153a9a39891a595a3a193a983a398))).map Grid.toRows)
private def box35051_12_gram83_run24 : Option (Grid 11) := box35051_12_gram83_run24Rows.map Grid.ofRows
private theorem box35051_12_gram83_run24_eq : (box35051_12_gram83_run16.bind (run row35051Orientation.signs 8 0x953153a9a39891a595a3a193a983a398)) = box35051_12_gram83_run24 := by decide +kernel

private theorem box35051_12_gram83_run : box35051_12_gram81_right.bind (run row35051Orientation.signs 32 0x953153a9a39891a595a3a193a983a398a395a983a398a395a981a195a165a9839563a39861988695a395a965a365a653854153415490a3988193a98343915091) = box35051_12_gram83_run24 :=
  run_from_eq row35051Orientation.signs 8 24 0x953153a9a39891a595a3a193a983a398a395a983a398a395a981a195a165a9839563a39861988695a395a965a365a653854153415490a3988193a98343915091 box35051_12_gram83_run0_eq (run_from_eq row35051Orientation.signs 8 16 0x953153a9a39891a595a3a193a983a398a395a983a398a395a981a195a165a9839563a39861988695a395a965a365a653 box35051_12_gram83_run8_eq (run_from_eq row35051Orientation.signs 8 8 0x953153a9a39891a595a3a193a983a398a395a983a398a395a981a195a165a983 box35051_12_gram83_run16_eq (box35051_12_gram83_run24_eq)))

def box35051_12_gram83 : Tree 11 := .close 32 0x953153a9a39891a595a3a193a983a398a395a983a398a395a981a195a165a9839563a39861988695a395a965a365a653854153415490a3988193a98343915091
private theorem box35051_12_gram83_checked : box35051_12_gram83.checkToFrom row35051Orientation.signs (fun _ => false) box35051_12_gram81_right = true :=
  Tree.checkToFrom_close_eq box35051_12_gram83_run (by decide +kernel)

def box35051_12_gram81 : Tree 11 := .split 8 0xa398a983a398a685a365a69586958593 1 9 (75202215081886) box35051_12_gram82 box35051_12_gram83
private theorem box35051_12_gram81_checked : box35051_12_gram81.checkToFrom row35051Orientation.signs (fun _ => false) box35051_12_gram61_right = true :=
  Tree.checkToFrom_split_eq box35051_12_gram81_run box35051_12_gram81_left_eq box35051_12_gram81_right_eq box35051_12_gram82_checked box35051_12_gram83_checked

def box35051_12_gram61 : Tree 11 := .split 0 0x0 5 9 (-50680265935301) box35051_12_gram62 box35051_12_gram81
private theorem box35051_12_gram61_checked : box35051_12_gram61.checkToFrom row35051Orientation.signs (fun _ => false) box35051_12_gram60_left = true :=
  Tree.checkToFrom_split_eq box35051_12_gram61_run box35051_12_gram61_left_eq box35051_12_gram61_right_eq box35051_12_gram62_checked box35051_12_gram81_checked

private theorem box35051_12_gram84_run : box35051_12_gram60_right.bind (run row35051Orientation.signs 0 0x0) = box35051_12_gram60_right :=
  run_from_zero row35051Orientation.signs 0 box35051_12_gram60_right

private def box35051_12_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_12_gram60_right 0 0 5 9 (-50680265935301) false).map Grid.toRows)
private def box35051_12_gram84_left : Option (Grid 11) := box35051_12_gram84_leftRows.map Grid.ofRows
private theorem box35051_12_gram84_left_eq : splitChild? row35051Orientation.signs box35051_12_gram60_right 0 0 5 9 (-50680265935301) false = box35051_12_gram84_left := by decide +kernel

private def box35051_12_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_12_gram60_right 0 0 5 9 (-50680265935301) true).map Grid.toRows)
private def box35051_12_gram84_right : Option (Grid 11) := box35051_12_gram84_rightRows.map Grid.ofRows
private theorem box35051_12_gram84_right_eq : splitChild? row35051Orientation.signs box35051_12_gram60_right 0 0 5 9 (-50680265935301) true = box35051_12_gram84_right := by decide +kernel

private def box35051_12_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram84_left.bind (run row35051Orientation.signs 1 0x9153))).map Grid.toRows)
private def box35051_12_gram85_run0 : Option (Grid 11) := box35051_12_gram85_run0Rows.map Grid.ofRows
private theorem box35051_12_gram85_run0_eq : (box35051_12_gram84_left.bind (run row35051Orientation.signs 1 0x9153)) = box35051_12_gram85_run0 := by decide +kernel

private theorem box35051_12_gram85_run : box35051_12_gram84_left.bind (run row35051Orientation.signs 1 0x9153) = box35051_12_gram85_run0 :=
  box35051_12_gram85_run0_eq

private def box35051_12_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_12_gram85_run0 0 0 1 9 (153541775407247) false).map Grid.toRows)
private def box35051_12_gram85_left : Option (Grid 11) := box35051_12_gram85_leftRows.map Grid.ofRows
private theorem box35051_12_gram85_left_eq : splitChild? row35051Orientation.signs box35051_12_gram85_run0 0 0 1 9 (153541775407247) false = box35051_12_gram85_left := by decide +kernel

private def box35051_12_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_12_gram85_run0 0 0 1 9 (153541775407247) true).map Grid.toRows)
private def box35051_12_gram85_right : Option (Grid 11) := box35051_12_gram85_rightRows.map Grid.ofRows
private theorem box35051_12_gram85_right_eq : splitChild? row35051Orientation.signs box35051_12_gram85_run0 0 0 1 9 (153541775407247) true = box35051_12_gram85_right := by decide +kernel

private def box35051_12_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram85_left.bind (run row35051Orientation.signs 2 0x40314391))).map Grid.toRows)
private def box35051_12_gram86_run0 : Option (Grid 11) := box35051_12_gram86_run0Rows.map Grid.ofRows
private theorem box35051_12_gram86_run0_eq : (box35051_12_gram85_left.bind (run row35051Orientation.signs 2 0x40314391)) = box35051_12_gram86_run0 := by decide +kernel

private theorem box35051_12_gram86_run : box35051_12_gram85_left.bind (run row35051Orientation.signs 2 0x40314391) = box35051_12_gram86_run0 :=
  box35051_12_gram86_run0_eq

private def box35051_12_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_12_gram86_run0 0 0 5 9 (-75534551577466) false).map Grid.toRows)
private def box35051_12_gram86_left : Option (Grid 11) := box35051_12_gram86_leftRows.map Grid.ofRows
private theorem box35051_12_gram86_left_eq : splitChild? row35051Orientation.signs box35051_12_gram86_run0 0 0 5 9 (-75534551577466) false = box35051_12_gram86_left := by decide +kernel

private def box35051_12_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_12_gram86_run0 0 0 5 9 (-75534551577466) true).map Grid.toRows)
private def box35051_12_gram86_right : Option (Grid 11) := box35051_12_gram86_rightRows.map Grid.ofRows
private theorem box35051_12_gram86_right_eq : splitChild? row35051Orientation.signs box35051_12_gram86_run0 0 0 5 9 (-75534551577466) true = box35051_12_gram86_right := by decide +kernel

private theorem box35051_12_gram87_run : box35051_12_gram86_left.bind (run row35051Orientation.signs 0 0x0) = box35051_12_gram86_left :=
  run_from_zero row35051Orientation.signs 0 box35051_12_gram86_left

private def box35051_12_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_12_gram86_left 0 0 1 9 (135139289362300) false).map Grid.toRows)
private def box35051_12_gram87_left : Option (Grid 11) := box35051_12_gram87_leftRows.map Grid.ofRows
private theorem box35051_12_gram87_left_eq : splitChild? row35051Orientation.signs box35051_12_gram86_left 0 0 1 9 (135139289362300) false = box35051_12_gram87_left := by decide +kernel

private def box35051_12_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_12_gram86_left 0 0 1 9 (135139289362300) true).map Grid.toRows)
private def box35051_12_gram87_right : Option (Grid 11) := box35051_12_gram87_rightRows.map Grid.ofRows
private theorem box35051_12_gram87_right_eq : splitChild? row35051Orientation.signs box35051_12_gram86_left 0 0 1 9 (135139289362300) true = box35051_12_gram87_right := by decide +kernel

private def box35051_12_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram87_left.bind (run row35051Orientation.signs 8 0x84904031a08360948093645380435491439150919031))).map Grid.toRows)
private def box35051_12_gram88_run0 : Option (Grid 11) := box35051_12_gram88_run0Rows.map Grid.ofRows
private theorem box35051_12_gram88_run0_eq : (box35051_12_gram87_left.bind (run row35051Orientation.signs 8 0x84904031a08360948093645380435491439150919031)) = box35051_12_gram88_run0 := by decide +kernel

private def box35051_12_gram88_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram88_run0.bind (run row35051Orientation.signs 3 0x84904031a083))).map Grid.toRows)
private def box35051_12_gram88_run8 : Option (Grid 11) := box35051_12_gram88_run8Rows.map Grid.ofRows
private theorem box35051_12_gram88_run8_eq : (box35051_12_gram88_run0.bind (run row35051Orientation.signs 3 0x84904031a083)) = box35051_12_gram88_run8 := by decide +kernel

private theorem box35051_12_gram88_run : box35051_12_gram87_left.bind (run row35051Orientation.signs 11 0x84904031a08360948093645380435491439150919031) = box35051_12_gram88_run8 :=
  run_from_eq row35051Orientation.signs 8 3 0x84904031a08360948093645380435491439150919031 box35051_12_gram88_run0_eq (box35051_12_gram88_run8_eq)

private def box35051_12_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_12_gram88_run8 0 0 5 9 (-87961694398549) false).map Grid.toRows)
private def box35051_12_gram88_left : Option (Grid 11) := box35051_12_gram88_leftRows.map Grid.ofRows
private theorem box35051_12_gram88_left_eq : splitChild? row35051Orientation.signs box35051_12_gram88_run8 0 0 5 9 (-87961694398549) false = box35051_12_gram88_left := by decide +kernel

private def box35051_12_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_12_gram88_run8 0 0 5 9 (-87961694398549) true).map Grid.toRows)
private def box35051_12_gram88_right : Option (Grid 11) := box35051_12_gram88_rightRows.map Grid.ofRows
private theorem box35051_12_gram88_right_eq : splitChild? row35051Orientation.signs box35051_12_gram88_run8 0 0 5 9 (-87961694398549) true = box35051_12_gram88_right := by decide +kernel

private def box35051_12_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram88_left.bind (run row35051Orientation.signs 8 0x32808240324082a742a7a2638740a398a695639570625341a490a980a0956095a985859350915490))).map Grid.toRows)
private def box35051_12_gram89_run0 : Option (Grid 11) := box35051_12_gram89_run0Rows.map Grid.ofRows
private theorem box35051_12_gram89_run0_eq : (box35051_12_gram88_left.bind (run row35051Orientation.signs 8 0x32808240324082a742a7a2638740a398a695639570625341a490a980a0956095a985859350915490)) = box35051_12_gram89_run0 := by decide +kernel

private def box35051_12_gram89_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram89_run0.bind (run row35051Orientation.signs 8 0x32808240324082a742a7a2638740a398a695639570625341))).map Grid.toRows)
private def box35051_12_gram89_run8 : Option (Grid 11) := box35051_12_gram89_run8Rows.map Grid.ofRows
private theorem box35051_12_gram89_run8_eq : (box35051_12_gram89_run0.bind (run row35051Orientation.signs 8 0x32808240324082a742a7a2638740a398a695639570625341)) = box35051_12_gram89_run8 := by decide +kernel

private def box35051_12_gram89_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram89_run8.bind (run row35051Orientation.signs 4 0x32808240324082a7))).map Grid.toRows)
private def box35051_12_gram89_run16 : Option (Grid 11) := box35051_12_gram89_run16Rows.map Grid.ofRows
private theorem box35051_12_gram89_run16_eq : (box35051_12_gram89_run8.bind (run row35051Orientation.signs 4 0x32808240324082a7)) = box35051_12_gram89_run16 := by decide +kernel

private theorem box35051_12_gram89_run : box35051_12_gram88_left.bind (run row35051Orientation.signs 20 0x32808240324082a742a7a2638740a398a695639570625341a490a980a0956095a985859350915490) = box35051_12_gram89_run16 :=
  run_from_eq row35051Orientation.signs 8 12 0x32808240324082a742a7a2638740a398a695639570625341a490a980a0956095a985859350915490 box35051_12_gram89_run0_eq (run_from_eq row35051Orientation.signs 8 4 0x32808240324082a742a7a2638740a398a695639570625341 box35051_12_gram89_run8_eq (box35051_12_gram89_run16_eq))

def box35051_12_gram89 : Tree 11 := .close 20 0x32808240324082a742a7a2638740a398a695639570625341a490a980a0956095a985859350915490
private theorem box35051_12_gram89_checked : box35051_12_gram89.checkToFrom row35051Orientation.signs (fun _ => false) box35051_12_gram88_left = true :=
  Tree.checkToFrom_close_eq box35051_12_gram89_run (by decide +kernel)

private def box35051_12_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram88_right.bind (run row35051Orientation.signs 8 0x32808240324082a742a7a263a4808740a398a6957062a980a0956095a9858593))).map Grid.toRows)
private def box35051_12_gram90_run0 : Option (Grid 11) := box35051_12_gram90_run0Rows.map Grid.ofRows
private theorem box35051_12_gram90_run0_eq : (box35051_12_gram88_right.bind (run row35051Orientation.signs 8 0x32808240324082a742a7a263a4808740a398a6957062a980a0956095a9858593)) = box35051_12_gram90_run0 := by decide +kernel

private def box35051_12_gram90_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram90_run0.bind (run row35051Orientation.signs 8 0x32808240324082a742a7a263a4808740))).map Grid.toRows)
private def box35051_12_gram90_run8 : Option (Grid 11) := box35051_12_gram90_run8Rows.map Grid.ofRows
private theorem box35051_12_gram90_run8_eq : (box35051_12_gram90_run0.bind (run row35051Orientation.signs 8 0x32808240324082a742a7a263a4808740)) = box35051_12_gram90_run8 := by decide +kernel

private theorem box35051_12_gram90_run : box35051_12_gram88_right.bind (run row35051Orientation.signs 16 0x32808240324082a742a7a263a4808740a398a6957062a980a0956095a9858593) = box35051_12_gram90_run8 :=
  run_from_eq row35051Orientation.signs 8 8 0x32808240324082a742a7a263a4808740a398a6957062a980a0956095a9858593 box35051_12_gram90_run0_eq (box35051_12_gram90_run8_eq)

def box35051_12_gram90 : Tree 11 := .close 16 0x32808240324082a742a7a263a4808740a398a6957062a980a0956095a9858593
private theorem box35051_12_gram90_checked : box35051_12_gram90.checkToFrom row35051Orientation.signs (fun _ => false) box35051_12_gram88_right = true :=
  Tree.checkToFrom_close_eq box35051_12_gram90_run (by decide +kernel)

def box35051_12_gram88 : Tree 11 := .split 11 0x84904031a08360948093645380435491439150919031 5 9 (-87961694398549) box35051_12_gram89 box35051_12_gram90
private theorem box35051_12_gram88_checked : box35051_12_gram88.checkToFrom row35051Orientation.signs (fun _ => false) box35051_12_gram87_left = true :=
  Tree.checkToFrom_split_eq box35051_12_gram88_run box35051_12_gram88_left_eq box35051_12_gram88_right_eq box35051_12_gram89_checked box35051_12_gram90_checked

private def box35051_12_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram87_right.bind (run row35051Orientation.signs 8 0x64324381428182613261632184903240823042302130321042a78695a274425343814081326153418031a4908490a9805260215052106195a0956095a985a0656094859381936453804354915391439150919031))).map Grid.toRows)
private def box35051_12_gram91_run0 : Option (Grid 11) := box35051_12_gram91_run0Rows.map Grid.ofRows
private theorem box35051_12_gram91_run0_eq : (box35051_12_gram87_right.bind (run row35051Orientation.signs 8 0x64324381428182613261632184903240823042302130321042a78695a274425343814081326153418031a4908490a9805260215052106195a0956095a985a0656094859381936453804354915391439150919031)) = box35051_12_gram91_run0 := by decide +kernel

private def box35051_12_gram91_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram91_run0.bind (run row35051Orientation.signs 8 0x64324381428182613261632184903240823042302130321042a78695a274425343814081326153418031a4908490a9805260215052106195a0956095a985a06560948593))).map Grid.toRows)
private def box35051_12_gram91_run8 : Option (Grid 11) := box35051_12_gram91_run8Rows.map Grid.ofRows
private theorem box35051_12_gram91_run8_eq : (box35051_12_gram91_run0.bind (run row35051Orientation.signs 8 0x64324381428182613261632184903240823042302130321042a78695a274425343814081326153418031a4908490a9805260215052106195a0956095a985a06560948593)) = box35051_12_gram91_run8 := by decide +kernel

private def box35051_12_gram91_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram91_run8.bind (run row35051Orientation.signs 8 0x64324381428182613261632184903240823042302130321042a78695a274425343814081326153418031a4908490a98052602150))).map Grid.toRows)
private def box35051_12_gram91_run16 : Option (Grid 11) := box35051_12_gram91_run16Rows.map Grid.ofRows
private theorem box35051_12_gram91_run16_eq : (box35051_12_gram91_run8.bind (run row35051Orientation.signs 8 0x64324381428182613261632184903240823042302130321042a78695a274425343814081326153418031a4908490a98052602150)) = box35051_12_gram91_run16 := by decide +kernel

private def box35051_12_gram91_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram91_run16.bind (run row35051Orientation.signs 8 0x64324381428182613261632184903240823042302130321042a78695a274425343814081))).map Grid.toRows)
private def box35051_12_gram91_run24 : Option (Grid 11) := box35051_12_gram91_run24Rows.map Grid.ofRows
private theorem box35051_12_gram91_run24_eq : (box35051_12_gram91_run16.bind (run row35051Orientation.signs 8 0x64324381428182613261632184903240823042302130321042a78695a274425343814081)) = box35051_12_gram91_run24 := by decide +kernel

private def box35051_12_gram91_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram91_run24.bind (run row35051Orientation.signs 8 0x6432438142818261326163218490324082304230))).map Grid.toRows)
private def box35051_12_gram91_run32 : Option (Grid 11) := box35051_12_gram91_run32Rows.map Grid.ofRows
private theorem box35051_12_gram91_run32_eq : (box35051_12_gram91_run24.bind (run row35051Orientation.signs 8 0x6432438142818261326163218490324082304230)) = box35051_12_gram91_run32 := by decide +kernel

private def box35051_12_gram91_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram91_run32.bind (run row35051Orientation.signs 2 0x64324381))).map Grid.toRows)
private def box35051_12_gram91_run40 : Option (Grid 11) := box35051_12_gram91_run40Rows.map Grid.ofRows
private theorem box35051_12_gram91_run40_eq : (box35051_12_gram91_run32.bind (run row35051Orientation.signs 2 0x64324381)) = box35051_12_gram91_run40 := by decide +kernel

private theorem box35051_12_gram91_run : box35051_12_gram87_right.bind (run row35051Orientation.signs 42 0x64324381428182613261632184903240823042302130321042a78695a274425343814081326153418031a4908490a9805260215052106195a0956095a985a0656094859381936453804354915391439150919031) = box35051_12_gram91_run40 :=
  run_from_eq row35051Orientation.signs 8 34 0x64324381428182613261632184903240823042302130321042a78695a274425343814081326153418031a4908490a9805260215052106195a0956095a985a0656094859381936453804354915391439150919031 box35051_12_gram91_run0_eq (run_from_eq row35051Orientation.signs 8 26 0x64324381428182613261632184903240823042302130321042a78695a274425343814081326153418031a4908490a9805260215052106195a0956095a985a06560948593 box35051_12_gram91_run8_eq (run_from_eq row35051Orientation.signs 8 18 0x64324381428182613261632184903240823042302130321042a78695a274425343814081326153418031a4908490a98052602150 box35051_12_gram91_run16_eq (run_from_eq row35051Orientation.signs 8 10 0x64324381428182613261632184903240823042302130321042a78695a274425343814081 box35051_12_gram91_run24_eq (run_from_eq row35051Orientation.signs 8 2 0x6432438142818261326163218490324082304230 box35051_12_gram91_run32_eq (box35051_12_gram91_run40_eq)))))

def box35051_12_gram91 : Tree 11 := .close 42 0x64324381428182613261632184903240823042302130321042a78695a274425343814081326153418031a4908490a9805260215052106195a0956095a985a0656094859381936453804354915391439150919031
private theorem box35051_12_gram91_checked : box35051_12_gram91.checkToFrom row35051Orientation.signs (fun _ => false) box35051_12_gram87_right = true :=
  Tree.checkToFrom_close_eq box35051_12_gram91_run (by decide +kernel)

def box35051_12_gram87 : Tree 11 := .split 0 0x0 1 9 (135139289362300) box35051_12_gram88 box35051_12_gram91
private theorem box35051_12_gram87_checked : box35051_12_gram87.checkToFrom row35051Orientation.signs (fun _ => false) box35051_12_gram86_left = true :=
  Tree.checkToFrom_split_eq box35051_12_gram87_run box35051_12_gram87_left_eq box35051_12_gram87_right_eq box35051_12_gram88_checked box35051_12_gram91_checked

private def box35051_12_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram86_right.bind (run row35051Orientation.signs 8 0xa398a983a083a3988695a395a9858593))).map Grid.toRows)
private def box35051_12_gram92_run0 : Option (Grid 11) := box35051_12_gram92_run0Rows.map Grid.ofRows
private theorem box35051_12_gram92_run0_eq : (box35051_12_gram86_right.bind (run row35051Orientation.signs 8 0xa398a983a083a3988695a395a9858593)) = box35051_12_gram92_run0 := by decide +kernel

private theorem box35051_12_gram92_run : box35051_12_gram86_right.bind (run row35051Orientation.signs 8 0xa398a983a083a3988695a395a9858593) = box35051_12_gram92_run0 :=
  box35051_12_gram92_run0_eq

private def box35051_12_gram92_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_12_gram92_run0 0 0 1 9 (135139289362300) false).map Grid.toRows)
private def box35051_12_gram92_left : Option (Grid 11) := box35051_12_gram92_leftRows.map Grid.ofRows
private theorem box35051_12_gram92_left_eq : splitChild? row35051Orientation.signs box35051_12_gram92_run0 0 0 1 9 (135139289362300) false = box35051_12_gram92_left := by decide +kernel

private def box35051_12_gram92_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_12_gram92_run0 0 0 1 9 (135139289362300) true).map Grid.toRows)
private def box35051_12_gram92_right : Option (Grid 11) := box35051_12_gram92_rightRows.map Grid.ofRows
private theorem box35051_12_gram92_right_eq : splitChild? row35051Orientation.signs box35051_12_gram92_run0 0 0 1 9 (135139289362300) true = box35051_12_gram92_right := by decide +kernel

private def box35051_12_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram92_left.bind (run row35051Orientation.signs 8 0xa091a193a398a980a091a193a398a980a091a193a3988490a98040318230804343818031a0958193a983439150919031))).map Grid.toRows)
private def box35051_12_gram93_run0 : Option (Grid 11) := box35051_12_gram93_run0Rows.map Grid.ofRows
private theorem box35051_12_gram93_run0_eq : (box35051_12_gram92_left.bind (run row35051Orientation.signs 8 0xa091a193a398a980a091a193a398a980a091a193a3988490a98040318230804343818031a0958193a983439150919031)) = box35051_12_gram93_run0 := by decide +kernel

private def box35051_12_gram93_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram93_run0.bind (run row35051Orientation.signs 8 0xa091a193a398a980a091a193a398a980a091a193a3988490a980403182308043))).map Grid.toRows)
private def box35051_12_gram93_run8 : Option (Grid 11) := box35051_12_gram93_run8Rows.map Grid.ofRows
private theorem box35051_12_gram93_run8_eq : (box35051_12_gram93_run0.bind (run row35051Orientation.signs 8 0xa091a193a398a980a091a193a398a980a091a193a3988490a980403182308043)) = box35051_12_gram93_run8 := by decide +kernel

private def box35051_12_gram93_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram93_run8.bind (run row35051Orientation.signs 8 0xa091a193a398a980a091a193a398a980))).map Grid.toRows)
private def box35051_12_gram93_run16 : Option (Grid 11) := box35051_12_gram93_run16Rows.map Grid.ofRows
private theorem box35051_12_gram93_run16_eq : (box35051_12_gram93_run8.bind (run row35051Orientation.signs 8 0xa091a193a398a980a091a193a398a980)) = box35051_12_gram93_run16 := by decide +kernel

private theorem box35051_12_gram93_run : box35051_12_gram92_left.bind (run row35051Orientation.signs 24 0xa091a193a398a980a091a193a398a980a091a193a3988490a98040318230804343818031a0958193a983439150919031) = box35051_12_gram93_run16 :=
  run_from_eq row35051Orientation.signs 8 16 0xa091a193a398a980a091a193a398a980a091a193a3988490a98040318230804343818031a0958193a983439150919031 box35051_12_gram93_run0_eq (run_from_eq row35051Orientation.signs 8 8 0xa091a193a398a980a091a193a398a980a091a193a3988490a980403182308043 box35051_12_gram93_run8_eq (box35051_12_gram93_run16_eq))

private def box35051_12_gram93_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_12_gram93_run16 0 0 5 9 (-63107408756384) false).map Grid.toRows)
private def box35051_12_gram93_left : Option (Grid 11) := box35051_12_gram93_leftRows.map Grid.ofRows
private theorem box35051_12_gram93_left_eq : splitChild? row35051Orientation.signs box35051_12_gram93_run16 0 0 5 9 (-63107408756384) false = box35051_12_gram93_left := by decide +kernel

private def box35051_12_gram93_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_12_gram93_run16 0 0 5 9 (-63107408756384) true).map Grid.toRows)
private def box35051_12_gram93_right : Option (Grid 11) := box35051_12_gram93_rightRows.map Grid.ofRows
private theorem box35051_12_gram93_right_eq : splitChild? row35051Orientation.signs box35051_12_gram93_run16 0 0 5 9 (-63107408756384) true = box35051_12_gram93_right := by decide +kernel

private def box35051_12_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram93_left.bind (run row35051Orientation.signs 8 0x4032436132616341324142316321216032406420612042a7619460942184a263642060a9a39842a7a695a263648142818261a980a480a398a69586956495a09585415490a980a3956195a0955091a980))).map Grid.toRows)
private def box35051_12_gram94_run0 : Option (Grid 11) := box35051_12_gram94_run0Rows.map Grid.ofRows
private theorem box35051_12_gram94_run0_eq : (box35051_12_gram93_left.bind (run row35051Orientation.signs 8 0x4032436132616341324142316321216032406420612042a7619460942184a263642060a9a39842a7a695a263648142818261a980a480a398a69586956495a09585415490a980a3956195a0955091a980)) = box35051_12_gram94_run0 := by decide +kernel

private def box35051_12_gram94_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram94_run0.bind (run row35051Orientation.signs 8 0x4032436132616341324142316321216032406420612042a7619460942184a263642060a9a39842a7a695a263648142818261a980a480a398a69586956495a095))).map Grid.toRows)
private def box35051_12_gram94_run8 : Option (Grid 11) := box35051_12_gram94_run8Rows.map Grid.ofRows
private theorem box35051_12_gram94_run8_eq : (box35051_12_gram94_run0.bind (run row35051Orientation.signs 8 0x4032436132616341324142316321216032406420612042a7619460942184a263642060a9a39842a7a695a263648142818261a980a480a398a69586956495a095)) = box35051_12_gram94_run8 := by decide +kernel

private def box35051_12_gram94_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram94_run8.bind (run row35051Orientation.signs 8 0x4032436132616341324142316321216032406420612042a7619460942184a263642060a9a39842a7a695a26364814281))).map Grid.toRows)
private def box35051_12_gram94_run16 : Option (Grid 11) := box35051_12_gram94_run16Rows.map Grid.ofRows
private theorem box35051_12_gram94_run16_eq : (box35051_12_gram94_run8.bind (run row35051Orientation.signs 8 0x4032436132616341324142316321216032406420612042a7619460942184a263642060a9a39842a7a695a26364814281)) = box35051_12_gram94_run16 := by decide +kernel

private def box35051_12_gram94_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram94_run16.bind (run row35051Orientation.signs 8 0x4032436132616341324142316321216032406420612042a7619460942184a263))).map Grid.toRows)
private def box35051_12_gram94_run24 : Option (Grid 11) := box35051_12_gram94_run24Rows.map Grid.ofRows
private theorem box35051_12_gram94_run24_eq : (box35051_12_gram94_run16.bind (run row35051Orientation.signs 8 0x4032436132616341324142316321216032406420612042a7619460942184a263)) = box35051_12_gram94_run24 := by decide +kernel

private def box35051_12_gram94_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram94_run24.bind (run row35051Orientation.signs 8 0x40324361326163413241423163212160))).map Grid.toRows)
private def box35051_12_gram94_run32 : Option (Grid 11) := box35051_12_gram94_run32Rows.map Grid.ofRows
private theorem box35051_12_gram94_run32_eq : (box35051_12_gram94_run24.bind (run row35051Orientation.signs 8 0x40324361326163413241423163212160)) = box35051_12_gram94_run32 := by decide +kernel

private theorem box35051_12_gram94_run : box35051_12_gram93_left.bind (run row35051Orientation.signs 40 0x4032436132616341324142316321216032406420612042a7619460942184a263642060a9a39842a7a695a263648142818261a980a480a398a69586956495a09585415490a980a3956195a0955091a980) = box35051_12_gram94_run32 :=
  run_from_eq row35051Orientation.signs 8 32 0x4032436132616341324142316321216032406420612042a7619460942184a263642060a9a39842a7a695a263648142818261a980a480a398a69586956495a09585415490a980a3956195a0955091a980 box35051_12_gram94_run0_eq (run_from_eq row35051Orientation.signs 8 24 0x4032436132616341324142316321216032406420612042a7619460942184a263642060a9a39842a7a695a263648142818261a980a480a398a69586956495a095 box35051_12_gram94_run8_eq (run_from_eq row35051Orientation.signs 8 16 0x4032436132616341324142316321216032406420612042a7619460942184a263642060a9a39842a7a695a26364814281 box35051_12_gram94_run16_eq (run_from_eq row35051Orientation.signs 8 8 0x4032436132616341324142316321216032406420612042a7619460942184a263 box35051_12_gram94_run24_eq (box35051_12_gram94_run32_eq))))

def box35051_12_gram94 : Tree 11 := .close 40 0x4032436132616341324142316321216032406420612042a7619460942184a263642060a9a39842a7a695a263648142818261a980a480a398a69586956495a09585415490a980a3956195a0955091a980
private theorem box35051_12_gram94_checked : box35051_12_gram94.checkToFrom row35051Orientation.signs (fun _ => false) box35051_12_gram93_left = true :=
  Tree.checkToFrom_close_eq box35051_12_gram94_run (by decide +kernel)

private def box35051_12_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram93_right.bind (run row35051Orientation.signs 8 0x642060a942a7a296a695a983428192508296529686956495a395925054915391509185415490a480))).map Grid.toRows)
private def box35051_12_gram95_run0 : Option (Grid 11) := box35051_12_gram95_run0Rows.map Grid.ofRows
private theorem box35051_12_gram95_run0_eq : (box35051_12_gram93_right.bind (run row35051Orientation.signs 8 0x642060a942a7a296a695a983428192508296529686956495a395925054915391509185415490a480)) = box35051_12_gram95_run0 := by decide +kernel

private def box35051_12_gram95_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram95_run0.bind (run row35051Orientation.signs 8 0x642060a942a7a296a695a983428192508296529686956495))).map Grid.toRows)
private def box35051_12_gram95_run8 : Option (Grid 11) := box35051_12_gram95_run8Rows.map Grid.ofRows
private theorem box35051_12_gram95_run8_eq : (box35051_12_gram95_run0.bind (run row35051Orientation.signs 8 0x642060a942a7a296a695a983428192508296529686956495)) = box35051_12_gram95_run8 := by decide +kernel

private def box35051_12_gram95_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram95_run8.bind (run row35051Orientation.signs 4 0x642060a942a7a296))).map Grid.toRows)
private def box35051_12_gram95_run16 : Option (Grid 11) := box35051_12_gram95_run16Rows.map Grid.ofRows
private theorem box35051_12_gram95_run16_eq : (box35051_12_gram95_run8.bind (run row35051Orientation.signs 4 0x642060a942a7a296)) = box35051_12_gram95_run16 := by decide +kernel

private theorem box35051_12_gram95_run : box35051_12_gram93_right.bind (run row35051Orientation.signs 20 0x642060a942a7a296a695a983428192508296529686956495a395925054915391509185415490a480) = box35051_12_gram95_run16 :=
  run_from_eq row35051Orientation.signs 8 12 0x642060a942a7a296a695a983428192508296529686956495a395925054915391509185415490a480 box35051_12_gram95_run0_eq (run_from_eq row35051Orientation.signs 8 4 0x642060a942a7a296a695a983428192508296529686956495 box35051_12_gram95_run8_eq (box35051_12_gram95_run16_eq))

def box35051_12_gram95 : Tree 11 := .close 20 0x642060a942a7a296a695a983428192508296529686956495a395925054915391509185415490a480
private theorem box35051_12_gram95_checked : box35051_12_gram95.checkToFrom row35051Orientation.signs (fun _ => false) box35051_12_gram93_right = true :=
  Tree.checkToFrom_close_eq box35051_12_gram95_run (by decide +kernel)

def box35051_12_gram93 : Tree 11 := .split 24 0xa091a193a398a980a091a193a398a980a091a193a3988490a98040318230804343818031a0958193a983439150919031 5 9 (-63107408756384) box35051_12_gram94 box35051_12_gram95
private theorem box35051_12_gram93_checked : box35051_12_gram93.checkToFrom row35051Orientation.signs (fun _ => false) box35051_12_gram92_left = true :=
  Tree.checkToFrom_split_eq box35051_12_gram93_run box35051_12_gram93_left_eq box35051_12_gram93_right_eq box35051_12_gram94_checked box35051_12_gram95_checked

private def box35051_12_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram92_right.bind (run row35051Orientation.signs 8 0x4320321042a732a6a695a274a26343818490a980a48042802180a39882a742a7a695a08340818490a980a48087408230a398a0957062408180318490a9806098a09581938093a9838043439150919031))).map Grid.toRows)
private def box35051_12_gram96_run0 : Option (Grid 11) := box35051_12_gram96_run0Rows.map Grid.ofRows
private theorem box35051_12_gram96_run0_eq : (box35051_12_gram92_right.bind (run row35051Orientation.signs 8 0x4320321042a732a6a695a274a26343818490a980a48042802180a39882a742a7a695a08340818490a980a48087408230a398a0957062408180318490a9806098a09581938093a9838043439150919031)) = box35051_12_gram96_run0 := by decide +kernel

private def box35051_12_gram96_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram96_run0.bind (run row35051Orientation.signs 8 0x4320321042a732a6a695a274a26343818490a980a48042802180a39882a742a7a695a08340818490a980a48087408230a398a0957062408180318490a9806098))).map Grid.toRows)
private def box35051_12_gram96_run8 : Option (Grid 11) := box35051_12_gram96_run8Rows.map Grid.ofRows
private theorem box35051_12_gram96_run8_eq : (box35051_12_gram96_run0.bind (run row35051Orientation.signs 8 0x4320321042a732a6a695a274a26343818490a980a48042802180a39882a742a7a695a08340818490a980a48087408230a398a0957062408180318490a9806098)) = box35051_12_gram96_run8 := by decide +kernel

private def box35051_12_gram96_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram96_run8.bind (run row35051Orientation.signs 8 0x4320321042a732a6a695a274a26343818490a980a48042802180a39882a742a7a695a08340818490a980a48087408230))).map Grid.toRows)
private def box35051_12_gram96_run16 : Option (Grid 11) := box35051_12_gram96_run16Rows.map Grid.ofRows
private theorem box35051_12_gram96_run16_eq : (box35051_12_gram96_run8.bind (run row35051Orientation.signs 8 0x4320321042a732a6a695a274a26343818490a980a48042802180a39882a742a7a695a08340818490a980a48087408230)) = box35051_12_gram96_run16 := by decide +kernel

private def box35051_12_gram96_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram96_run16.bind (run row35051Orientation.signs 8 0x4320321042a732a6a695a274a26343818490a980a48042802180a39882a742a7))).map Grid.toRows)
private def box35051_12_gram96_run24 : Option (Grid 11) := box35051_12_gram96_run24Rows.map Grid.ofRows
private theorem box35051_12_gram96_run24_eq : (box35051_12_gram96_run16.bind (run row35051Orientation.signs 8 0x4320321042a732a6a695a274a26343818490a980a48042802180a39882a742a7)) = box35051_12_gram96_run24 := by decide +kernel

private def box35051_12_gram96_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram96_run24.bind (run row35051Orientation.signs 8 0x4320321042a732a6a695a274a2634381))).map Grid.toRows)
private def box35051_12_gram96_run32 : Option (Grid 11) := box35051_12_gram96_run32Rows.map Grid.ofRows
private theorem box35051_12_gram96_run32_eq : (box35051_12_gram96_run24.bind (run row35051Orientation.signs 8 0x4320321042a732a6a695a274a2634381)) = box35051_12_gram96_run32 := by decide +kernel

private theorem box35051_12_gram96_run : box35051_12_gram92_right.bind (run row35051Orientation.signs 40 0x4320321042a732a6a695a274a26343818490a980a48042802180a39882a742a7a695a08340818490a980a48087408230a398a0957062408180318490a9806098a09581938093a9838043439150919031) = box35051_12_gram96_run32 :=
  run_from_eq row35051Orientation.signs 8 32 0x4320321042a732a6a695a274a26343818490a980a48042802180a39882a742a7a695a08340818490a980a48087408230a398a0957062408180318490a9806098a09581938093a9838043439150919031 box35051_12_gram96_run0_eq (run_from_eq row35051Orientation.signs 8 24 0x4320321042a732a6a695a274a26343818490a980a48042802180a39882a742a7a695a08340818490a980a48087408230a398a0957062408180318490a9806098 box35051_12_gram96_run8_eq (run_from_eq row35051Orientation.signs 8 16 0x4320321042a732a6a695a274a26343818490a980a48042802180a39882a742a7a695a08340818490a980a48087408230 box35051_12_gram96_run16_eq (run_from_eq row35051Orientation.signs 8 8 0x4320321042a732a6a695a274a26343818490a980a48042802180a39882a742a7 box35051_12_gram96_run24_eq (box35051_12_gram96_run32_eq))))

def box35051_12_gram96 : Tree 11 := .close 40 0x4320321042a732a6a695a274a26343818490a980a48042802180a39882a742a7a695a08340818490a980a48087408230a398a0957062408180318490a9806098a09581938093a9838043439150919031
private theorem box35051_12_gram96_checked : box35051_12_gram96.checkToFrom row35051Orientation.signs (fun _ => false) box35051_12_gram92_right = true :=
  Tree.checkToFrom_close_eq box35051_12_gram96_run (by decide +kernel)

def box35051_12_gram92 : Tree 11 := .split 8 0xa398a983a083a3988695a395a9858593 1 9 (135139289362300) box35051_12_gram93 box35051_12_gram96
private theorem box35051_12_gram92_checked : box35051_12_gram92.checkToFrom row35051Orientation.signs (fun _ => false) box35051_12_gram86_right = true :=
  Tree.checkToFrom_split_eq box35051_12_gram92_run box35051_12_gram92_left_eq box35051_12_gram92_right_eq box35051_12_gram93_checked box35051_12_gram96_checked

def box35051_12_gram86 : Tree 11 := .split 2 0x40314391 5 9 (-75534551577466) box35051_12_gram87 box35051_12_gram92
private theorem box35051_12_gram86_checked : box35051_12_gram86.checkToFrom row35051Orientation.signs (fun _ => false) box35051_12_gram85_left = true :=
  Tree.checkToFrom_split_eq box35051_12_gram86_run box35051_12_gram86_left_eq box35051_12_gram86_right_eq box35051_12_gram87_checked box35051_12_gram92_checked

private def box35051_12_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram85_right.bind (run row35051Orientation.signs 8 0x4320321042a7a2744381428140818261326180318490a48082302130321082a786956195a095a985859381939153408132619541854153415431903180312180874082a76195a06581939153438184908740823070624081534195318031603184905310619581938093804354914391509195319031))).map Grid.toRows)
private def box35051_12_gram97_run0 : Option (Grid 11) := box35051_12_gram97_run0Rows.map Grid.ofRows
private theorem box35051_12_gram97_run0_eq : (box35051_12_gram85_right.bind (run row35051Orientation.signs 8 0x4320321042a7a2744381428140818261326180318490a48082302130321082a786956195a095a985859381939153408132619541854153415431903180312180874082a76195a06581939153438184908740823070624081534195318031603184905310619581938093804354914391509195319031)) = box35051_12_gram97_run0 := by decide +kernel

private def box35051_12_gram97_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram97_run0.bind (run row35051Orientation.signs 8 0x4320321042a7a2744381428140818261326180318490a48082302130321082a786956195a095a985859381939153408132619541854153415431903180312180874082a76195a065819391534381849087408230706240815341953180316031849053106195))).map Grid.toRows)
private def box35051_12_gram97_run8 : Option (Grid 11) := box35051_12_gram97_run8Rows.map Grid.ofRows
private theorem box35051_12_gram97_run8_eq : (box35051_12_gram97_run0.bind (run row35051Orientation.signs 8 0x4320321042a7a2744381428140818261326180318490a48082302130321082a786956195a095a985859381939153408132619541854153415431903180312180874082a76195a065819391534381849087408230706240815341953180316031849053106195)) = box35051_12_gram97_run8 := by decide +kernel

private def box35051_12_gram97_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram97_run8.bind (run row35051Orientation.signs 8 0x4320321042a7a2744381428140818261326180318490a48082302130321082a786956195a095a985859381939153408132619541854153415431903180312180874082a76195a0658193915343818490874082307062))).map Grid.toRows)
private def box35051_12_gram97_run16 : Option (Grid 11) := box35051_12_gram97_run16Rows.map Grid.ofRows
private theorem box35051_12_gram97_run16_eq : (box35051_12_gram97_run8.bind (run row35051Orientation.signs 8 0x4320321042a7a2744381428140818261326180318490a48082302130321082a786956195a095a985859381939153408132619541854153415431903180312180874082a76195a0658193915343818490874082307062)) = box35051_12_gram97_run16 := by decide +kernel

private def box35051_12_gram97_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram97_run16.bind (run row35051Orientation.signs 8 0x4320321042a7a2744381428140818261326180318490a48082302130321082a786956195a095a985859381939153408132619541854153415431903180312180874082a76195))).map Grid.toRows)
private def box35051_12_gram97_run24 : Option (Grid 11) := box35051_12_gram97_run24Rows.map Grid.ofRows
private theorem box35051_12_gram97_run24_eq : (box35051_12_gram97_run16.bind (run row35051Orientation.signs 8 0x4320321042a7a2744381428140818261326180318490a48082302130321082a786956195a095a985859381939153408132619541854153415431903180312180874082a76195)) = box35051_12_gram97_run24 := by decide +kernel

private def box35051_12_gram97_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram97_run24.bind (run row35051Orientation.signs 8 0x4320321042a7a2744381428140818261326180318490a48082302130321082a786956195a095a9858593819391534081326195418541))).map Grid.toRows)
private def box35051_12_gram97_run32 : Option (Grid 11) := box35051_12_gram97_run32Rows.map Grid.ofRows
private theorem box35051_12_gram97_run32_eq : (box35051_12_gram97_run24.bind (run row35051Orientation.signs 8 0x4320321042a7a2744381428140818261326180318490a48082302130321082a786956195a095a9858593819391534081326195418541)) = box35051_12_gram97_run32 := by decide +kernel

private def box35051_12_gram97_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram97_run32.bind (run row35051Orientation.signs 8 0x4320321042a7a2744381428140818261326180318490a48082302130321082a786956195a095))).map Grid.toRows)
private def box35051_12_gram97_run40 : Option (Grid 11) := box35051_12_gram97_run40Rows.map Grid.ofRows
private theorem box35051_12_gram97_run40_eq : (box35051_12_gram97_run32.bind (run row35051Orientation.signs 8 0x4320321042a7a2744381428140818261326180318490a48082302130321082a786956195a095)) = box35051_12_gram97_run40 := by decide +kernel

private def box35051_12_gram97_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram97_run40.bind (run row35051Orientation.signs 8 0x4320321042a7a2744381428140818261326180318490))).map Grid.toRows)
private def box35051_12_gram97_run48 : Option (Grid 11) := box35051_12_gram97_run48Rows.map Grid.ofRows
private theorem box35051_12_gram97_run48_eq : (box35051_12_gram97_run40.bind (run row35051Orientation.signs 8 0x4320321042a7a2744381428140818261326180318490)) = box35051_12_gram97_run48 := by decide +kernel

private def box35051_12_gram97_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram97_run48.bind (run row35051Orientation.signs 3 0x4320321042a7))).map Grid.toRows)
private def box35051_12_gram97_run56 : Option (Grid 11) := box35051_12_gram97_run56Rows.map Grid.ofRows
private theorem box35051_12_gram97_run56_eq : (box35051_12_gram97_run48.bind (run row35051Orientation.signs 3 0x4320321042a7)) = box35051_12_gram97_run56 := by decide +kernel

private theorem box35051_12_gram97_run : box35051_12_gram85_right.bind (run row35051Orientation.signs 59 0x4320321042a7a2744381428140818261326180318490a48082302130321082a786956195a095a985859381939153408132619541854153415431903180312180874082a76195a06581939153438184908740823070624081534195318031603184905310619581938093804354914391509195319031) = box35051_12_gram97_run56 :=
  run_from_eq row35051Orientation.signs 8 51 0x4320321042a7a2744381428140818261326180318490a48082302130321082a786956195a095a985859381939153408132619541854153415431903180312180874082a76195a06581939153438184908740823070624081534195318031603184905310619581938093804354914391509195319031 box35051_12_gram97_run0_eq (run_from_eq row35051Orientation.signs 8 43 0x4320321042a7a2744381428140818261326180318490a48082302130321082a786956195a095a985859381939153408132619541854153415431903180312180874082a76195a065819391534381849087408230706240815341953180316031849053106195 box35051_12_gram97_run8_eq (run_from_eq row35051Orientation.signs 8 35 0x4320321042a7a2744381428140818261326180318490a48082302130321082a786956195a095a985859381939153408132619541854153415431903180312180874082a76195a0658193915343818490874082307062 box35051_12_gram97_run16_eq (run_from_eq row35051Orientation.signs 8 27 0x4320321042a7a2744381428140818261326180318490a48082302130321082a786956195a095a985859381939153408132619541854153415431903180312180874082a76195 box35051_12_gram97_run24_eq (run_from_eq row35051Orientation.signs 8 19 0x4320321042a7a2744381428140818261326180318490a48082302130321082a786956195a095a9858593819391534081326195418541 box35051_12_gram97_run32_eq (run_from_eq row35051Orientation.signs 8 11 0x4320321042a7a2744381428140818261326180318490a48082302130321082a786956195a095 box35051_12_gram97_run40_eq (run_from_eq row35051Orientation.signs 8 3 0x4320321042a7a2744381428140818261326180318490 box35051_12_gram97_run48_eq (box35051_12_gram97_run56_eq)))))))

def box35051_12_gram97 : Tree 11 := .close 59 0x4320321042a7a2744381428140818261326180318490a48082302130321082a786956195a095a985859381939153408132619541854153415431903180312180874082a76195a06581939153438184908740823070624081534195318031603184905310619581938093804354914391509195319031
private theorem box35051_12_gram97_checked : box35051_12_gram97.checkToFrom row35051Orientation.signs (fun _ => false) box35051_12_gram85_right = true :=
  Tree.checkToFrom_close_eq box35051_12_gram97_run (by decide +kernel)

def box35051_12_gram85 : Tree 11 := .split 1 0x9153 1 9 (153541775407247) box35051_12_gram86 box35051_12_gram97
private theorem box35051_12_gram85_checked : box35051_12_gram85.checkToFrom row35051Orientation.signs (fun _ => false) box35051_12_gram84_left = true :=
  Tree.checkToFrom_split_eq box35051_12_gram85_run box35051_12_gram85_left_eq box35051_12_gram85_right_eq box35051_12_gram86_checked box35051_12_gram97_checked

private theorem box35051_12_gram98_run : box35051_12_gram84_right.bind (run row35051Orientation.signs 0 0x0) = box35051_12_gram84_right :=
  run_from_zero row35051Orientation.signs 0 box35051_12_gram84_right

private def box35051_12_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_12_gram84_right 0 0 1 9 (158271391552822) false).map Grid.toRows)
private def box35051_12_gram98_left : Option (Grid 11) := box35051_12_gram98_leftRows.map Grid.ofRows
private theorem box35051_12_gram98_left_eq : splitChild? row35051Orientation.signs box35051_12_gram84_right 0 0 1 9 (158271391552822) false = box35051_12_gram98_left := by decide +kernel

private def box35051_12_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_12_gram84_right 0 0 1 9 (158271391552822) true).map Grid.toRows)
private def box35051_12_gram98_right : Option (Grid 11) := box35051_12_gram98_rightRows.map Grid.ofRows
private theorem box35051_12_gram98_right_eq : splitChild? row35051Orientation.signs box35051_12_gram84_right 0 0 1 9 (158271391552822) true = box35051_12_gram98_right := by decide +kernel

private def box35051_12_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram98_left.bind (run row35051Orientation.signs 4 0x4381819343919031))).map Grid.toRows)
private def box35051_12_gram99_run0 : Option (Grid 11) := box35051_12_gram99_run0Rows.map Grid.ofRows
private theorem box35051_12_gram99_run0_eq : (box35051_12_gram98_left.bind (run row35051Orientation.signs 4 0x4381819343919031)) = box35051_12_gram99_run0 := by decide +kernel

private theorem box35051_12_gram99_run : box35051_12_gram98_left.bind (run row35051Orientation.signs 4 0x4381819343919031) = box35051_12_gram99_run0 :=
  box35051_12_gram99_run0_eq

private def box35051_12_gram99_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_12_gram99_run0 0 0 5 9 (-25825980293136) false).map Grid.toRows)
private def box35051_12_gram99_left : Option (Grid 11) := box35051_12_gram99_leftRows.map Grid.ofRows
private theorem box35051_12_gram99_left_eq : splitChild? row35051Orientation.signs box35051_12_gram99_run0 0 0 5 9 (-25825980293136) false = box35051_12_gram99_left := by decide +kernel

private def box35051_12_gram99_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_12_gram99_run0 0 0 5 9 (-25825980293136) true).map Grid.toRows)
private def box35051_12_gram99_right : Option (Grid 11) := box35051_12_gram99_rightRows.map Grid.ofRows
private theorem box35051_12_gram99_right_eq : splitChild? row35051Orientation.signs box35051_12_gram99_run0 0 0 5 9 (-25825980293136) true = box35051_12_gram99_right := by decide +kernel

private def box35051_12_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram99_left.bind (run row35051Orientation.signs 8 0x913090a5a074706240818031a4908490a980762060a9a095a07481937062408190318031a490849060a991a570a4a1938193a9834081a051903180315031a490849053a950a9a39891a5a1938193a983a653a08140818031a39891a5a1938193a98380434391a39891a5a193a983a398a983a398a395a095a983a398a395a983a083a398a395a9858593))).map Grid.toRows)
private def box35051_12_gram100_run0 : Option (Grid 11) := box35051_12_gram100_run0Rows.map Grid.ofRows
private theorem box35051_12_gram100_run0_eq : (box35051_12_gram99_left.bind (run row35051Orientation.signs 8 0x913090a5a074706240818031a4908490a980762060a9a095a07481937062408190318031a490849060a991a570a4a1938193a9834081a051903180315031a490849053a950a9a39891a5a1938193a983a653a08140818031a39891a5a1938193a98380434391a39891a5a193a983a398a983a398a395a095a983a398a395a983a083a398a395a9858593)) = box35051_12_gram100_run0 := by decide +kernel

private def box35051_12_gram100_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram100_run0.bind (run row35051Orientation.signs 8 0x913090a5a074706240818031a4908490a980762060a9a095a07481937062408190318031a490849060a991a570a4a1938193a9834081a051903180315031a490849053a950a9a39891a5a1938193a983a653a08140818031a39891a5a1938193a98380434391a39891a5a193a983a398a983a398a395a095a983))).map Grid.toRows)
private def box35051_12_gram100_run8 : Option (Grid 11) := box35051_12_gram100_run8Rows.map Grid.ofRows
private theorem box35051_12_gram100_run8_eq : (box35051_12_gram100_run0.bind (run row35051Orientation.signs 8 0x913090a5a074706240818031a4908490a980762060a9a095a07481937062408190318031a490849060a991a570a4a1938193a9834081a051903180315031a490849053a950a9a39891a5a1938193a983a653a08140818031a39891a5a1938193a98380434391a39891a5a193a983a398a983a398a395a095a983)) = box35051_12_gram100_run8 := by decide +kernel

private def box35051_12_gram100_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram100_run8.bind (run row35051Orientation.signs 8 0x913090a5a074706240818031a4908490a980762060a9a095a07481937062408190318031a490849060a991a570a4a1938193a9834081a051903180315031a490849053a950a9a39891a5a1938193a983a653a08140818031a39891a5a1938193a98380434391a39891a5))).map Grid.toRows)
private def box35051_12_gram100_run16 : Option (Grid 11) := box35051_12_gram100_run16Rows.map Grid.ofRows
private theorem box35051_12_gram100_run16_eq : (box35051_12_gram100_run8.bind (run row35051Orientation.signs 8 0x913090a5a074706240818031a4908490a980762060a9a095a07481937062408190318031a490849060a991a570a4a1938193a9834081a051903180315031a490849053a950a9a39891a5a1938193a983a653a08140818031a39891a5a1938193a98380434391a39891a5)) = box35051_12_gram100_run16 := by decide +kernel

private def box35051_12_gram100_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram100_run16.bind (run row35051Orientation.signs 8 0x913090a5a074706240818031a4908490a980762060a9a095a07481937062408190318031a490849060a991a570a4a1938193a9834081a051903180315031a490849053a950a9a39891a5a1938193a983a653a08140818031a398))).map Grid.toRows)
private def box35051_12_gram100_run24 : Option (Grid 11) := box35051_12_gram100_run24Rows.map Grid.ofRows
private theorem box35051_12_gram100_run24_eq : (box35051_12_gram100_run16.bind (run row35051Orientation.signs 8 0x913090a5a074706240818031a4908490a980762060a9a095a07481937062408190318031a490849060a991a570a4a1938193a9834081a051903180315031a490849053a950a9a39891a5a1938193a983a653a08140818031a398)) = box35051_12_gram100_run24 := by decide +kernel

private def box35051_12_gram100_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram100_run24.bind (run row35051Orientation.signs 8 0x913090a5a074706240818031a4908490a980762060a9a095a07481937062408190318031a490849060a991a570a4a1938193a9834081a051903180315031a490849053a950a9a39891a5))).map Grid.toRows)
private def box35051_12_gram100_run32 : Option (Grid 11) := box35051_12_gram100_run32Rows.map Grid.ofRows
private theorem box35051_12_gram100_run32_eq : (box35051_12_gram100_run24.bind (run row35051Orientation.signs 8 0x913090a5a074706240818031a4908490a980762060a9a095a07481937062408190318031a490849060a991a570a4a1938193a9834081a051903180315031a490849053a950a9a39891a5)) = box35051_12_gram100_run32 := by decide +kernel

private def box35051_12_gram100_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram100_run32.bind (run row35051Orientation.signs 8 0x913090a5a074706240818031a4908490a980762060a9a095a07481937062408190318031a490849060a991a570a4a1938193a9834081a0519031))).map Grid.toRows)
private def box35051_12_gram100_run40 : Option (Grid 11) := box35051_12_gram100_run40Rows.map Grid.ofRows
private theorem box35051_12_gram100_run40_eq : (box35051_12_gram100_run32.bind (run row35051Orientation.signs 8 0x913090a5a074706240818031a4908490a980762060a9a095a07481937062408190318031a490849060a991a570a4a1938193a9834081a0519031)) = box35051_12_gram100_run40 := by decide +kernel

private def box35051_12_gram100_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram100_run40.bind (run row35051Orientation.signs 8 0x913090a5a074706240818031a4908490a980762060a9a095a07481937062408190318031a490849060a9))).map Grid.toRows)
private def box35051_12_gram100_run48 : Option (Grid 11) := box35051_12_gram100_run48Rows.map Grid.ofRows
private theorem box35051_12_gram100_run48_eq : (box35051_12_gram100_run40.bind (run row35051Orientation.signs 8 0x913090a5a074706240818031a4908490a980762060a9a095a07481937062408190318031a490849060a9)) = box35051_12_gram100_run48 := by decide +kernel

private def box35051_12_gram100_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram100_run48.bind (run row35051Orientation.signs 8 0x913090a5a074706240818031a4908490a980762060a9a095a074))).map Grid.toRows)
private def box35051_12_gram100_run56 : Option (Grid 11) := box35051_12_gram100_run56Rows.map Grid.ofRows
private theorem box35051_12_gram100_run56_eq : (box35051_12_gram100_run48.bind (run row35051Orientation.signs 8 0x913090a5a074706240818031a4908490a980762060a9a095a074)) = box35051_12_gram100_run56 := by decide +kernel

private def box35051_12_gram100_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram100_run56.bind (run row35051Orientation.signs 5 0x913090a5a07470624081))).map Grid.toRows)
private def box35051_12_gram100_run64 : Option (Grid 11) := box35051_12_gram100_run64Rows.map Grid.ofRows
private theorem box35051_12_gram100_run64_eq : (box35051_12_gram100_run56.bind (run row35051Orientation.signs 5 0x913090a5a07470624081)) = box35051_12_gram100_run64 := by decide +kernel

private theorem box35051_12_gram100_run : box35051_12_gram99_left.bind (run row35051Orientation.signs 69 0x913090a5a074706240818031a4908490a980762060a9a095a07481937062408190318031a490849060a991a570a4a1938193a9834081a051903180315031a490849053a950a9a39891a5a1938193a983a653a08140818031a39891a5a1938193a98380434391a39891a5a193a983a398a983a398a395a095a983a398a395a983a083a398a395a9858593) = box35051_12_gram100_run64 :=
  run_from_eq row35051Orientation.signs 8 61 0x913090a5a074706240818031a4908490a980762060a9a095a07481937062408190318031a490849060a991a570a4a1938193a9834081a051903180315031a490849053a950a9a39891a5a1938193a983a653a08140818031a39891a5a1938193a98380434391a39891a5a193a983a398a983a398a395a095a983a398a395a983a083a398a395a9858593 box35051_12_gram100_run0_eq (run_from_eq row35051Orientation.signs 8 53 0x913090a5a074706240818031a4908490a980762060a9a095a07481937062408190318031a490849060a991a570a4a1938193a9834081a051903180315031a490849053a950a9a39891a5a1938193a983a653a08140818031a39891a5a1938193a98380434391a39891a5a193a983a398a983a398a395a095a983 box35051_12_gram100_run8_eq (run_from_eq row35051Orientation.signs 8 45 0x913090a5a074706240818031a4908490a980762060a9a095a07481937062408190318031a490849060a991a570a4a1938193a9834081a051903180315031a490849053a950a9a39891a5a1938193a983a653a08140818031a39891a5a1938193a98380434391a39891a5 box35051_12_gram100_run16_eq (run_from_eq row35051Orientation.signs 8 37 0x913090a5a074706240818031a4908490a980762060a9a095a07481937062408190318031a490849060a991a570a4a1938193a9834081a051903180315031a490849053a950a9a39891a5a1938193a983a653a08140818031a398 box35051_12_gram100_run24_eq (run_from_eq row35051Orientation.signs 8 29 0x913090a5a074706240818031a4908490a980762060a9a095a07481937062408190318031a490849060a991a570a4a1938193a9834081a051903180315031a490849053a950a9a39891a5 box35051_12_gram100_run32_eq (run_from_eq row35051Orientation.signs 8 21 0x913090a5a074706240818031a4908490a980762060a9a095a07481937062408190318031a490849060a991a570a4a1938193a9834081a0519031 box35051_12_gram100_run40_eq (run_from_eq row35051Orientation.signs 8 13 0x913090a5a074706240818031a4908490a980762060a9a095a07481937062408190318031a490849060a9 box35051_12_gram100_run48_eq (run_from_eq row35051Orientation.signs 8 5 0x913090a5a074706240818031a4908490a980762060a9a095a074 box35051_12_gram100_run56_eq (box35051_12_gram100_run64_eq))))))))

def box35051_12_gram100 : Tree 11 := .close 69 0x913090a5a074706240818031a4908490a980762060a9a095a07481937062408190318031a490849060a991a570a4a1938193a9834081a051903180315031a490849053a950a9a39891a5a1938193a983a653a08140818031a39891a5a1938193a98380434391a39891a5a193a983a398a983a398a395a095a983a398a395a983a083a398a395a9858593
private theorem box35051_12_gram100_checked : box35051_12_gram100.checkToFrom row35051Orientation.signs (fun _ => false) box35051_12_gram99_left = true :=
  Tree.checkToFrom_close_eq box35051_12_gram100_run (by decide +kernel)

private def box35051_12_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram99_right.bind (run row35051Orientation.signs 4 0x5431549053965091))).map Grid.toRows)
private def box35051_12_gram101_run0 : Option (Grid 11) := box35051_12_gram101_run0Rows.map Grid.ofRows
private theorem box35051_12_gram101_run0_eq : (box35051_12_gram99_right.bind (run row35051Orientation.signs 4 0x5431549053965091)) = box35051_12_gram101_run0 := by decide +kernel

private theorem box35051_12_gram101_run : box35051_12_gram99_right.bind (run row35051Orientation.signs 4 0x5431549053965091) = box35051_12_gram101_run0 :=
  box35051_12_gram101_run0_eq

def box35051_12_gram101 : Tree 11 := .close 4 0x5431549053965091
private theorem box35051_12_gram101_checked : box35051_12_gram101.checkToFrom row35051Orientation.signs (fun _ => false) box35051_12_gram99_right = true :=
  Tree.checkToFrom_close_eq box35051_12_gram101_run (by decide +kernel)

def box35051_12_gram99 : Tree 11 := .split 4 0x4381819343919031 5 9 (-25825980293136) box35051_12_gram100 box35051_12_gram101
private theorem box35051_12_gram99_checked : box35051_12_gram99.checkToFrom row35051Orientation.signs (fun _ => false) box35051_12_gram98_left = true :=
  Tree.checkToFrom_split_eq box35051_12_gram99_run box35051_12_gram99_left_eq box35051_12_gram99_right_eq box35051_12_gram100_checked box35051_12_gram101_checked

private def box35051_12_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram98_right.bind (run row35051Orientation.signs 8 0x84904081803184908193804343919031))).map Grid.toRows)
private def box35051_12_gram102_run0 : Option (Grid 11) := box35051_12_gram102_run0Rows.map Grid.ofRows
private theorem box35051_12_gram102_run0_eq : (box35051_12_gram98_right.bind (run row35051Orientation.signs 8 0x84904081803184908193804343919031)) = box35051_12_gram102_run0 := by decide +kernel

private theorem box35051_12_gram102_run : box35051_12_gram98_right.bind (run row35051Orientation.signs 8 0x84904081803184908193804343919031) = box35051_12_gram102_run0 :=
  box35051_12_gram102_run0_eq

private def box35051_12_gram102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_12_gram102_run0 0 0 5 9 (-25825980293136) false).map Grid.toRows)
private def box35051_12_gram102_left : Option (Grid 11) := box35051_12_gram102_leftRows.map Grid.ofRows
private theorem box35051_12_gram102_left_eq : splitChild? row35051Orientation.signs box35051_12_gram102_run0 0 0 5 9 (-25825980293136) false = box35051_12_gram102_left := by decide +kernel

private def box35051_12_gram102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_12_gram102_run0 0 0 5 9 (-25825980293136) true).map Grid.toRows)
private def box35051_12_gram102_right : Option (Grid 11) := box35051_12_gram102_rightRows.map Grid.ofRows
private theorem box35051_12_gram102_right_eq : splitChild? row35051Orientation.signs box35051_12_gram102_run0 0 0 5 9 (-25825980293136) true = box35051_12_gram102_right := by decide +kernel

private def box35051_12_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram102_left.bind (run row35051Orientation.signs 8 0x328082403240321042a7a27442818261a480218082a78695a0838261874085a9a3988695a395a98370626031a398a3956195a9858593))).map Grid.toRows)
private def box35051_12_gram103_run0 : Option (Grid 11) := box35051_12_gram103_run0Rows.map Grid.ofRows
private theorem box35051_12_gram103_run0_eq : (box35051_12_gram102_left.bind (run row35051Orientation.signs 8 0x328082403240321042a7a27442818261a480218082a78695a0838261874085a9a3988695a395a98370626031a398a3956195a9858593)) = box35051_12_gram103_run0 := by decide +kernel

private def box35051_12_gram103_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram103_run0.bind (run row35051Orientation.signs 8 0x328082403240321042a7a27442818261a480218082a78695a0838261874085a9a3988695a395))).map Grid.toRows)
private def box35051_12_gram103_run8 : Option (Grid 11) := box35051_12_gram103_run8Rows.map Grid.ofRows
private theorem box35051_12_gram103_run8_eq : (box35051_12_gram103_run0.bind (run row35051Orientation.signs 8 0x328082403240321042a7a27442818261a480218082a78695a0838261874085a9a3988695a395)) = box35051_12_gram103_run8 := by decide +kernel

private def box35051_12_gram103_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram103_run8.bind (run row35051Orientation.signs 8 0x328082403240321042a7a27442818261a480218082a7))).map Grid.toRows)
private def box35051_12_gram103_run16 : Option (Grid 11) := box35051_12_gram103_run16Rows.map Grid.ofRows
private theorem box35051_12_gram103_run16_eq : (box35051_12_gram103_run8.bind (run row35051Orientation.signs 8 0x328082403240321042a7a27442818261a480218082a7)) = box35051_12_gram103_run16 := by decide +kernel

private def box35051_12_gram103_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram103_run16.bind (run row35051Orientation.signs 3 0x328082403240))).map Grid.toRows)
private def box35051_12_gram103_run24 : Option (Grid 11) := box35051_12_gram103_run24Rows.map Grid.ofRows
private theorem box35051_12_gram103_run24_eq : (box35051_12_gram103_run16.bind (run row35051Orientation.signs 3 0x328082403240)) = box35051_12_gram103_run24 := by decide +kernel

private theorem box35051_12_gram103_run : box35051_12_gram102_left.bind (run row35051Orientation.signs 27 0x328082403240321042a7a27442818261a480218082a78695a0838261874085a9a3988695a395a98370626031a398a3956195a9858593) = box35051_12_gram103_run24 :=
  run_from_eq row35051Orientation.signs 8 19 0x328082403240321042a7a27442818261a480218082a78695a0838261874085a9a3988695a395a98370626031a398a3956195a9858593 box35051_12_gram103_run0_eq (run_from_eq row35051Orientation.signs 8 11 0x328082403240321042a7a27442818261a480218082a78695a0838261874085a9a3988695a395 box35051_12_gram103_run8_eq (run_from_eq row35051Orientation.signs 8 3 0x328082403240321042a7a27442818261a480218082a7 box35051_12_gram103_run16_eq (box35051_12_gram103_run24_eq)))

def box35051_12_gram103 : Tree 11 := .close 27 0x328082403240321042a7a27442818261a480218082a78695a0838261874085a9a3988695a395a98370626031a398a3956195a9858593
private theorem box35051_12_gram103_checked : box35051_12_gram103.checkToFrom row35051Orientation.signs (fun _ => false) box35051_12_gram102_left = true :=
  Tree.checkToFrom_close_eq box35051_12_gram103_run (by decide +kernel)

private def box35051_12_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram102_right.bind (run row35051Orientation.signs 8 0xa0747082826187a0a48021505210a095a9858593956361537062503160985098859653968695639561958593))).map Grid.toRows)
private def box35051_12_gram104_run0 : Option (Grid 11) := box35051_12_gram104_run0Rows.map Grid.ofRows
private theorem box35051_12_gram104_run0_eq : (box35051_12_gram102_right.bind (run row35051Orientation.signs 8 0xa0747082826187a0a48021505210a095a9858593956361537062503160985098859653968695639561958593)) = box35051_12_gram104_run0 := by decide +kernel

private def box35051_12_gram104_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram104_run0.bind (run row35051Orientation.signs 8 0xa0747082826187a0a48021505210a095a98585939563615370625031))).map Grid.toRows)
private def box35051_12_gram104_run8 : Option (Grid 11) := box35051_12_gram104_run8Rows.map Grid.ofRows
private theorem box35051_12_gram104_run8_eq : (box35051_12_gram104_run0.bind (run row35051Orientation.signs 8 0xa0747082826187a0a48021505210a095a98585939563615370625031)) = box35051_12_gram104_run8 := by decide +kernel

private def box35051_12_gram104_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_12_gram104_run8.bind (run row35051Orientation.signs 6 0xa0747082826187a0a4802150))).map Grid.toRows)
private def box35051_12_gram104_run16 : Option (Grid 11) := box35051_12_gram104_run16Rows.map Grid.ofRows
private theorem box35051_12_gram104_run16_eq : (box35051_12_gram104_run8.bind (run row35051Orientation.signs 6 0xa0747082826187a0a4802150)) = box35051_12_gram104_run16 := by decide +kernel

private theorem box35051_12_gram104_run : box35051_12_gram102_right.bind (run row35051Orientation.signs 22 0xa0747082826187a0a48021505210a095a9858593956361537062503160985098859653968695639561958593) = box35051_12_gram104_run16 :=
  run_from_eq row35051Orientation.signs 8 14 0xa0747082826187a0a48021505210a095a9858593956361537062503160985098859653968695639561958593 box35051_12_gram104_run0_eq (run_from_eq row35051Orientation.signs 8 6 0xa0747082826187a0a48021505210a095a98585939563615370625031 box35051_12_gram104_run8_eq (box35051_12_gram104_run16_eq))

def box35051_12_gram104 : Tree 11 := .close 22 0xa0747082826187a0a48021505210a095a9858593956361537062503160985098859653968695639561958593
private theorem box35051_12_gram104_checked : box35051_12_gram104.checkToFrom row35051Orientation.signs (fun _ => false) box35051_12_gram102_right = true :=
  Tree.checkToFrom_close_eq box35051_12_gram104_run (by decide +kernel)

def box35051_12_gram102 : Tree 11 := .split 8 0x84904081803184908193804343919031 5 9 (-25825980293136) box35051_12_gram103 box35051_12_gram104
private theorem box35051_12_gram102_checked : box35051_12_gram102.checkToFrom row35051Orientation.signs (fun _ => false) box35051_12_gram98_right = true :=
  Tree.checkToFrom_split_eq box35051_12_gram102_run box35051_12_gram102_left_eq box35051_12_gram102_right_eq box35051_12_gram103_checked box35051_12_gram104_checked

def box35051_12_gram98 : Tree 11 := .split 0 0x0 1 9 (158271391552822) box35051_12_gram99 box35051_12_gram102
private theorem box35051_12_gram98_checked : box35051_12_gram98.checkToFrom row35051Orientation.signs (fun _ => false) box35051_12_gram84_right = true :=
  Tree.checkToFrom_split_eq box35051_12_gram98_run box35051_12_gram98_left_eq box35051_12_gram98_right_eq box35051_12_gram99_checked box35051_12_gram102_checked

def box35051_12_gram84 : Tree 11 := .split 0 0x0 5 9 (-50680265935301) box35051_12_gram85 box35051_12_gram98
private theorem box35051_12_gram84_checked : box35051_12_gram84.checkToFrom row35051Orientation.signs (fun _ => false) box35051_12_gram60_right = true :=
  Tree.checkToFrom_split_eq box35051_12_gram84_run box35051_12_gram84_left_eq box35051_12_gram84_right_eq box35051_12_gram85_checked box35051_12_gram98_checked

def box35051_12_gram60 : Tree 11 := .split 0 0x0 1 9 (116736803317354) box35051_12_gram61 box35051_12_gram84
private theorem box35051_12_gram60_checked : box35051_12_gram60.checkToFrom row35051Orientation.signs (fun _ => false) box35051_12_gram0_right = true :=
  Tree.checkToFrom_split_eq box35051_12_gram60_run box35051_12_gram60_left_eq box35051_12_gram60_right_eq box35051_12_gram61_checked box35051_12_gram84_checked

def box35051_12_gram0 : Tree 11 := .split 10 0x2130321021303210213032102130321021303210 5 9 (-100388837219631) box35051_12_gram1 box35051_12_gram60
private theorem box35051_12_gram0_checked : box35051_12_gram0.checkToFrom row35051Orientation.signs (fun _ => false) box35051_12_start = true :=
  Tree.checkToFrom_split_eq box35051_12_gram0_run box35051_12_gram0_left_eq box35051_12_gram0_right_eq box35051_12_gram1_checked box35051_12_gram60_checked

def box35051_12 : CoherenceTree 11 := .box box35051_12_gram0

theorem box35051_12_checked : box35051_12.withAngles row35051Pattern row35051Orientation.signs row35051Cuts
    (fun _ _ => false) (199376114722296, 199805979788291) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row35051Pattern) (s := row35051Orientation.signs) (cuts := row35051Cuts)
    (finish := (fun _ _ => false)) (b := (199376114722296, 199805979788291)) (t := box35051_12_gram0)
    box35051_12_start_eq box35051_12_gram0_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
