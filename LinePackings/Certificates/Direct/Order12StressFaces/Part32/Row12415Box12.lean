module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part32.Row12415Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part32.Row12415Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12415 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12415_12_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12415Pattern row12415Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
private def box12415_12_start : Option (Grid 12) := box12415_12_startRows.map Grid.ofRows
private theorem box12415_12_start_eq : (some (angleStart row12415Pattern row12415Cuts (208221114021707, 208590549928640))) = box12415_12_start := by decide +kernel

private def box12415_12_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_12_start.bind (run row12415Orientation.signs 9 0x213061a48143a372637260724381a2713270))).map Grid.toRows)
private def box12415_12_gram0_run0 : Option (Grid 12) := box12415_12_gram0_run0Rows.map Grid.ofRows
private theorem box12415_12_gram0_run0_eq : (box12415_12_start.bind (run row12415Orientation.signs 9 0x213061a48143a372637260724381a2713270)) = box12415_12_gram0_run0 := by decide +kernel

private theorem box12415_12_gram0_run : box12415_12_start.bind (run row12415Orientation.signs 9 0x213061a48143a372637260724381a2713270) = box12415_12_gram0_run0 :=
  box12415_12_gram0_run0_eq

private def box12415_12_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_12_gram0_run0 0 0 3 5 (-113281468874553) false).map Grid.toRows)
private def box12415_12_gram0_left : Option (Grid 12) := box12415_12_gram0_leftRows.map Grid.ofRows
private theorem box12415_12_gram0_left_eq : splitChild? row12415Orientation.signs box12415_12_gram0_run0 0 0 3 5 (-113281468874553) false = box12415_12_gram0_left := by decide +kernel

private def box12415_12_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_12_gram0_run0 0 0 3 5 (-113281468874553) true).map Grid.toRows)
private def box12415_12_gram0_right : Option (Grid 12) := box12415_12_gram0_rightRows.map Grid.ofRows
private theorem box12415_12_gram0_right_eq : splitChild? row12415Orientation.signs box12415_12_gram0_run0 0 0 3 5 (-113281468874553) true = box12415_12_gram0_right := by decide +kernel

private def box12415_12_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_12_gram0_left.bind (run row12415Orientation.signs 9 0x53a7a543a3212130321021a4a2544253a543))).map Grid.toRows)
private def box12415_12_gram1_run0 : Option (Grid 12) := box12415_12_gram1_run0Rows.map Grid.ofRows
private theorem box12415_12_gram1_run0_eq : (box12415_12_gram0_left.bind (run row12415Orientation.signs 9 0x53a7a543a3212130321021a4a2544253a543)) = box12415_12_gram1_run0 := by decide +kernel

private theorem box12415_12_gram1_run : box12415_12_gram0_left.bind (run row12415Orientation.signs 9 0x53a7a543a3212130321021a4a2544253a543) = box12415_12_gram1_run0 :=
  box12415_12_gram1_run0_eq

def box12415_12_gram1 : Tree 12 := .close 9 0x53a7a543a3212130321021a4a2544253a543
private theorem box12415_12_gram1_checked : box12415_12_gram1.checkToFrom row12415Orientation.signs (fun _ => false) box12415_12_gram0_left = true :=
  Tree.checkToFrom_close_eq box12415_12_gram1_run (by decide +kernel)

private def box12415_12_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_12_gram0_right.bind (run row12415Orientation.signs 31 0xb4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba64b4a9ba64))).map Grid.toRows)
private def box12415_12_gram2_run0 : Option (Grid 12) := box12415_12_gram2_run0Rows.map Grid.ofRows
private theorem box12415_12_gram2_run0_eq : (box12415_12_gram0_right.bind (run row12415Orientation.signs 31 0xb4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba64b4a9ba64)) = box12415_12_gram2_run0 := by decide +kernel

private theorem box12415_12_gram2_run : box12415_12_gram0_right.bind (run row12415Orientation.signs 31 0xb4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba64b4a9ba64) = box12415_12_gram2_run0 :=
  box12415_12_gram2_run0_eq

private def box12415_12_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_12_gram2_run0 0 0 1 5 (115751212583107) false).map Grid.toRows)
private def box12415_12_gram2_left : Option (Grid 12) := box12415_12_gram2_leftRows.map Grid.ofRows
private theorem box12415_12_gram2_left_eq : splitChild? row12415Orientation.signs box12415_12_gram2_run0 0 0 1 5 (115751212583107) false = box12415_12_gram2_left := by decide +kernel

private def box12415_12_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_12_gram2_run0 0 0 1 5 (115751212583107) true).map Grid.toRows)
private def box12415_12_gram2_right : Option (Grid 12) := box12415_12_gram2_rightRows.map Grid.ofRows
private theorem box12415_12_gram2_right_eq : splitChild? row12415Orientation.signs box12415_12_gram2_run0 0 0 1 5 (115751212583107) true = box12415_12_gram2_right := by decide +kernel

private def box12415_12_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_12_gram2_left.bind (run row12415Orientation.signs 6 0xba94b4a9ba94b4a9ba94ba64))).map Grid.toRows)
private def box12415_12_gram3_run0 : Option (Grid 12) := box12415_12_gram3_run0Rows.map Grid.ofRows
private theorem box12415_12_gram3_run0_eq : (box12415_12_gram2_left.bind (run row12415Orientation.signs 6 0xba94b4a9ba94b4a9ba94ba64)) = box12415_12_gram3_run0 := by decide +kernel

private theorem box12415_12_gram3_run : box12415_12_gram2_left.bind (run row12415Orientation.signs 6 0xba94b4a9ba94b4a9ba94ba64) = box12415_12_gram3_run0 :=
  box12415_12_gram3_run0_eq

private def box12415_12_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_12_gram3_run0 0 0 3 5 (-69934815179506) false).map Grid.toRows)
private def box12415_12_gram3_left : Option (Grid 12) := box12415_12_gram3_leftRows.map Grid.ofRows
private theorem box12415_12_gram3_left_eq : splitChild? row12415Orientation.signs box12415_12_gram3_run0 0 0 3 5 (-69934815179506) false = box12415_12_gram3_left := by decide +kernel

private def box12415_12_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_12_gram3_run0 0 0 3 5 (-69934815179506) true).map Grid.toRows)
private def box12415_12_gram3_right : Option (Grid 12) := box12415_12_gram3_rightRows.map Grid.ofRows
private theorem box12415_12_gram3_right_eq : splitChild? row12415Orientation.signs box12415_12_gram3_run0 0 0 3 5 (-69934815179506) true = box12415_12_gram3_right := by decide +kernel

private def box12415_12_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_12_gram3_left.bind (run row12415Orientation.signs 1 0x4253))).map Grid.toRows)
private def box12415_12_gram4_run0 : Option (Grid 12) := box12415_12_gram4_run0Rows.map Grid.ofRows
private theorem box12415_12_gram4_run0_eq : (box12415_12_gram3_left.bind (run row12415Orientation.signs 1 0x4253)) = box12415_12_gram4_run0 := by decide +kernel

private theorem box12415_12_gram4_run : box12415_12_gram3_left.bind (run row12415Orientation.signs 1 0x4253) = box12415_12_gram4_run0 :=
  box12415_12_gram4_run0_eq

private def box12415_12_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_12_gram4_run0 0 0 1 5 (73201915044437) false).map Grid.toRows)
private def box12415_12_gram4_left : Option (Grid 12) := box12415_12_gram4_leftRows.map Grid.ofRows
private theorem box12415_12_gram4_left_eq : splitChild? row12415Orientation.signs box12415_12_gram4_run0 0 0 1 5 (73201915044437) false = box12415_12_gram4_left := by decide +kernel

private def box12415_12_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_12_gram4_run0 0 0 1 5 (73201915044437) true).map Grid.toRows)
private def box12415_12_gram4_right : Option (Grid 12) := box12415_12_gram4_rightRows.map Grid.ofRows
private theorem box12415_12_gram4_right_eq : splitChild? row12415Orientation.signs box12415_12_gram4_run0 0 0 1 5 (73201915044437) true = box12415_12_gram4_right := by decide +kernel

private def box12415_12_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_12_gram4_left.bind (run row12415Orientation.signs 4 0xa54151a4a154a571))).map Grid.toRows)
private def box12415_12_gram5_run0 : Option (Grid 12) := box12415_12_gram5_run0Rows.map Grid.ofRows
private theorem box12415_12_gram5_run0_eq : (box12415_12_gram4_left.bind (run row12415Orientation.signs 4 0xa54151a4a154a571)) = box12415_12_gram5_run0 := by decide +kernel

private theorem box12415_12_gram5_run : box12415_12_gram4_left.bind (run row12415Orientation.signs 4 0xa54151a4a154a571) = box12415_12_gram5_run0 :=
  box12415_12_gram5_run0_eq

private def box12415_12_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_12_gram5_run0 0 0 3 5 (-91608142027030) false).map Grid.toRows)
private def box12415_12_gram5_left : Option (Grid 12) := box12415_12_gram5_leftRows.map Grid.ofRows
private theorem box12415_12_gram5_left_eq : splitChild? row12415Orientation.signs box12415_12_gram5_run0 0 0 3 5 (-91608142027030) false = box12415_12_gram5_left := by decide +kernel

private def box12415_12_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_12_gram5_run0 0 0 3 5 (-91608142027030) true).map Grid.toRows)
private def box12415_12_gram5_right : Option (Grid 12) := box12415_12_gram5_rightRows.map Grid.ofRows
private theorem box12415_12_gram5_right_eq : splitChild? row12415Orientation.signs box12415_12_gram5_run0 0 0 3 5 (-91608142027030) true = box12415_12_gram5_right := by decide +kernel

private def box12415_12_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_12_gram5_left.bind (run row12415Orientation.signs 5 0xa154a53153a7a375a351))).map Grid.toRows)
private def box12415_12_gram6_run0 : Option (Grid 12) := box12415_12_gram6_run0Rows.map Grid.ofRows
private theorem box12415_12_gram6_run0_eq : (box12415_12_gram5_left.bind (run row12415Orientation.signs 5 0xa154a53153a7a375a351)) = box12415_12_gram6_run0 := by decide +kernel

private theorem box12415_12_gram6_run : box12415_12_gram5_left.bind (run row12415Orientation.signs 5 0xa154a53153a7a375a351) = box12415_12_gram6_run0 :=
  box12415_12_gram6_run0_eq

def box12415_12_gram6 : Tree 12 := .close 5 0xa154a53153a7a375a351
private theorem box12415_12_gram6_checked : box12415_12_gram6.checkToFrom row12415Orientation.signs (fun _ => false) box12415_12_gram5_left = true :=
  Tree.checkToFrom_close_eq box12415_12_gram6_run (by decide +kernel)

private def box12415_12_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_12_gram5_right.bind (run row12415Orientation.signs 4 0xa53153a7a375a351))).map Grid.toRows)
private def box12415_12_gram7_run0 : Option (Grid 12) := box12415_12_gram7_run0Rows.map Grid.ofRows
private theorem box12415_12_gram7_run0_eq : (box12415_12_gram5_right.bind (run row12415Orientation.signs 4 0xa53153a7a375a351)) = box12415_12_gram7_run0 := by decide +kernel

private theorem box12415_12_gram7_run : box12415_12_gram5_right.bind (run row12415Orientation.signs 4 0xa53153a7a375a351) = box12415_12_gram7_run0 :=
  box12415_12_gram7_run0_eq

def box12415_12_gram7 : Tree 12 := .close 4 0xa53153a7a375a351
private theorem box12415_12_gram7_checked : box12415_12_gram7.checkToFrom row12415Orientation.signs (fun _ => false) box12415_12_gram5_right = true :=
  Tree.checkToFrom_close_eq box12415_12_gram7_run (by decide +kernel)

def box12415_12_gram5 : Tree 12 := .split 4 0xa54151a4a154a571 3 5 (-91608142027030) box12415_12_gram6 box12415_12_gram7
private theorem box12415_12_gram5_checked : box12415_12_gram5.checkToFrom row12415Orientation.signs (fun _ => false) box12415_12_gram4_left = true :=
  Tree.checkToFrom_split_eq box12415_12_gram5_run box12415_12_gram5_left_eq box12415_12_gram5_right_eq box12415_12_gram6_checked box12415_12_gram7_checked

private def box12415_12_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_12_gram4_right.bind (run row12415Orientation.signs 9 0x213032102130321021303210213032102153))).map Grid.toRows)
private def box12415_12_gram8_run0 : Option (Grid 12) := box12415_12_gram8_run0Rows.map Grid.ofRows
private theorem box12415_12_gram8_run0_eq : (box12415_12_gram4_right.bind (run row12415Orientation.signs 9 0x213032102130321021303210213032102153)) = box12415_12_gram8_run0 := by decide +kernel

private theorem box12415_12_gram8_run : box12415_12_gram4_right.bind (run row12415Orientation.signs 9 0x213032102130321021303210213032102153) = box12415_12_gram8_run0 :=
  box12415_12_gram8_run0_eq

private def box12415_12_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_12_gram8_run0 0 0 3 5 (-91608142027030) false).map Grid.toRows)
private def box12415_12_gram8_left : Option (Grid 12) := box12415_12_gram8_leftRows.map Grid.ofRows
private theorem box12415_12_gram8_left_eq : splitChild? row12415Orientation.signs box12415_12_gram8_run0 0 0 3 5 (-91608142027030) false = box12415_12_gram8_left := by decide +kernel

private def box12415_12_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_12_gram8_run0 0 0 3 5 (-91608142027030) true).map Grid.toRows)
private def box12415_12_gram8_right : Option (Grid 12) := box12415_12_gram8_rightRows.map Grid.ofRows
private theorem box12415_12_gram8_right_eq : splitChild? row12415Orientation.signs box12415_12_gram8_run0 0 0 3 5 (-91608142027030) true = box12415_12_gram8_right := by decide +kernel

private def box12415_12_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_12_gram8_left.bind (run row12415Orientation.signs 32 0x81a7a187a8b671868176768586b4ba94ba8486738143637261726532713276a1a871a861432181702130321084b9b4a97285987586b463b495a4ba84b384b364a1548273a54381436372617271325132703276a17081a871a571a8614251a321432181702130612032107285847586b47483827382538643814360436372743271325132703276a17081a2614251403176216321432181702130612032107285847563b4b384827374538253814374327132513270327081425160515031652143215021213061203210728582535132827142516051502121306120321065a9a875875342532153a5435031))).map Grid.toRows)
private def box12415_12_gram9_run0 : Option (Grid 12) := box12415_12_gram9_run0Rows.map Grid.ofRows
private theorem box12415_12_gram9_run0_eq : (box12415_12_gram8_left.bind (run row12415Orientation.signs 32 0x81a7a187a8b671868176768586b4ba94ba8486738143637261726532713276a1a871a861432181702130321084b9b4a97285987586b463b495a4ba84b384b364a1548273a54381436372617271325132703276a17081a871a571a8614251a321432181702130612032107285847586b47483827382538643814360436372743271325132703276a17081a2614251403176216321432181702130612032107285847563b4b384827374538253814374327132513270327081425160515031652143215021213061203210728582535132827142516051502121306120321065a9a875875342532153a5435031)) = box12415_12_gram9_run0 := by decide +kernel

private def box12415_12_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_12_gram9_run0.bind (run row12415Orientation.signs 32 0x81a7a187a8b671868176768586b4ba94ba8486738143637261726532713276a1a871a861432181702130321084b9b4a97285987586b463b495a4ba84b384b364a1548273a54381436372617271325132703276a17081a871a571a8614251a321432181702130612032107285847586b47483827382538643814360436372743271325132703276a17081a2614251403176216321432181702130612032107285847563b4b384827374538253))).map Grid.toRows)
private def box12415_12_gram9_run32 : Option (Grid 12) := box12415_12_gram9_run32Rows.map Grid.ofRows
private theorem box12415_12_gram9_run32_eq : (box12415_12_gram9_run0.bind (run row12415Orientation.signs 32 0x81a7a187a8b671868176768586b4ba94ba8486738143637261726532713276a1a871a861432181702130321084b9b4a97285987586b463b495a4ba84b384b364a1548273a54381436372617271325132703276a17081a871a571a8614251a321432181702130612032107285847586b47483827382538643814360436372743271325132703276a17081a2614251403176216321432181702130612032107285847563b4b384827374538253)) = box12415_12_gram9_run32 := by decide +kernel

private def box12415_12_gram9_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_12_gram9_run32.bind (run row12415Orientation.signs 32 0x81a7a187a8b671868176768586b4ba94ba8486738143637261726532713276a1a871a861432181702130321084b9b4a97285987586b463b495a4ba84b384b364a1548273a54381436372617271325132703276a17081a871a571a8614251a321432181702130612032107285))).map Grid.toRows)
private def box12415_12_gram9_run64 : Option (Grid 12) := box12415_12_gram9_run64Rows.map Grid.ofRows
private theorem box12415_12_gram9_run64_eq : (box12415_12_gram9_run32.bind (run row12415Orientation.signs 32 0x81a7a187a8b671868176768586b4ba94ba8486738143637261726532713276a1a871a861432181702130321084b9b4a97285987586b463b495a4ba84b384b364a1548273a54381436372617271325132703276a17081a871a571a8614251a321432181702130612032107285)) = box12415_12_gram9_run64 := by decide +kernel

private def box12415_12_gram9_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_12_gram9_run64.bind (run row12415Orientation.signs 22 0x81a7a187a8b671868176768586b4ba94ba8486738143637261726532713276a1a871a8614321817021303210))).map Grid.toRows)
private def box12415_12_gram9_run96 : Option (Grid 12) := box12415_12_gram9_run96Rows.map Grid.ofRows
private theorem box12415_12_gram9_run96_eq : (box12415_12_gram9_run64.bind (run row12415Orientation.signs 22 0x81a7a187a8b671868176768586b4ba94ba8486738143637261726532713276a1a871a8614321817021303210)) = box12415_12_gram9_run96 := by decide +kernel

private theorem box12415_12_gram9_run : box12415_12_gram8_left.bind (run row12415Orientation.signs 118 0x81a7a187a8b671868176768586b4ba94ba8486738143637261726532713276a1a871a861432181702130321084b9b4a97285987586b463b495a4ba84b384b364a1548273a54381436372617271325132703276a17081a871a571a8614251a321432181702130612032107285847586b47483827382538643814360436372743271325132703276a17081a2614251403176216321432181702130612032107285847563b4b384827374538253814374327132513270327081425160515031652143215021213061203210728582535132827142516051502121306120321065a9a875875342532153a5435031) = box12415_12_gram9_run96 :=
  run_from_eq row12415Orientation.signs 32 86 0x81a7a187a8b671868176768586b4ba94ba8486738143637261726532713276a1a871a861432181702130321084b9b4a97285987586b463b495a4ba84b384b364a1548273a54381436372617271325132703276a17081a871a571a8614251a321432181702130612032107285847586b47483827382538643814360436372743271325132703276a17081a2614251403176216321432181702130612032107285847563b4b384827374538253814374327132513270327081425160515031652143215021213061203210728582535132827142516051502121306120321065a9a875875342532153a5435031 box12415_12_gram9_run0_eq (run_from_eq row12415Orientation.signs 32 54 0x81a7a187a8b671868176768586b4ba94ba8486738143637261726532713276a1a871a861432181702130321084b9b4a97285987586b463b495a4ba84b384b364a1548273a54381436372617271325132703276a17081a871a571a8614251a321432181702130612032107285847586b47483827382538643814360436372743271325132703276a17081a2614251403176216321432181702130612032107285847563b4b384827374538253 box12415_12_gram9_run32_eq (run_from_eq row12415Orientation.signs 32 22 0x81a7a187a8b671868176768586b4ba94ba8486738143637261726532713276a1a871a861432181702130321084b9b4a97285987586b463b495a4ba84b384b364a1548273a54381436372617271325132703276a17081a871a571a8614251a321432181702130612032107285 box12415_12_gram9_run64_eq (box12415_12_gram9_run96_eq)))

def box12415_12_gram9 : Tree 12 := .close 118 0x81a7a187a8b671868176768586b4ba94ba8486738143637261726532713276a1a871a861432181702130321084b9b4a97285987586b463b495a4ba84b384b364a1548273a54381436372617271325132703276a17081a871a571a8614251a321432181702130612032107285847586b47483827382538643814360436372743271325132703276a17081a2614251403176216321432181702130612032107285847563b4b384827374538253814374327132513270327081425160515031652143215021213061203210728582535132827142516051502121306120321065a9a875875342532153a5435031
private theorem box12415_12_gram9_checked : box12415_12_gram9.checkToFrom row12415Orientation.signs (fun _ => false) box12415_12_gram8_left = true :=
  Tree.checkToFrom_close_eq box12415_12_gram9_run (by decide +kernel)

private def box12415_12_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_12_gram8_right.bind (run row12415Orientation.signs 1 0x8753))).map Grid.toRows)
private def box12415_12_gram10_run0 : Option (Grid 12) := box12415_12_gram10_run0Rows.map Grid.ofRows
private theorem box12415_12_gram10_run0_eq : (box12415_12_gram8_right.bind (run row12415Orientation.signs 1 0x8753)) = box12415_12_gram10_run0 := by decide +kernel

private theorem box12415_12_gram10_run : box12415_12_gram8_right.bind (run row12415Orientation.signs 1 0x8753) = box12415_12_gram10_run0 :=
  box12415_12_gram10_run0_eq

private def box12415_12_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_12_gram10_run0 0 0 1 5 (94476563813772) false).map Grid.toRows)
private def box12415_12_gram10_left : Option (Grid 12) := box12415_12_gram10_leftRows.map Grid.ofRows
private theorem box12415_12_gram10_left_eq : splitChild? row12415Orientation.signs box12415_12_gram10_run0 0 0 1 5 (94476563813772) false = box12415_12_gram10_left := by decide +kernel

private def box12415_12_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_12_gram10_run0 0 0 1 5 (94476563813772) true).map Grid.toRows)
private def box12415_12_gram10_right : Option (Grid 12) := box12415_12_gram10_rightRows.map Grid.ofRows
private theorem box12415_12_gram10_right_eq : splitChild? row12415Orientation.signs box12415_12_gram10_run0 0 0 1 5 (94476563813772) true = box12415_12_gram10_right := by decide +kernel

private def box12415_12_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_12_gram10_left.bind (run row12415Orientation.signs 9 0x749595a4a5719154715342514051a5415031))).map Grid.toRows)
private def box12415_12_gram11_run0 : Option (Grid 12) := box12415_12_gram11_run0Rows.map Grid.ofRows
private theorem box12415_12_gram11_run0_eq : (box12415_12_gram10_left.bind (run row12415Orientation.signs 9 0x749595a4a5719154715342514051a5415031)) = box12415_12_gram11_run0 := by decide +kernel

private theorem box12415_12_gram11_run : box12415_12_gram10_left.bind (run row12415Orientation.signs 9 0x749595a4a5719154715342514051a5415031) = box12415_12_gram11_run0 :=
  box12415_12_gram11_run0_eq

private def box12415_12_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_12_gram11_run0 0 0 3 5 (-80771478603268) false).map Grid.toRows)
private def box12415_12_gram11_left : Option (Grid 12) := box12415_12_gram11_leftRows.map Grid.ofRows
private theorem box12415_12_gram11_left_eq : splitChild? row12415Orientation.signs box12415_12_gram11_run0 0 0 3 5 (-80771478603268) false = box12415_12_gram11_left := by decide +kernel

private def box12415_12_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_12_gram11_run0 0 0 3 5 (-80771478603268) true).map Grid.toRows)
private def box12415_12_gram11_right : Option (Grid 12) := box12415_12_gram11_rightRows.map Grid.ofRows
private theorem box12415_12_gram11_right_eq : splitChild? row12415Orientation.signs box12415_12_gram11_run0 0 0 3 5 (-80771478603268) true = box12415_12_gram11_right := by decide +kernel

private def box12415_12_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_12_gram11_left.bind (run row12415Orientation.signs 32 0xa287a2b682b6b2a6b2857285a8b486b4b5a4ba94ba84b5848253a2712130321021bab4a964a8b1a8b198a2b6b2a6b2867285a875a8b498b486b4ba94ba84b184a154825381434381a571a2713210a8b984b9b4a97285a875987598b495a4ba847183825381434381a571a5412130321084b9a875987595a4a15471838143a571a541432121303210a154718381538143a57182714251213043103210817587537153215340314310))).map Grid.toRows)
private def box12415_12_gram12_run0 : Option (Grid 12) := box12415_12_gram12_run0Rows.map Grid.ofRows
private theorem box12415_12_gram12_run0_eq : (box12415_12_gram11_left.bind (run row12415Orientation.signs 32 0xa287a2b682b6b2a6b2857285a8b486b4b5a4ba94ba84b5848253a2712130321021bab4a964a8b1a8b198a2b6b2a6b2867285a875a8b498b486b4ba94ba84b184a154825381434381a571a2713210a8b984b9b4a97285a875987598b495a4ba847183825381434381a571a5412130321084b9a875987595a4a15471838143a571a541432121303210a154718381538143a57182714251213043103210817587537153215340314310)) = box12415_12_gram12_run0 := by decide +kernel

private def box12415_12_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_12_gram12_run0.bind (run row12415Orientation.signs 32 0xa287a2b682b6b2a6b2857285a8b486b4b5a4ba94ba84b5848253a2712130321021bab4a964a8b1a8b198a2b6b2a6b2867285a875a8b498b486b4ba94ba84b184a154825381434381a571a2713210a8b984b9b4a97285a875987598b495a4ba847183825381434381))).map Grid.toRows)
private def box12415_12_gram12_run32 : Option (Grid 12) := box12415_12_gram12_run32Rows.map Grid.ofRows
private theorem box12415_12_gram12_run32_eq : (box12415_12_gram12_run0.bind (run row12415Orientation.signs 32 0xa287a2b682b6b2a6b2857285a8b486b4b5a4ba94ba84b5848253a2712130321021bab4a964a8b1a8b198a2b6b2a6b2867285a875a8b498b486b4ba94ba84b184a154825381434381a571a2713210a8b984b9b4a97285a875987598b495a4ba847183825381434381)) = box12415_12_gram12_run32 := by decide +kernel

private def box12415_12_gram12_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_12_gram12_run32.bind (run row12415Orientation.signs 20 0xa287a2b682b6b2a6b2857285a8b486b4b5a4ba94ba84b5848253a2712130321021bab4a964a8b1a8))).map Grid.toRows)
private def box12415_12_gram12_run64 : Option (Grid 12) := box12415_12_gram12_run64Rows.map Grid.ofRows
private theorem box12415_12_gram12_run64_eq : (box12415_12_gram12_run32.bind (run row12415Orientation.signs 20 0xa287a2b682b6b2a6b2857285a8b486b4b5a4ba94ba84b5848253a2712130321021bab4a964a8b1a8)) = box12415_12_gram12_run64 := by decide +kernel

private theorem box12415_12_gram12_run : box12415_12_gram11_left.bind (run row12415Orientation.signs 84 0xa287a2b682b6b2a6b2857285a8b486b4b5a4ba94ba84b5848253a2712130321021bab4a964a8b1a8b198a2b6b2a6b2867285a875a8b498b486b4ba94ba84b184a154825381434381a571a2713210a8b984b9b4a97285a875987598b495a4ba847183825381434381a571a5412130321084b9a875987595a4a15471838143a571a541432121303210a154718381538143a57182714251213043103210817587537153215340314310) = box12415_12_gram12_run64 :=
  run_from_eq row12415Orientation.signs 32 52 0xa287a2b682b6b2a6b2857285a8b486b4b5a4ba94ba84b5848253a2712130321021bab4a964a8b1a8b198a2b6b2a6b2867285a875a8b498b486b4ba94ba84b184a154825381434381a571a2713210a8b984b9b4a97285a875987598b495a4ba847183825381434381a571a5412130321084b9a875987595a4a15471838143a571a541432121303210a154718381538143a57182714251213043103210817587537153215340314310 box12415_12_gram12_run0_eq (run_from_eq row12415Orientation.signs 32 20 0xa287a2b682b6b2a6b2857285a8b486b4b5a4ba94ba84b5848253a2712130321021bab4a964a8b1a8b198a2b6b2a6b2867285a875a8b498b486b4ba94ba84b184a154825381434381a571a2713210a8b984b9b4a97285a875987598b495a4ba847183825381434381 box12415_12_gram12_run32_eq (box12415_12_gram12_run64_eq))

def box12415_12_gram12 : Tree 12 := .close 84 0xa287a2b682b6b2a6b2857285a8b486b4b5a4ba94ba84b5848253a2712130321021bab4a964a8b1a8b198a2b6b2a6b2867285a875a8b498b486b4ba94ba84b184a154825381434381a571a2713210a8b984b9b4a97285a875987598b495a4ba847183825381434381a571a5412130321084b9a875987595a4a15471838143a571a541432121303210a154718381538143a57182714251213043103210817587537153215340314310
private theorem box12415_12_gram12_checked : box12415_12_gram12.checkToFrom row12415Orientation.signs (fun _ => false) box12415_12_gram11_left = true :=
  Tree.checkToFrom_close_eq box12415_12_gram12_run (by decide +kernel)

private def box12415_12_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_12_gram11_right.bind (run row12415Orientation.signs 32 0x312021bab1a8a2b6b2a6b285b5a4ba94ba84b1848253a27132402130a8b9b4a97285a87598b4ba94ba8482534253a541324084b9b4a9a875987595a4ba84a1544253a871a5718271a54140313240a8758475a1547183745381538143a5714351403143108175875371534051503140314310))).map Grid.toRows)
private def box12415_12_gram13_run0 : Option (Grid 12) := box12415_12_gram13_run0Rows.map Grid.ofRows
private theorem box12415_12_gram13_run0_eq : (box12415_12_gram11_right.bind (run row12415Orientation.signs 32 0x312021bab1a8a2b6b2a6b285b5a4ba94ba84b1848253a27132402130a8b9b4a97285a87598b4ba94ba8482534253a541324084b9b4a9a875987595a4ba84a1544253a871a5718271a54140313240a8758475a1547183745381538143a5714351403143108175875371534051503140314310)) = box12415_12_gram13_run0 := by decide +kernel

private def box12415_12_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_12_gram13_run0.bind (run row12415Orientation.signs 25 0x312021bab1a8a2b6b2a6b285b5a4ba94ba84b1848253a27132402130a8b9b4a97285a87598b4ba94ba8482534253a5413240))).map Grid.toRows)
private def box12415_12_gram13_run32 : Option (Grid 12) := box12415_12_gram13_run32Rows.map Grid.ofRows
private theorem box12415_12_gram13_run32_eq : (box12415_12_gram13_run0.bind (run row12415Orientation.signs 25 0x312021bab1a8a2b6b2a6b285b5a4ba94ba84b1848253a27132402130a8b9b4a97285a87598b4ba94ba8482534253a5413240)) = box12415_12_gram13_run32 := by decide +kernel

private theorem box12415_12_gram13_run : box12415_12_gram11_right.bind (run row12415Orientation.signs 57 0x312021bab1a8a2b6b2a6b285b5a4ba94ba84b1848253a27132402130a8b9b4a97285a87598b4ba94ba8482534253a541324084b9b4a9a875987595a4ba84a1544253a871a5718271a54140313240a8758475a1547183745381538143a5714351403143108175875371534051503140314310) = box12415_12_gram13_run32 :=
  run_from_eq row12415Orientation.signs 32 25 0x312021bab1a8a2b6b2a6b285b5a4ba94ba84b1848253a27132402130a8b9b4a97285a87598b4ba94ba8482534253a541324084b9b4a9a875987595a4ba84a1544253a871a5718271a54140313240a8758475a1547183745381538143a5714351403143108175875371534051503140314310 box12415_12_gram13_run0_eq (box12415_12_gram13_run32_eq)

def box12415_12_gram13 : Tree 12 := .close 57 0x312021bab1a8a2b6b2a6b285b5a4ba94ba84b1848253a27132402130a8b9b4a97285a87598b4ba94ba8482534253a541324084b9b4a9a875987595a4ba84a1544253a871a5718271a54140313240a8758475a1547183745381538143a5714351403143108175875371534051503140314310
private theorem box12415_12_gram13_checked : box12415_12_gram13.checkToFrom row12415Orientation.signs (fun _ => false) box12415_12_gram11_right = true :=
  Tree.checkToFrom_close_eq box12415_12_gram13_run (by decide +kernel)

def box12415_12_gram11 : Tree 12 := .split 9 0x749595a4a5719154715342514051a5415031 3 5 (-80771478603268) box12415_12_gram12 box12415_12_gram13
private theorem box12415_12_gram11_checked : box12415_12_gram11.checkToFrom row12415Orientation.signs (fun _ => false) box12415_12_gram10_left = true :=
  Tree.checkToFrom_split_eq box12415_12_gram11_run box12415_12_gram11_left_eq box12415_12_gram11_right_eq box12415_12_gram12_checked box12415_12_gram13_checked

private def box12415_12_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_12_gram10_right.bind (run row12415Orientation.signs 32 0x76a1817092b69641213061203210917263427132703243212130321092b672856351425196412130612032108253917271322130321092b67285965160516521502121306120321082538643b243604363424251403174216321432121306120321063b4b38470818271425160514321502121306120321065a9a87581532153a57142515031))).map Grid.toRows)
private def box12415_12_gram14_run0 : Option (Grid 12) := box12415_12_gram14_run0Rows.map Grid.ofRows
private theorem box12415_12_gram14_run0_eq : (box12415_12_gram10_right.bind (run row12415Orientation.signs 32 0x76a1817092b69641213061203210917263427132703243212130321092b672856351425196412130612032108253917271322130321092b67285965160516521502121306120321082538643b243604363424251403174216321432121306120321063b4b38470818271425160514321502121306120321065a9a87581532153a57142515031)) = box12415_12_gram14_run0 := by decide +kernel

private def box12415_12_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_12_gram14_run0.bind (run row12415Orientation.signs 32 0x76a1817092b69641213061203210917263427132703243212130321092b672856351425196412130612032108253917271322130321092b67285965160516521502121306120))).map Grid.toRows)
private def box12415_12_gram14_run32 : Option (Grid 12) := box12415_12_gram14_run32Rows.map Grid.ofRows
private theorem box12415_12_gram14_run32_eq : (box12415_12_gram14_run0.bind (run row12415Orientation.signs 32 0x76a1817092b69641213061203210917263427132703243212130321092b672856351425196412130612032108253917271322130321092b67285965160516521502121306120)) = box12415_12_gram14_run32 := by decide +kernel

private def box12415_12_gram14_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_12_gram14_run32.bind (run row12415Orientation.signs 3 0x76a1817092b6))).map Grid.toRows)
private def box12415_12_gram14_run64 : Option (Grid 12) := box12415_12_gram14_run64Rows.map Grid.ofRows
private theorem box12415_12_gram14_run64_eq : (box12415_12_gram14_run32.bind (run row12415Orientation.signs 3 0x76a1817092b6)) = box12415_12_gram14_run64 := by decide +kernel

private theorem box12415_12_gram14_run : box12415_12_gram10_right.bind (run row12415Orientation.signs 67 0x76a1817092b69641213061203210917263427132703243212130321092b672856351425196412130612032108253917271322130321092b67285965160516521502121306120321082538643b243604363424251403174216321432121306120321063b4b38470818271425160514321502121306120321065a9a87581532153a57142515031) = box12415_12_gram14_run64 :=
  run_from_eq row12415Orientation.signs 32 35 0x76a1817092b69641213061203210917263427132703243212130321092b672856351425196412130612032108253917271322130321092b67285965160516521502121306120321082538643b243604363424251403174216321432121306120321063b4b38470818271425160514321502121306120321065a9a87581532153a57142515031 box12415_12_gram14_run0_eq (run_from_eq row12415Orientation.signs 32 3 0x76a1817092b69641213061203210917263427132703243212130321092b672856351425196412130612032108253917271322130321092b67285965160516521502121306120 box12415_12_gram14_run32_eq (box12415_12_gram14_run64_eq))

private def box12415_12_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_12_gram14_run64 0 0 3 5 (-80771478603268) false).map Grid.toRows)
private def box12415_12_gram14_left : Option (Grid 12) := box12415_12_gram14_leftRows.map Grid.ofRows
private theorem box12415_12_gram14_left_eq : splitChild? row12415Orientation.signs box12415_12_gram14_run64 0 0 3 5 (-80771478603268) false = box12415_12_gram14_left := by decide +kernel

private def box12415_12_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_12_gram14_run64 0 0 3 5 (-80771478603268) true).map Grid.toRows)
private def box12415_12_gram14_right : Option (Grid 12) := box12415_12_gram14_rightRows.map Grid.ofRows
private theorem box12415_12_gram14_right_eq : splitChild? row12415Orientation.signs box12415_12_gram14_run64 0 0 3 5 (-80771478603268) true = box12415_12_gram14_right := by decide +kernel

private def box12415_12_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_12_gram14_left.bind (run row12415Orientation.signs 32 0x96b898b6987586b497a496a495a48673a56376537453a543a372637263426532643276a1a2616351425143212130612032107285847561548753745382534253215365326351))).map Grid.toRows)
private def box12415_12_gram15_run0 : Option (Grid 12) := box12415_12_gram15_run0Rows.map Grid.ofRows
private theorem box12415_12_gram15_run0_eq : (box12415_12_gram14_left.bind (run row12415Orientation.signs 32 0x96b898b6987586b497a496a495a48673a56376537453a543a372637263426532643276a1a2616351425143212130612032107285847561548753745382534253215365326351)) = box12415_12_gram15_run0 := by decide +kernel

private def box12415_12_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_12_gram15_run0.bind (run row12415Orientation.signs 3 0x96b898b69875))).map Grid.toRows)
private def box12415_12_gram15_run32 : Option (Grid 12) := box12415_12_gram15_run32Rows.map Grid.ofRows
private theorem box12415_12_gram15_run32_eq : (box12415_12_gram15_run0.bind (run row12415Orientation.signs 3 0x96b898b69875)) = box12415_12_gram15_run32 := by decide +kernel

private theorem box12415_12_gram15_run : box12415_12_gram14_left.bind (run row12415Orientation.signs 35 0x96b898b6987586b497a496a495a48673a56376537453a543a372637263426532643276a1a2616351425143212130612032107285847561548753745382534253215365326351) = box12415_12_gram15_run32 :=
  run_from_eq row12415Orientation.signs 32 3 0x96b898b6987586b497a496a495a48673a56376537453a543a372637263426532643276a1a2616351425143212130612032107285847561548753745382534253215365326351 box12415_12_gram15_run0_eq (box12415_12_gram15_run32_eq)

def box12415_12_gram15 : Tree 12 := .close 35 0x96b898b6987586b497a496a495a48673a56376537453a543a372637263426532643276a1a2616351425143212130612032107285847561548753745382534253215365326351
private theorem box12415_12_gram15_checked : box12415_12_gram15.checkToFrom row12415Orientation.signs (fun _ => false) box12415_12_gram14_left = true :=
  Tree.checkToFrom_close_eq box12415_12_gram15_run (by decide +kernel)

private def box12415_12_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_12_gram14_right.bind (run row12415Orientation.signs 32 0x7162713276a17261762121306120321021a7a2b6b2a672a6768586b4ba94ba846154a8738673b243a3726372a3626532643276a1a271a861a261425163214321213061203210b4a942b676857285847586b4ba94a194ba84b384b3646154215474538253637291726532643276a1a87186716321432121303210b4a942b692a68475816586b4ba94a194ba846154215474536372917261726532643276a1a871a26163214321b4a942b692a6816586b4ba94a194ba8461546372917261726532643276a1a871a2616321b4a992a6ba94a194ba846154637291726172653276a1a871a2616321b4a992a6ba94a194ba84615491726172653276a1a871a26196518170b4a992b6ba84615463726172653276a17081a871a271a8619651817086b471536372917271327032708172858475615487537453825381536532))).map Grid.toRows)
private def box12415_12_gram16_run0 : Option (Grid 12) := box12415_12_gram16_run0Rows.map Grid.ofRows
private theorem box12415_12_gram16_run0_eq : (box12415_12_gram14_right.bind (run row12415Orientation.signs 32 0x7162713276a17261762121306120321021a7a2b6b2a672a6768586b4ba94ba846154a8738673b243a3726372a3626532643276a1a271a861a261425163214321213061203210b4a942b676857285847586b4ba94a194ba84b384b3646154215474538253637291726532643276a1a87186716321432121303210b4a942b692a68475816586b4ba94a194ba846154215474536372917261726532643276a1a871a26163214321b4a942b692a6816586b4ba94a194ba8461546372917261726532643276a1a871a2616321b4a992a6ba94a194ba846154637291726172653276a1a871a2616321b4a992a6ba94a194ba84615491726172653276a1a871a26196518170b4a992b6ba84615463726172653276a17081a871a271a8619651817086b471536372917271327032708172858475615487537453825381536532)) = box12415_12_gram16_run0 := by decide +kernel

private def box12415_12_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_12_gram16_run0.bind (run row12415Orientation.signs 32 0x7162713276a17261762121306120321021a7a2b6b2a672a6768586b4ba94ba846154a8738673b243a3726372a3626532643276a1a271a861a261425163214321213061203210b4a942b676857285847586b4ba94a194ba84b384b3646154215474538253637291726532643276a1a87186716321432121303210b4a942b692a68475816586b4ba94a194ba846154215474536372917261726532643276a1a871a26163214321b4a942b692a6816586b4ba94a194ba8461546372917261726532643276a1a871a2616321b4a992a6ba94a194ba846154637291726172653276a1a871a2616321b4a992a6ba94a194ba84615491726172653276a1a871))).map Grid.toRows)
private def box12415_12_gram16_run32 : Option (Grid 12) := box12415_12_gram16_run32Rows.map Grid.ofRows
private theorem box12415_12_gram16_run32_eq : (box12415_12_gram16_run0.bind (run row12415Orientation.signs 32 0x7162713276a17261762121306120321021a7a2b6b2a672a6768586b4ba94ba846154a8738673b243a3726372a3626532643276a1a271a861a261425163214321213061203210b4a942b676857285847586b4ba94a194ba84b384b3646154215474538253637291726532643276a1a87186716321432121303210b4a942b692a68475816586b4ba94a194ba846154215474536372917261726532643276a1a871a26163214321b4a942b692a6816586b4ba94a194ba8461546372917261726532643276a1a871a2616321b4a992a6ba94a194ba846154637291726172653276a1a871a2616321b4a992a6ba94a194ba84615491726172653276a1a871)) = box12415_12_gram16_run32 := by decide +kernel

private def box12415_12_gram16_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_12_gram16_run32.bind (run row12415Orientation.signs 32 0x7162713276a17261762121306120321021a7a2b6b2a672a6768586b4ba94ba846154a8738673b243a3726372a3626532643276a1a271a861a261425163214321213061203210b4a942b676857285847586b4ba94a194ba84b384b3646154215474538253637291726532643276a1a87186716321432121303210b4a942b692a68475816586b4ba94a194ba846154215474536372917261726532643276a1a871a26163214321b4a942b692a6816586b4ba94a194ba84615463729172))).map Grid.toRows)
private def box12415_12_gram16_run64 : Option (Grid 12) := box12415_12_gram16_run64Rows.map Grid.ofRows
private theorem box12415_12_gram16_run64_eq : (box12415_12_gram16_run32.bind (run row12415Orientation.signs 32 0x7162713276a17261762121306120321021a7a2b6b2a672a6768586b4ba94ba846154a8738673b243a3726372a3626532643276a1a271a861a261425163214321213061203210b4a942b676857285847586b4ba94a194ba84b384b3646154215474538253637291726532643276a1a87186716321432121303210b4a942b692a68475816586b4ba94a194ba846154215474536372917261726532643276a1a871a26163214321b4a942b692a6816586b4ba94a194ba84615463729172)) = box12415_12_gram16_run64 := by decide +kernel

private def box12415_12_gram16_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_12_gram16_run64.bind (run row12415Orientation.signs 32 0x7162713276a17261762121306120321021a7a2b6b2a672a6768586b4ba94ba846154a8738673b243a3726372a3626532643276a1a271a861a261425163214321213061203210b4a942b676857285847586b4ba94a194ba84b384b3646154215474538253637291726532643276a1a87186716321432121303210b4a9))).map Grid.toRows)
private def box12415_12_gram16_run96 : Option (Grid 12) := box12415_12_gram16_run96Rows.map Grid.ofRows
private theorem box12415_12_gram16_run96_eq : (box12415_12_gram16_run64.bind (run row12415Orientation.signs 32 0x7162713276a17261762121306120321021a7a2b6b2a672a6768586b4ba94ba846154a8738673b243a3726372a3626532643276a1a271a861a261425163214321213061203210b4a942b676857285847586b4ba94a194ba84b384b3646154215474538253637291726532643276a1a87186716321432121303210b4a9)) = box12415_12_gram16_run96 := by decide +kernel

private def box12415_12_gram16_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_12_gram16_run96.bind (run row12415Orientation.signs 30 0x7162713276a17261762121306120321021a7a2b6b2a672a6768586b4ba94ba846154a8738673b243a3726372a3626532643276a1a271a861a2614251))).map Grid.toRows)
private def box12415_12_gram16_run128 : Option (Grid 12) := box12415_12_gram16_run128Rows.map Grid.ofRows
private theorem box12415_12_gram16_run128_eq : (box12415_12_gram16_run96.bind (run row12415Orientation.signs 30 0x7162713276a17261762121306120321021a7a2b6b2a672a6768586b4ba94ba846154a8738673b243a3726372a3626532643276a1a271a861a2614251)) = box12415_12_gram16_run128 := by decide +kernel

private theorem box12415_12_gram16_run : box12415_12_gram14_right.bind (run row12415Orientation.signs 158 0x7162713276a17261762121306120321021a7a2b6b2a672a6768586b4ba94ba846154a8738673b243a3726372a3626532643276a1a271a861a261425163214321213061203210b4a942b676857285847586b4ba94a194ba84b384b3646154215474538253637291726532643276a1a87186716321432121303210b4a942b692a68475816586b4ba94a194ba846154215474536372917261726532643276a1a871a26163214321b4a942b692a6816586b4ba94a194ba8461546372917261726532643276a1a871a2616321b4a992a6ba94a194ba846154637291726172653276a1a871a2616321b4a992a6ba94a194ba84615491726172653276a1a871a26196518170b4a992b6ba84615463726172653276a17081a871a271a8619651817086b471536372917271327032708172858475615487537453825381536532) = box12415_12_gram16_run128 :=
  run_from_eq row12415Orientation.signs 32 126 0x7162713276a17261762121306120321021a7a2b6b2a672a6768586b4ba94ba846154a8738673b243a3726372a3626532643276a1a271a861a261425163214321213061203210b4a942b676857285847586b4ba94a194ba84b384b3646154215474538253637291726532643276a1a87186716321432121303210b4a942b692a68475816586b4ba94a194ba846154215474536372917261726532643276a1a871a26163214321b4a942b692a6816586b4ba94a194ba8461546372917261726532643276a1a871a2616321b4a992a6ba94a194ba846154637291726172653276a1a871a2616321b4a992a6ba94a194ba84615491726172653276a1a871a26196518170b4a992b6ba84615463726172653276a17081a871a271a8619651817086b471536372917271327032708172858475615487537453825381536532 box12415_12_gram16_run0_eq (run_from_eq row12415Orientation.signs 32 94 0x7162713276a17261762121306120321021a7a2b6b2a672a6768586b4ba94ba846154a8738673b243a3726372a3626532643276a1a271a861a261425163214321213061203210b4a942b676857285847586b4ba94a194ba84b384b3646154215474538253637291726532643276a1a87186716321432121303210b4a942b692a68475816586b4ba94a194ba846154215474536372917261726532643276a1a871a26163214321b4a942b692a6816586b4ba94a194ba8461546372917261726532643276a1a871a2616321b4a992a6ba94a194ba846154637291726172653276a1a871a2616321b4a992a6ba94a194ba84615491726172653276a1a871 box12415_12_gram16_run32_eq (run_from_eq row12415Orientation.signs 32 62 0x7162713276a17261762121306120321021a7a2b6b2a672a6768586b4ba94ba846154a8738673b243a3726372a3626532643276a1a271a861a261425163214321213061203210b4a942b676857285847586b4ba94a194ba84b384b3646154215474538253637291726532643276a1a87186716321432121303210b4a942b692a68475816586b4ba94a194ba846154215474536372917261726532643276a1a871a26163214321b4a942b692a6816586b4ba94a194ba84615463729172 box12415_12_gram16_run64_eq (run_from_eq row12415Orientation.signs 32 30 0x7162713276a17261762121306120321021a7a2b6b2a672a6768586b4ba94ba846154a8738673b243a3726372a3626532643276a1a271a861a261425163214321213061203210b4a942b676857285847586b4ba94a194ba84b384b3646154215474538253637291726532643276a1a87186716321432121303210b4a9 box12415_12_gram16_run96_eq (box12415_12_gram16_run128_eq))))

def box12415_12_gram16 : Tree 12 := .close 158 0x7162713276a17261762121306120321021a7a2b6b2a672a6768586b4ba94ba846154a8738673b243a3726372a3626532643276a1a271a861a261425163214321213061203210b4a942b676857285847586b4ba94a194ba84b384b3646154215474538253637291726532643276a1a87186716321432121303210b4a942b692a68475816586b4ba94a194ba846154215474536372917261726532643276a1a871a26163214321b4a942b692a6816586b4ba94a194ba8461546372917261726532643276a1a871a2616321b4a992a6ba94a194ba846154637291726172653276a1a871a2616321b4a992a6ba94a194ba84615491726172653276a1a871a26196518170b4a992b6ba84615463726172653276a17081a871a271a8619651817086b471536372917271327032708172858475615487537453825381536532
private theorem box12415_12_gram16_checked : box12415_12_gram16.checkToFrom row12415Orientation.signs (fun _ => false) box12415_12_gram14_right = true :=
  Tree.checkToFrom_close_eq box12415_12_gram16_run (by decide +kernel)

def box12415_12_gram14 : Tree 12 := .split 67 0x76a1817092b69641213061203210917263427132703243212130321092b672856351425196412130612032108253917271322130321092b67285965160516521502121306120321082538643b243604363424251403174216321432121306120321063b4b38470818271425160514321502121306120321065a9a87581532153a57142515031 3 5 (-80771478603268) box12415_12_gram15 box12415_12_gram16
private theorem box12415_12_gram14_checked : box12415_12_gram14.checkToFrom row12415Orientation.signs (fun _ => false) box12415_12_gram10_right = true :=
  Tree.checkToFrom_split_eq box12415_12_gram14_run box12415_12_gram14_left_eq box12415_12_gram14_right_eq box12415_12_gram15_checked box12415_12_gram16_checked

def box12415_12_gram10 : Tree 12 := .split 1 0x8753 1 5 (94476563813772) box12415_12_gram11 box12415_12_gram14
private theorem box12415_12_gram10_checked : box12415_12_gram10.checkToFrom row12415Orientation.signs (fun _ => false) box12415_12_gram8_right = true :=
  Tree.checkToFrom_split_eq box12415_12_gram10_run box12415_12_gram10_left_eq box12415_12_gram10_right_eq box12415_12_gram11_checked box12415_12_gram14_checked

def box12415_12_gram8 : Tree 12 := .split 9 0x213032102130321021303210213032102153 3 5 (-91608142027030) box12415_12_gram9 box12415_12_gram10
private theorem box12415_12_gram8_checked : box12415_12_gram8.checkToFrom row12415Orientation.signs (fun _ => false) box12415_12_gram4_right = true :=
  Tree.checkToFrom_split_eq box12415_12_gram8_run box12415_12_gram8_left_eq box12415_12_gram8_right_eq box12415_12_gram9_checked box12415_12_gram10_checked

def box12415_12_gram4 : Tree 12 := .split 1 0x4253 1 5 (73201915044437) box12415_12_gram5 box12415_12_gram8
private theorem box12415_12_gram4_checked : box12415_12_gram4.checkToFrom row12415Orientation.signs (fun _ => false) box12415_12_gram3_left = true :=
  Tree.checkToFrom_split_eq box12415_12_gram4_run box12415_12_gram4_left_eq box12415_12_gram4_right_eq box12415_12_gram5_checked box12415_12_gram8_checked

private def box12415_12_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_12_gram3_right.bind (run row12415Orientation.signs 3 0x875353878753))).map Grid.toRows)
private def box12415_12_gram17_run0 : Option (Grid 12) := box12415_12_gram17_run0Rows.map Grid.ofRows
private theorem box12415_12_gram17_run0_eq : (box12415_12_gram3_right.bind (run row12415Orientation.signs 3 0x875353878753)) = box12415_12_gram17_run0 := by decide +kernel

private theorem box12415_12_gram17_run : box12415_12_gram3_right.bind (run row12415Orientation.signs 3 0x875353878753) = box12415_12_gram17_run0 :=
  box12415_12_gram17_run0_eq

def box12415_12_gram17 : Tree 12 := .close 3 0x875353878753
private theorem box12415_12_gram17_checked : box12415_12_gram17.checkToFrom row12415Orientation.signs (fun _ => false) box12415_12_gram3_right = true :=
  Tree.checkToFrom_close_eq box12415_12_gram17_run (by decide +kernel)

def box12415_12_gram3 : Tree 12 := .split 6 0xba94b4a9ba94b4a9ba94ba64 3 5 (-69934815179506) box12415_12_gram4 box12415_12_gram17
private theorem box12415_12_gram3_checked : box12415_12_gram3.checkToFrom row12415Orientation.signs (fun _ => false) box12415_12_gram2_left = true :=
  Tree.checkToFrom_split_eq box12415_12_gram3_run box12415_12_gram3_left_eq box12415_12_gram3_right_eq box12415_12_gram4_checked box12415_12_gram17_checked

private theorem box12415_12_gram18_run : box12415_12_gram2_right.bind (run row12415Orientation.signs 0 0x0) = box12415_12_gram2_right :=
  run_from_zero row12415Orientation.signs 0 box12415_12_gram2_right

private def box12415_12_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_12_gram2_right 0 0 3 5 (-69245839300353) false).map Grid.toRows)
private def box12415_12_gram18_left : Option (Grid 12) := box12415_12_gram18_leftRows.map Grid.ofRows
private theorem box12415_12_gram18_left_eq : splitChild? row12415Orientation.signs box12415_12_gram2_right 0 0 3 5 (-69245839300353) false = box12415_12_gram18_left := by decide +kernel

private def box12415_12_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_12_gram2_right 0 0 3 5 (-69245839300353) true).map Grid.toRows)
private def box12415_12_gram18_right : Option (Grid 12) := box12415_12_gram18_rightRows.map Grid.ofRows
private theorem box12415_12_gram18_right_eq : splitChild? row12415Orientation.signs box12415_12_gram2_right 0 0 3 5 (-69245839300353) true = box12415_12_gram18_right := by decide +kernel

private def box12415_12_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_12_gram18_left.bind (run row12415Orientation.signs 2 0x31202153))).map Grid.toRows)
private def box12415_12_gram19_run0 : Option (Grid 12) := box12415_12_gram19_run0Rows.map Grid.ofRows
private theorem box12415_12_gram19_run0_eq : (box12415_12_gram18_left.bind (run row12415Orientation.signs 2 0x31202153)) = box12415_12_gram19_run0 := by decide +kernel

private theorem box12415_12_gram19_run : box12415_12_gram18_left.bind (run row12415Orientation.signs 2 0x31202153) = box12415_12_gram19_run0 :=
  box12415_12_gram19_run0_eq

def box12415_12_gram19 : Tree 12 := .close 2 0x31202153
private theorem box12415_12_gram19_checked : box12415_12_gram19.checkToFrom row12415Orientation.signs (fun _ => false) box12415_12_gram18_left = true :=
  Tree.checkToFrom_close_eq box12415_12_gram19_run (by decide +kernel)

private def box12415_12_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_12_gram18_right.bind (run row12415Orientation.signs 3 0x875353878753))).map Grid.toRows)
private def box12415_12_gram20_run0 : Option (Grid 12) := box12415_12_gram20_run0Rows.map Grid.ofRows
private theorem box12415_12_gram20_run0_eq : (box12415_12_gram18_right.bind (run row12415Orientation.signs 3 0x875353878753)) = box12415_12_gram20_run0 := by decide +kernel

private theorem box12415_12_gram20_run : box12415_12_gram18_right.bind (run row12415Orientation.signs 3 0x875353878753) = box12415_12_gram20_run0 :=
  box12415_12_gram20_run0_eq

def box12415_12_gram20 : Tree 12 := .close 3 0x875353878753
private theorem box12415_12_gram20_checked : box12415_12_gram20.checkToFrom row12415Orientation.signs (fun _ => false) box12415_12_gram18_right = true :=
  Tree.checkToFrom_close_eq box12415_12_gram20_run (by decide +kernel)

def box12415_12_gram18 : Tree 12 := .split 0 0x0 3 5 (-69245839300353) box12415_12_gram19 box12415_12_gram20
private theorem box12415_12_gram18_checked : box12415_12_gram18.checkToFrom row12415Orientation.signs (fun _ => false) box12415_12_gram2_right = true :=
  Tree.checkToFrom_split_eq box12415_12_gram18_run box12415_12_gram18_left_eq box12415_12_gram18_right_eq box12415_12_gram19_checked box12415_12_gram20_checked

def box12415_12_gram2 : Tree 12 := .split 31 0xb4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba64b4a9ba64 1 5 (115751212583107) box12415_12_gram3 box12415_12_gram18
private theorem box12415_12_gram2_checked : box12415_12_gram2.checkToFrom row12415Orientation.signs (fun _ => false) box12415_12_gram0_right = true :=
  Tree.checkToFrom_split_eq box12415_12_gram2_run box12415_12_gram2_left_eq box12415_12_gram2_right_eq box12415_12_gram3_checked box12415_12_gram18_checked

def box12415_12_gram0 : Tree 12 := .split 9 0x213061a48143a372637260724381a2713270 3 5 (-113281468874553) box12415_12_gram1 box12415_12_gram2
private theorem box12415_12_gram0_checked : box12415_12_gram0.checkToFrom row12415Orientation.signs (fun _ => false) box12415_12_start = true :=
  Tree.checkToFrom_split_eq box12415_12_gram0_run box12415_12_gram0_left_eq box12415_12_gram0_right_eq box12415_12_gram1_checked box12415_12_gram2_checked

def box12415_12 : CoherenceTree 12 := .box box12415_12_gram0

theorem box12415_12_checked : box12415_12.withAngles row12415Pattern row12415Orientation.signs row12415Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12415Pattern) (s := row12415Orientation.signs) (cuts := row12415Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box12415_12_gram0)
    box12415_12_start_eq box12415_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
