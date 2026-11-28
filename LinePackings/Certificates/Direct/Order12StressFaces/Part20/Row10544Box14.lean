module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10544Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10544Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 10544 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box10544_14_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row10544Pattern row10544Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
private def box10544_14_start : Option (Grid 12) := box10544_14_startRows.map Grid.ofRows
private theorem box10544_14_start_eq : (some (angleStart row10544Pattern row10544Cuts (208959985835573, 209329421742506))) = box10544_14_start := by decide +kernel

private def box10544_14_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_14_start.bind (run row10544Orientation.signs 20 0x2130321021303210b265403121304310321040312130321085b682b6a083908365b2439121303210))).map Grid.toRows)
private def box10544_14_gram0_run0 : Option (Grid 12) := box10544_14_gram0_run0Rows.map Grid.ofRows
private theorem box10544_14_gram0_run0_eq : (box10544_14_start.bind (run row10544Orientation.signs 20 0x2130321021303210b265403121304310321040312130321085b682b6a083908365b2439121303210)) = box10544_14_gram0_run0 := by decide +kernel

private theorem box10544_14_gram0_run : box10544_14_start.bind (run row10544Orientation.signs 20 0x2130321021303210b265403121304310321040312130321085b682b6a083908365b2439121303210) = box10544_14_gram0_run0 :=
  box10544_14_gram0_run0_eq

private def box10544_14_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_14_gram0_run0 0 0 7 8 (113930639774156) false).map Grid.toRows)
private def box10544_14_gram0_left : Option (Grid 12) := box10544_14_gram0_leftRows.map Grid.ofRows
private theorem box10544_14_gram0_left_eq : splitChild? row10544Orientation.signs box10544_14_gram0_run0 0 0 7 8 (113930639774156) false = box10544_14_gram0_left := by decide +kernel

private def box10544_14_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_14_gram0_run0 0 0 7 8 (113930639774156) true).map Grid.toRows)
private def box10544_14_gram0_right : Option (Grid 12) := box10544_14_gram0_rightRows.map Grid.ofRows
private theorem box10544_14_gram0_right_eq : splitChild? row10544Orientation.signs box10544_14_gram0_run0 0 0 7 8 (113930639774156) true = box10544_14_gram0_right := by decide +kernel

private def box10544_14_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_14_gram0_left.bind (run row10544Orientation.signs 10 0x8143431040314310403143104031431040314310))).map Grid.toRows)
private def box10544_14_gram1_run0 : Option (Grid 12) := box10544_14_gram1_run0Rows.map Grid.ofRows
private theorem box10544_14_gram1_run0_eq : (box10544_14_gram0_left.bind (run row10544Orientation.signs 10 0x8143431040314310403143104031431040314310)) = box10544_14_gram1_run0 := by decide +kernel

private theorem box10544_14_gram1_run : box10544_14_gram0_left.bind (run row10544Orientation.signs 10 0x8143431040314310403143104031431040314310) = box10544_14_gram1_run0 :=
  box10544_14_gram1_run0_eq

private def box10544_14_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_14_gram1_run0 0 0 4 7 (-97961292981276) false).map Grid.toRows)
private def box10544_14_gram1_left : Option (Grid 12) := box10544_14_gram1_leftRows.map Grid.ofRows
private theorem box10544_14_gram1_left_eq : splitChild? row10544Orientation.signs box10544_14_gram1_run0 0 0 4 7 (-97961292981276) false = box10544_14_gram1_left := by decide +kernel

private def box10544_14_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_14_gram1_run0 0 0 4 7 (-97961292981276) true).map Grid.toRows)
private def box10544_14_gram1_right : Option (Grid 12) := box10544_14_gram1_rightRows.map Grid.ofRows
private theorem box10544_14_gram1_right_eq : splitChild? row10544Orientation.signs box10544_14_gram1_run0 0 0 4 7 (-97961292981276) true = box10544_14_gram1_right := by decide +kernel

private theorem box10544_14_gram2_run : box10544_14_gram1_left.bind (run row10544Orientation.signs 0 0x0) = box10544_14_gram1_left :=
  run_from_zero row10544Orientation.signs 0 box10544_14_gram1_left

private def box10544_14_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_14_gram1_left 0 0 7 8 (73324079302415) false).map Grid.toRows)
private def box10544_14_gram2_left : Option (Grid 12) := box10544_14_gram2_leftRows.map Grid.ofRows
private theorem box10544_14_gram2_left_eq : splitChild? row10544Orientation.signs box10544_14_gram1_left 0 0 7 8 (73324079302415) false = box10544_14_gram2_left := by decide +kernel

private def box10544_14_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_14_gram1_left 0 0 7 8 (73324079302415) true).map Grid.toRows)
private def box10544_14_gram2_right : Option (Grid 12) := box10544_14_gram2_rightRows.map Grid.ofRows
private theorem box10544_14_gram2_right_eq : splitChild? row10544Orientation.signs box10544_14_gram1_left 0 0 7 8 (73324079302415) true = box10544_14_gram2_right := by decide +kernel

private def box10544_14_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_14_gram2_left.bind (run row10544Orientation.signs 5 0xb38787b3b38787b3b387))).map Grid.toRows)
private def box10544_14_gram3_run0 : Option (Grid 12) := box10544_14_gram3_run0Rows.map Grid.ofRows
private theorem box10544_14_gram3_run0_eq : (box10544_14_gram2_left.bind (run row10544Orientation.signs 5 0xb38787b3b38787b3b387)) = box10544_14_gram3_run0 := by decide +kernel

private theorem box10544_14_gram3_run : box10544_14_gram2_left.bind (run row10544Orientation.signs 5 0xb38787b3b38787b3b387) = box10544_14_gram3_run0 :=
  box10544_14_gram3_run0_eq

def box10544_14_gram3 : Tree 12 := .close 5 0xb38787b3b38787b3b387
private theorem box10544_14_gram3_checked : box10544_14_gram3.checkToFrom row10544Orientation.signs (fun _ => false) box10544_14_gram2_left = true :=
  Tree.checkToFrom_close_eq box10544_14_gram3_run (by decide +kernel)

private def box10544_14_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_14_gram2_right.bind (run row10544Orientation.signs 32 0x649886946498869464988694a0414031431064988694a194a974649886949784649874868694649886946498869464988694403143106498869440316498869443919031a687648791848174))).map Grid.toRows)
private def box10544_14_gram4_run0 : Option (Grid 12) := box10544_14_gram4_run0Rows.map Grid.ofRows
private theorem box10544_14_gram4_run0_eq : (box10544_14_gram2_right.bind (run row10544Orientation.signs 32 0x649886946498869464988694a0414031431064988694a194a974649886949784649874868694649886946498869464988694403143106498869440316498869443919031a687648791848174)) = box10544_14_gram4_run0 := by decide +kernel

private def box10544_14_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_14_gram4_run0.bind (run row10544Orientation.signs 6 0x649886946498869464988694))).map Grid.toRows)
private def box10544_14_gram4_run32 : Option (Grid 12) := box10544_14_gram4_run32Rows.map Grid.ofRows
private theorem box10544_14_gram4_run32_eq : (box10544_14_gram4_run0.bind (run row10544Orientation.signs 6 0x649886946498869464988694)) = box10544_14_gram4_run32 := by decide +kernel

private theorem box10544_14_gram4_run : box10544_14_gram2_right.bind (run row10544Orientation.signs 38 0x649886946498869464988694a0414031431064988694a194a974649886949784649874868694649886946498869464988694403143106498869440316498869443919031a687648791848174) = box10544_14_gram4_run32 :=
  run_from_eq row10544Orientation.signs 32 6 0x649886946498869464988694a0414031431064988694a194a974649886949784649874868694649886946498869464988694403143106498869440316498869443919031a687648791848174 box10544_14_gram4_run0_eq (box10544_14_gram4_run32_eq)

private def box10544_14_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_14_gram4_run32 0 0 4 7 (-121050679925552) false).map Grid.toRows)
private def box10544_14_gram4_left : Option (Grid 12) := box10544_14_gram4_leftRows.map Grid.ofRows
private theorem box10544_14_gram4_left_eq : splitChild? row10544Orientation.signs box10544_14_gram4_run32 0 0 4 7 (-121050679925552) false = box10544_14_gram4_left := by decide +kernel

private def box10544_14_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_14_gram4_run32 0 0 4 7 (-121050679925552) true).map Grid.toRows)
private def box10544_14_gram4_right : Option (Grid 12) := box10544_14_gram4_rightRows.map Grid.ofRows
private theorem box10544_14_gram4_right_eq : splitChild? row10544Orientation.signs box10544_14_gram4_run32 0 0 4 7 (-121050679925552) true = box10544_14_gram4_right := by decide +kernel

private def box10544_14_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_14_gram4_left.bind (run row10544Orientation.signs 1 0x8174))).map Grid.toRows)
private def box10544_14_gram5_run0 : Option (Grid 12) := box10544_14_gram5_run0Rows.map Grid.ofRows
private theorem box10544_14_gram5_run0_eq : (box10544_14_gram4_left.bind (run row10544Orientation.signs 1 0x8174)) = box10544_14_gram5_run0 := by decide +kernel

private theorem box10544_14_gram5_run : box10544_14_gram4_left.bind (run row10544Orientation.signs 1 0x8174) = box10544_14_gram5_run0 :=
  box10544_14_gram5_run0_eq

def box10544_14_gram5 : Tree 12 := .close 1 0x8174
private theorem box10544_14_gram5_checked : box10544_14_gram5.checkToFrom row10544Orientation.signs (fun _ => false) box10544_14_gram4_left = true :=
  Tree.checkToFrom_close_eq box10544_14_gram5_run (by decide +kernel)

private def box10544_14_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_14_gram4_right.bind (run row10544Orientation.signs 32 0x30414098809490624391923140313240213093104287429621b4b183906243919231826032402130931064982197b38742874296879486946084976480a390629271726140318260326061302130431072a8649863a7a086869461846084a674a86480a37183403182a0326061304310649863a7a6876387a286a0868794869497846084a674976440314310))).map Grid.toRows)
private def box10544_14_gram6_run0 : Option (Grid 12) := box10544_14_gram6_run0Rows.map Grid.ofRows
private theorem box10544_14_gram6_run0_eq : (box10544_14_gram4_right.bind (run row10544Orientation.signs 32 0x30414098809490624391923140313240213093104287429621b4b183906243919231826032402130931064982197b38742874296879486946084976480a390629271726140318260326061302130431072a8649863a7a086869461846084a674a86480a37183403182a0326061304310649863a7a6876387a286a0868794869497846084a674976440314310)) = box10544_14_gram6_run0 := by decide +kernel

private def box10544_14_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_14_gram6_run0.bind (run row10544Orientation.signs 32 0x30414098809490624391923140313240213093104287429621b4b183906243919231826032402130931064982197b38742874296879486946084976480a39062927172614031826032606130))).map Grid.toRows)
private def box10544_14_gram6_run32 : Option (Grid 12) := box10544_14_gram6_run32Rows.map Grid.ofRows
private theorem box10544_14_gram6_run32_eq : (box10544_14_gram6_run0.bind (run row10544Orientation.signs 32 0x30414098809490624391923140313240213093104287429621b4b183906243919231826032402130931064982197b38742874296879486946084976480a39062927172614031826032606130)) = box10544_14_gram6_run32 := by decide +kernel

private def box10544_14_gram6_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_14_gram6_run32.bind (run row10544Orientation.signs 6 0x304140988094906243919231))).map Grid.toRows)
private def box10544_14_gram6_run64 : Option (Grid 12) := box10544_14_gram6_run64Rows.map Grid.ofRows
private theorem box10544_14_gram6_run64_eq : (box10544_14_gram6_run32.bind (run row10544Orientation.signs 6 0x304140988094906243919231)) = box10544_14_gram6_run64 := by decide +kernel

private theorem box10544_14_gram6_run : box10544_14_gram4_right.bind (run row10544Orientation.signs 70 0x30414098809490624391923140313240213093104287429621b4b183906243919231826032402130931064982197b38742874296879486946084976480a390629271726140318260326061302130431072a8649863a7a086869461846084a674a86480a37183403182a0326061304310649863a7a6876387a286a0868794869497846084a674976440314310) = box10544_14_gram6_run64 :=
  run_from_eq row10544Orientation.signs 32 38 0x30414098809490624391923140313240213093104287429621b4b183906243919231826032402130931064982197b38742874296879486946084976480a390629271726140318260326061302130431072a8649863a7a086869461846084a674a86480a37183403182a0326061304310649863a7a6876387a286a0868794869497846084a674976440314310 box10544_14_gram6_run0_eq (run_from_eq row10544Orientation.signs 32 6 0x30414098809490624391923140313240213093104287429621b4b183906243919231826032402130931064982197b38742874296879486946084976480a39062927172614031826032606130 box10544_14_gram6_run32_eq (box10544_14_gram6_run64_eq))

def box10544_14_gram6 : Tree 12 := .close 70 0x30414098809490624391923140313240213093104287429621b4b183906243919231826032402130931064982197b38742874296879486946084976480a390629271726140318260326061302130431072a8649863a7a086869461846084a674a86480a37183403182a0326061304310649863a7a6876387a286a0868794869497846084a674976440314310
private theorem box10544_14_gram6_checked : box10544_14_gram6.checkToFrom row10544Orientation.signs (fun _ => false) box10544_14_gram4_right = true :=
  Tree.checkToFrom_close_eq box10544_14_gram6_run (by decide +kernel)

def box10544_14_gram4 : Tree 12 := .split 38 0x649886946498869464988694a0414031431064988694a194a974649886949784649874868694649886946498869464988694403143106498869440316498869443919031a687648791848174 4 7 (-121050679925552) box10544_14_gram5 box10544_14_gram6
private theorem box10544_14_gram4_checked : box10544_14_gram4.checkToFrom row10544Orientation.signs (fun _ => false) box10544_14_gram2_right = true :=
  Tree.checkToFrom_split_eq box10544_14_gram4_run box10544_14_gram4_left_eq box10544_14_gram4_right_eq box10544_14_gram5_checked box10544_14_gram6_checked

def box10544_14_gram2 : Tree 12 := .split 0 0x0 7 8 (73324079302415) box10544_14_gram3 box10544_14_gram4
private theorem box10544_14_gram2_checked : box10544_14_gram2.checkToFrom row10544Orientation.signs (fun _ => false) box10544_14_gram1_left = true :=
  Tree.checkToFrom_split_eq box10544_14_gram2_run box10544_14_gram2_left_eq box10544_14_gram2_right_eq box10544_14_gram3_checked box10544_14_gram4_checked

private theorem box10544_14_gram7_run : box10544_14_gram1_right.bind (run row10544Orientation.signs 0 0x0) = box10544_14_gram1_right :=
  run_from_zero row10544Orientation.signs 0 box10544_14_gram1_right

private def box10544_14_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_14_gram1_right 0 0 7 8 (73324079302415) false).map Grid.toRows)
private def box10544_14_gram7_left : Option (Grid 12) := box10544_14_gram7_leftRows.map Grid.ofRows
private theorem box10544_14_gram7_left_eq : splitChild? row10544Orientation.signs box10544_14_gram1_right 0 0 7 8 (73324079302415) false = box10544_14_gram7_left := by decide +kernel

private def box10544_14_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_14_gram1_right 0 0 7 8 (73324079302415) true).map Grid.toRows)
private def box10544_14_gram7_right : Option (Grid 12) := box10544_14_gram7_rightRows.map Grid.ofRows
private theorem box10544_14_gram7_right_eq : splitChild? row10544Orientation.signs box10544_14_gram1_right 0 0 7 8 (73324079302415) true = box10544_14_gram7_right := by decide +kernel

private def box10544_14_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_14_gram7_left.bind (run row10544Orientation.signs 5 0xb38787b3b38787b3b387))).map Grid.toRows)
private def box10544_14_gram8_run0 : Option (Grid 12) := box10544_14_gram8_run0Rows.map Grid.ofRows
private theorem box10544_14_gram8_run0_eq : (box10544_14_gram7_left.bind (run row10544Orientation.signs 5 0xb38787b3b38787b3b387)) = box10544_14_gram8_run0 := by decide +kernel

private theorem box10544_14_gram8_run : box10544_14_gram7_left.bind (run row10544Orientation.signs 5 0xb38787b3b38787b3b387) = box10544_14_gram8_run0 :=
  box10544_14_gram8_run0_eq

def box10544_14_gram8 : Tree 12 := .close 5 0xb38787b3b38787b3b387
private theorem box10544_14_gram8_checked : box10544_14_gram8.checkToFrom row10544Orientation.signs (fun _ => false) box10544_14_gram7_left = true :=
  Tree.checkToFrom_close_eq box10544_14_gram8_run (by decide +kernel)

private def box10544_14_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_14_gram7_right.bind (run row10544Orientation.signs 3 0xb07372a8b387))).map Grid.toRows)
private def box10544_14_gram9_run0 : Option (Grid 12) := box10544_14_gram9_run0Rows.map Grid.ofRows
private theorem box10544_14_gram9_run0_eq : (box10544_14_gram7_right.bind (run row10544Orientation.signs 3 0xb07372a8b387)) = box10544_14_gram9_run0 := by decide +kernel

private theorem box10544_14_gram9_run : box10544_14_gram7_right.bind (run row10544Orientation.signs 3 0xb07372a8b387) = box10544_14_gram9_run0 :=
  box10544_14_gram9_run0_eq

private def box10544_14_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_14_gram9_run0 0 0 4 7 (-63369827619993) false).map Grid.toRows)
private def box10544_14_gram9_left : Option (Grid 12) := box10544_14_gram9_leftRows.map Grid.ofRows
private theorem box10544_14_gram9_left_eq : splitChild? row10544Orientation.signs box10544_14_gram9_run0 0 0 4 7 (-63369827619993) false = box10544_14_gram9_left := by decide +kernel

private def box10544_14_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_14_gram9_run0 0 0 4 7 (-63369827619993) true).map Grid.toRows)
private def box10544_14_gram9_right : Option (Grid 12) := box10544_14_gram9_rightRows.map Grid.ofRows
private theorem box10544_14_gram9_right_eq : splitChild? row10544Orientation.signs box10544_14_gram9_run0 0 0 4 7 (-63369827619993) true = box10544_14_gram9_right := by decide +kernel

private theorem box10544_14_gram10_run : box10544_14_gram9_left.bind (run row10544Orientation.signs 0 0x0) = box10544_14_gram9_left :=
  run_from_zero row10544Orientation.signs 0 box10544_14_gram9_left

private def box10544_14_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_14_gram9_left 0 0 7 8 (93627359538285) false).map Grid.toRows)
private def box10544_14_gram10_left : Option (Grid 12) := box10544_14_gram10_leftRows.map Grid.ofRows
private theorem box10544_14_gram10_left_eq : splitChild? row10544Orientation.signs box10544_14_gram9_left 0 0 7 8 (93627359538285) false = box10544_14_gram10_left := by decide +kernel

private def box10544_14_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_14_gram9_left 0 0 7 8 (93627359538285) true).map Grid.toRows)
private def box10544_14_gram10_right : Option (Grid 12) := box10544_14_gram10_rightRows.map Grid.ofRows
private theorem box10544_14_gram10_right_eq : splitChild? row10544Orientation.signs box10544_14_gram9_left 0 0 7 8 (93627359538285) true = box10544_14_gram10_right := by decide +kernel

private def box10544_14_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_14_gram10_left.bind (run row10544Orientation.signs 3 0xb38770838173))).map Grid.toRows)
private def box10544_14_gram11_run0 : Option (Grid 12) := box10544_14_gram11_run0Rows.map Grid.ofRows
private theorem box10544_14_gram11_run0_eq : (box10544_14_gram10_left.bind (run row10544Orientation.signs 3 0xb38770838173)) = box10544_14_gram11_run0 := by decide +kernel

private theorem box10544_14_gram11_run : box10544_14_gram10_left.bind (run row10544Orientation.signs 3 0xb38770838173) = box10544_14_gram11_run0 :=
  box10544_14_gram11_run0_eq

private def box10544_14_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_14_gram11_run0 0 0 4 7 (-80665560300635) false).map Grid.toRows)
private def box10544_14_gram11_left : Option (Grid 12) := box10544_14_gram11_leftRows.map Grid.ofRows
private theorem box10544_14_gram11_left_eq : splitChild? row10544Orientation.signs box10544_14_gram11_run0 0 0 4 7 (-80665560300635) false = box10544_14_gram11_left := by decide +kernel

private def box10544_14_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_14_gram11_run0 0 0 4 7 (-80665560300635) true).map Grid.toRows)
private def box10544_14_gram11_right : Option (Grid 12) := box10544_14_gram11_rightRows.map Grid.ofRows
private theorem box10544_14_gram11_right_eq : splitChild? row10544Orientation.signs box10544_14_gram11_run0 0 0 4 7 (-80665560300635) true = box10544_14_gram11_right := by decide +kernel

private def box10544_14_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_14_gram11_left.bind (run row10544Orientation.signs 5 0xba83927172a89784a874))).map Grid.toRows)
private def box10544_14_gram12_run0 : Option (Grid 12) := box10544_14_gram12_run0Rows.map Grid.ofRows
private theorem box10544_14_gram12_run0_eq : (box10544_14_gram11_left.bind (run row10544Orientation.signs 5 0xba83927172a89784a874)) = box10544_14_gram12_run0 := by decide +kernel

private theorem box10544_14_gram12_run : box10544_14_gram11_left.bind (run row10544Orientation.signs 5 0xba83927172a89784a874) = box10544_14_gram12_run0 :=
  box10544_14_gram12_run0_eq

private def box10544_14_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_14_gram12_run0 0 0 7 8 (83475719420350) false).map Grid.toRows)
private def box10544_14_gram12_left : Option (Grid 12) := box10544_14_gram12_leftRows.map Grid.ofRows
private theorem box10544_14_gram12_left_eq : splitChild? row10544Orientation.signs box10544_14_gram12_run0 0 0 7 8 (83475719420350) false = box10544_14_gram12_left := by decide +kernel

private def box10544_14_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_14_gram12_run0 0 0 7 8 (83475719420350) true).map Grid.toRows)
private def box10544_14_gram12_right : Option (Grid 12) := box10544_14_gram12_rightRows.map Grid.ofRows
private theorem box10544_14_gram12_right_eq : splitChild? row10544Orientation.signs box10544_14_gram12_run0 0 0 7 8 (83475719420350) true = box10544_14_gram12_right := by decide +kernel

private def box10544_14_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_14_gram12_left.bind (run row10544Orientation.signs 29 0x629092606087709660b486949084b04390629271403164b04310729660b4b07392714031b6a76497ba87a687b487b387438772969784a8747083))).map Grid.toRows)
private def box10544_14_gram13_run0 : Option (Grid 12) := box10544_14_gram13_run0Rows.map Grid.ofRows
private theorem box10544_14_gram13_run0_eq : (box10544_14_gram12_left.bind (run row10544Orientation.signs 29 0x629092606087709660b486949084b04390629271403164b04310729660b4b07392714031b6a76497ba87a687b487b387438772969784a8747083)) = box10544_14_gram13_run0 := by decide +kernel

private theorem box10544_14_gram13_run : box10544_14_gram12_left.bind (run row10544Orientation.signs 29 0x629092606087709660b486949084b04390629271403164b04310729660b4b07392714031b6a76497ba87a687b487b387438772969784a8747083) = box10544_14_gram13_run0 :=
  box10544_14_gram13_run0_eq

def box10544_14_gram13 : Tree 12 := .close 29 0x629092606087709660b486949084b04390629271403164b04310729660b4b07392714031b6a76497ba87a687b487b387438772969784a8747083
private theorem box10544_14_gram13_checked : box10544_14_gram13.checkToFrom row10544Orientation.signs (fun _ => false) box10544_14_gram12_left = true :=
  Tree.checkToFrom_close_eq box10544_14_gram13_run (by decide +kernel)

private def box10544_14_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_14_gram12_right.bind (run row10544Orientation.signs 32 0x6498638761b460b48694613064988694649863a78694a674649860b486946498869464988694649886946498869464988694403164988694b1837183b07343916498a3b7b6a7ba87a687b4876487b38743879184a87486748174))).map Grid.toRows)
private def box10544_14_gram14_run0 : Option (Grid 12) := box10544_14_gram14_run0Rows.map Grid.ofRows
private theorem box10544_14_gram14_run0_eq : (box10544_14_gram12_right.bind (run row10544Orientation.signs 32 0x6498638761b460b48694613064988694649863a78694a674649860b486946498869464988694649886946498869464988694403164988694b1837183b07343916498a3b7b6a7ba87a687b4876487b38743879184a87486748174)) = box10544_14_gram14_run0 := by decide +kernel

private def box10544_14_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_14_gram14_run0.bind (run row10544Orientation.signs 13 0x6498638761b460b48694613064988694649863a78694a6746498))).map Grid.toRows)
private def box10544_14_gram14_run32 : Option (Grid 12) := box10544_14_gram14_run32Rows.map Grid.ofRows
private theorem box10544_14_gram14_run32_eq : (box10544_14_gram14_run0.bind (run row10544Orientation.signs 13 0x6498638761b460b48694613064988694649863a78694a6746498)) = box10544_14_gram14_run32 := by decide +kernel

private theorem box10544_14_gram14_run : box10544_14_gram12_right.bind (run row10544Orientation.signs 45 0x6498638761b460b48694613064988694649863a78694a674649860b486946498869464988694649886946498869464988694403164988694b1837183b07343916498a3b7b6a7ba87a687b4876487b38743879184a87486748174) = box10544_14_gram14_run32 :=
  run_from_eq row10544Orientation.signs 32 13 0x6498638761b460b48694613064988694649863a78694a674649860b486946498869464988694649886946498869464988694403164988694b1837183b07343916498a3b7b6a7ba87a687b4876487b38743879184a87486748174 box10544_14_gram14_run0_eq (box10544_14_gram14_run32_eq)

private def box10544_14_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_14_gram14_run32 0 0 4 7 (-89313426640956) false).map Grid.toRows)
private def box10544_14_gram14_left : Option (Grid 12) := box10544_14_gram14_leftRows.map Grid.ofRows
private theorem box10544_14_gram14_left_eq : splitChild? row10544Orientation.signs box10544_14_gram14_run32 0 0 4 7 (-89313426640956) false = box10544_14_gram14_left := by decide +kernel

private def box10544_14_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_14_gram14_run32 0 0 4 7 (-89313426640956) true).map Grid.toRows)
private def box10544_14_gram14_right : Option (Grid 12) := box10544_14_gram14_rightRows.map Grid.ofRows
private theorem box10544_14_gram14_right_eq : splitChild? row10544Orientation.signs box10544_14_gram14_run32 0 0 4 7 (-89313426640956) true = box10544_14_gram14_right := by decide +kernel

private def box10544_14_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_14_gram14_left.bind (run row10544Orientation.signs 19 0x6290926060b490849062927172614031613072a86498b6a7ba87b48743879784a87486746174))).map Grid.toRows)
private def box10544_14_gram15_run0 : Option (Grid 12) := box10544_14_gram15_run0Rows.map Grid.ofRows
private theorem box10544_14_gram15_run0_eq : (box10544_14_gram14_left.bind (run row10544Orientation.signs 19 0x6290926060b490849062927172614031613072a86498b6a7ba87b48743879784a87486746174)) = box10544_14_gram15_run0 := by decide +kernel

private theorem box10544_14_gram15_run : box10544_14_gram14_left.bind (run row10544Orientation.signs 19 0x6290926060b490849062927172614031613072a86498b6a7ba87b48743879784a87486746174) = box10544_14_gram15_run0 :=
  box10544_14_gram15_run0_eq

def box10544_14_gram15 : Tree 12 := .close 19 0x6290926060b490849062927172614031613072a86498b6a7ba87b48743879784a87486746174
private theorem box10544_14_gram15_checked : box10544_14_gram15.checkToFrom row10544Orientation.signs (fun _ => false) box10544_14_gram14_left = true :=
  Tree.checkToFrom_close_eq box10544_14_gram15_run (by decide +kernel)

private def box10544_14_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_14_gram14_right.bind (run row10544Orientation.signs 20 0x209660b49084b04392717261403161b021306498b6a7ba87b4874387729686949784a87461743260))).map Grid.toRows)
private def box10544_14_gram16_run0 : Option (Grid 12) := box10544_14_gram16_run0Rows.map Grid.ofRows
private theorem box10544_14_gram16_run0_eq : (box10544_14_gram14_right.bind (run row10544Orientation.signs 20 0x209660b49084b04392717261403161b021306498b6a7ba87b4874387729686949784a87461743260)) = box10544_14_gram16_run0 := by decide +kernel

private theorem box10544_14_gram16_run : box10544_14_gram14_right.bind (run row10544Orientation.signs 20 0x209660b49084b04392717261403161b021306498b6a7ba87b4874387729686949784a87461743260) = box10544_14_gram16_run0 :=
  box10544_14_gram16_run0_eq

def box10544_14_gram16 : Tree 12 := .close 20 0x209660b49084b04392717261403161b021306498b6a7ba87b4874387729686949784a87461743260
private theorem box10544_14_gram16_checked : box10544_14_gram16.checkToFrom row10544Orientation.signs (fun _ => false) box10544_14_gram14_right = true :=
  Tree.checkToFrom_close_eq box10544_14_gram16_run (by decide +kernel)

def box10544_14_gram14 : Tree 12 := .split 45 0x6498638761b460b48694613064988694649863a78694a674649860b486946498869464988694649886946498869464988694403164988694b1837183b07343916498a3b7b6a7ba87a687b4876487b38743879184a87486748174 4 7 (-89313426640956) box10544_14_gram15 box10544_14_gram16
private theorem box10544_14_gram14_checked : box10544_14_gram14.checkToFrom row10544Orientation.signs (fun _ => false) box10544_14_gram12_right = true :=
  Tree.checkToFrom_split_eq box10544_14_gram14_run box10544_14_gram14_left_eq box10544_14_gram14_right_eq box10544_14_gram15_checked box10544_14_gram16_checked

def box10544_14_gram12 : Tree 12 := .split 5 0xba83927172a89784a874 7 8 (83475719420350) box10544_14_gram13 box10544_14_gram14
private theorem box10544_14_gram12_checked : box10544_14_gram12.checkToFrom row10544Orientation.signs (fun _ => false) box10544_14_gram11_left = true :=
  Tree.checkToFrom_split_eq box10544_14_gram12_run box10544_14_gram12_left_eq box10544_14_gram12_right_eq box10544_14_gram13_checked box10544_14_gram14_checked

private def box10544_14_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_14_gram11_right.bind (run row10544Orientation.signs 32 0x913093109384918490848174718381439062927140314310729660b491848143b043927140314310438772969271403172a843b76497b48797849184a8748174))).map Grid.toRows)
private def box10544_14_gram17_run0 : Option (Grid 12) := box10544_14_gram17_run0Rows.map Grid.ofRows
private theorem box10544_14_gram17_run0_eq : (box10544_14_gram11_right.bind (run row10544Orientation.signs 32 0x913093109384918490848174718381439062927140314310729660b491848143b043927140314310438772969271403172a843b76497b48797849184a8748174)) = box10544_14_gram17_run0 := by decide +kernel

private theorem box10544_14_gram17_run : box10544_14_gram11_right.bind (run row10544Orientation.signs 32 0x913093109384918490848174718381439062927140314310729660b491848143b043927140314310438772969271403172a843b76497b48797849184a8748174) = box10544_14_gram17_run0 :=
  box10544_14_gram17_run0_eq

def box10544_14_gram17 : Tree 12 := .close 32 0x913093109384918490848174718381439062927140314310729660b491848143b043927140314310438772969271403172a843b76497b48797849184a8748174
private theorem box10544_14_gram17_checked : box10544_14_gram17.checkToFrom row10544Orientation.signs (fun _ => false) box10544_14_gram11_right = true :=
  Tree.checkToFrom_close_eq box10544_14_gram17_run (by decide +kernel)

def box10544_14_gram11 : Tree 12 := .split 3 0xb38770838173 4 7 (-80665560300635) box10544_14_gram12 box10544_14_gram17
private theorem box10544_14_gram11_checked : box10544_14_gram11.checkToFrom row10544Orientation.signs (fun _ => false) box10544_14_gram10_left = true :=
  Tree.checkToFrom_split_eq box10544_14_gram11_run box10544_14_gram11_left_eq box10544_14_gram11_right_eq box10544_14_gram12_checked box10544_14_gram17_checked

private def box10544_14_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_14_gram10_right.bind (run row10544Orientation.signs 19 0x64988694649861a486946498ba658694649865a78694a194a97475a8a6876487b38763879784))).map Grid.toRows)
private def box10544_14_gram18_run0 : Option (Grid 12) := box10544_14_gram18_run0Rows.map Grid.ofRows
private theorem box10544_14_gram18_run0_eq : (box10544_14_gram10_right.bind (run row10544Orientation.signs 19 0x64988694649861a486946498ba658694649865a78694a194a97475a8a6876487b38763879784)) = box10544_14_gram18_run0 := by decide +kernel

private theorem box10544_14_gram18_run : box10544_14_gram10_right.bind (run row10544Orientation.signs 19 0x64988694649861a486946498ba658694649865a78694a194a97475a8a6876487b38763879784) = box10544_14_gram18_run0 :=
  box10544_14_gram18_run0_eq

private def box10544_14_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_14_gram18_run0 0 0 4 7 (-80665560300635) false).map Grid.toRows)
private def box10544_14_gram18_left : Option (Grid 12) := box10544_14_gram18_leftRows.map Grid.ofRows
private theorem box10544_14_gram18_left_eq : splitChild? row10544Orientation.signs box10544_14_gram18_run0 0 0 4 7 (-80665560300635) false = box10544_14_gram18_left := by decide +kernel

private def box10544_14_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_14_gram18_run0 0 0 4 7 (-80665560300635) true).map Grid.toRows)
private def box10544_14_gram18_right : Option (Grid 12) := box10544_14_gram18_rightRows.map Grid.ofRows
private theorem box10544_14_gram18_right_eq : splitChild? row10544Orientation.signs box10544_14_gram18_run0 0 0 4 7 (-80665560300635) true = box10544_14_gram18_right := by decide +kernel

private def box10544_14_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_14_gram18_left.bind (run row10544Orientation.signs 32 0x906292319031913021309310321093a8a3b7ba8721966184a964a8649062927172619031613063b872a86498869461846084a674403164988694a97471834391649864879784918486748174))).map Grid.toRows)
private def box10544_14_gram19_run0 : Option (Grid 12) := box10544_14_gram19_run0Rows.map Grid.ofRows
private theorem box10544_14_gram19_run0_eq : (box10544_14_gram18_left.bind (run row10544Orientation.signs 32 0x906292319031913021309310321093a8a3b7ba8721966184a964a8649062927172619031613063b872a86498869461846084a674403164988694a97471834391649864879784918486748174)) = box10544_14_gram19_run0 := by decide +kernel

private def box10544_14_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_14_gram19_run0.bind (run row10544Orientation.signs 6 0x906292319031913021309310))).map Grid.toRows)
private def box10544_14_gram19_run32 : Option (Grid 12) := box10544_14_gram19_run32Rows.map Grid.ofRows
private theorem box10544_14_gram19_run32_eq : (box10544_14_gram19_run0.bind (run row10544Orientation.signs 6 0x906292319031913021309310)) = box10544_14_gram19_run32 := by decide +kernel

private theorem box10544_14_gram19_run : box10544_14_gram18_left.bind (run row10544Orientation.signs 38 0x906292319031913021309310321093a8a3b7ba8721966184a964a8649062927172619031613063b872a86498869461846084a674403164988694a97471834391649864879784918486748174) = box10544_14_gram19_run32 :=
  run_from_eq row10544Orientation.signs 32 6 0x906292319031913021309310321093a8a3b7ba8721966184a964a8649062927172619031613063b872a86498869461846084a674403164988694a97471834391649864879784918486748174 box10544_14_gram19_run0_eq (box10544_14_gram19_run32_eq)

def box10544_14_gram19 : Tree 12 := .close 38 0x906292319031913021309310321093a8a3b7ba8721966184a964a8649062927172619031613063b872a86498869461846084a674403164988694a97471834391649864879784918486748174
private theorem box10544_14_gram19_checked : box10544_14_gram19.checkToFrom row10544Orientation.signs (fun _ => false) box10544_14_gram18_left = true :=
  Tree.checkToFrom_close_eq box10544_14_gram19_run (by decide +kernel)

private def box10544_14_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_14_gram18_right.bind (run row10544Orientation.signs 10 0x64988694649886946498869464988694b1748174))).map Grid.toRows)
private def box10544_14_gram20_run0 : Option (Grid 12) := box10544_14_gram20_run0Rows.map Grid.ofRows
private theorem box10544_14_gram20_run0_eq : (box10544_14_gram18_right.bind (run row10544Orientation.signs 10 0x64988694649886946498869464988694b1748174)) = box10544_14_gram20_run0 := by decide +kernel

private theorem box10544_14_gram20_run : box10544_14_gram18_right.bind (run row10544Orientation.signs 10 0x64988694649886946498869464988694b1748174) = box10544_14_gram20_run0 :=
  box10544_14_gram20_run0_eq

private def box10544_14_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_14_gram20_run0 0 0 7 8 (103778999656220) false).map Grid.toRows)
private def box10544_14_gram20_left : Option (Grid 12) := box10544_14_gram20_leftRows.map Grid.ofRows
private theorem box10544_14_gram20_left_eq : splitChild? row10544Orientation.signs box10544_14_gram20_run0 0 0 7 8 (103778999656220) false = box10544_14_gram20_left := by decide +kernel

private def box10544_14_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_14_gram20_run0 0 0 7 8 (103778999656220) true).map Grid.toRows)
private def box10544_14_gram20_right : Option (Grid 12) := box10544_14_gram20_rightRows.map Grid.ofRows
private theorem box10544_14_gram20_right_eq : splitChild? row10544Orientation.signs box10544_14_gram20_run0 0 0 7 8 (103778999656220) true = box10544_14_gram20_right := by decide +kernel

private def box10544_14_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_14_gram20_left.bind (run row10544Orientation.signs 32 0x9084906292314031324043104210429660b4938491848174718381439271403164b04310b6a74387a6b5ba747183b073b043403172a843b7ba87a687b487b38781747083))).map Grid.toRows)
private def box10544_14_gram21_run0 : Option (Grid 12) := box10544_14_gram21_run0Rows.map Grid.ofRows
private theorem box10544_14_gram21_run0_eq : (box10544_14_gram20_left.bind (run row10544Orientation.signs 32 0x9084906292314031324043104210429660b4938491848174718381439271403164b04310b6a74387a6b5ba747183b073b043403172a843b7ba87a687b487b38781747083)) = box10544_14_gram21_run0 := by decide +kernel

private def box10544_14_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_14_gram21_run0.bind (run row10544Orientation.signs 2 0x90849062))).map Grid.toRows)
private def box10544_14_gram21_run32 : Option (Grid 12) := box10544_14_gram21_run32Rows.map Grid.ofRows
private theorem box10544_14_gram21_run32_eq : (box10544_14_gram21_run0.bind (run row10544Orientation.signs 2 0x90849062)) = box10544_14_gram21_run32 := by decide +kernel

private theorem box10544_14_gram21_run : box10544_14_gram20_left.bind (run row10544Orientation.signs 34 0x9084906292314031324043104210429660b4938491848174718381439271403164b04310b6a74387a6b5ba747183b073b043403172a843b7ba87a687b487b38781747083) = box10544_14_gram21_run32 :=
  run_from_eq row10544Orientation.signs 32 2 0x9084906292314031324043104210429660b4938491848174718381439271403164b04310b6a74387a6b5ba747183b073b043403172a843b7ba87a687b487b38781747083 box10544_14_gram21_run0_eq (box10544_14_gram21_run32_eq)

def box10544_14_gram21 : Tree 12 := .close 34 0x9084906292314031324043104210429660b4938491848174718381439271403164b04310b6a74387a6b5ba747183b073b043403172a843b7ba87a687b487b38781747083
private theorem box10544_14_gram21_checked : box10544_14_gram21.checkToFrom row10544Orientation.signs (fun _ => false) box10544_14_gram20_left = true :=
  Tree.checkToFrom_close_eq box10544_14_gram21_run (by decide +kernel)

private def box10544_14_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_14_gram20_right.bind (run row10544Orientation.signs 32 0x409880949062927172614031613021304310321043b96387b98663b421b4869460846174b193b9434031431093b86498b6a7ba8742b64296b986b26561b4a8948694a974a674b1837183b9439271403172a8649843b765a7a687b4876487b3879784867481747183))).map Grid.toRows)
private def box10544_14_gram22_run0 : Option (Grid 12) := box10544_14_gram22_run0Rows.map Grid.ofRows
private theorem box10544_14_gram22_run0_eq : (box10544_14_gram20_right.bind (run row10544Orientation.signs 32 0x409880949062927172614031613021304310321043b96387b98663b421b4869460846174b193b9434031431093b86498b6a7ba8742b64296b986b26561b4a8948694a974a674b1837183b9439271403172a8649843b765a7a687b4876487b3879784867481747183)) = box10544_14_gram22_run0 := by decide +kernel

private def box10544_14_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_14_gram22_run0.bind (run row10544Orientation.signs 20 0x409880949062927172614031613021304310321043b96387b98663b421b4869460846174b193b943))).map Grid.toRows)
private def box10544_14_gram22_run32 : Option (Grid 12) := box10544_14_gram22_run32Rows.map Grid.ofRows
private theorem box10544_14_gram22_run32_eq : (box10544_14_gram22_run0.bind (run row10544Orientation.signs 20 0x409880949062927172614031613021304310321043b96387b98663b421b4869460846174b193b943)) = box10544_14_gram22_run32 := by decide +kernel

private theorem box10544_14_gram22_run : box10544_14_gram20_right.bind (run row10544Orientation.signs 52 0x409880949062927172614031613021304310321043b96387b98663b421b4869460846174b193b9434031431093b86498b6a7ba8742b64296b986b26561b4a8948694a974a674b1837183b9439271403172a8649843b765a7a687b4876487b3879784867481747183) = box10544_14_gram22_run32 :=
  run_from_eq row10544Orientation.signs 32 20 0x409880949062927172614031613021304310321043b96387b98663b421b4869460846174b193b9434031431093b86498b6a7ba8742b64296b986b26561b4a8948694a974a674b1837183b9439271403172a8649843b765a7a687b4876487b3879784867481747183 box10544_14_gram22_run0_eq (box10544_14_gram22_run32_eq)

def box10544_14_gram22 : Tree 12 := .close 52 0x409880949062927172614031613021304310321043b96387b98663b421b4869460846174b193b9434031431093b86498b6a7ba8742b64296b986b26561b4a8948694a974a674b1837183b9439271403172a8649843b765a7a687b4876487b3879784867481747183
private theorem box10544_14_gram22_checked : box10544_14_gram22.checkToFrom row10544Orientation.signs (fun _ => false) box10544_14_gram20_right = true :=
  Tree.checkToFrom_close_eq box10544_14_gram22_run (by decide +kernel)

def box10544_14_gram20 : Tree 12 := .split 10 0x64988694649886946498869464988694b1748174 7 8 (103778999656220) box10544_14_gram21 box10544_14_gram22
private theorem box10544_14_gram20_checked : box10544_14_gram20.checkToFrom row10544Orientation.signs (fun _ => false) box10544_14_gram18_right = true :=
  Tree.checkToFrom_split_eq box10544_14_gram20_run box10544_14_gram20_left_eq box10544_14_gram20_right_eq box10544_14_gram21_checked box10544_14_gram22_checked

def box10544_14_gram18 : Tree 12 := .split 19 0x64988694649861a486946498ba658694649865a78694a194a97475a8a6876487b38763879784 4 7 (-80665560300635) box10544_14_gram19 box10544_14_gram20
private theorem box10544_14_gram18_checked : box10544_14_gram18.checkToFrom row10544Orientation.signs (fun _ => false) box10544_14_gram10_right = true :=
  Tree.checkToFrom_split_eq box10544_14_gram18_run box10544_14_gram18_left_eq box10544_14_gram18_right_eq box10544_14_gram19_checked box10544_14_gram20_checked

def box10544_14_gram10 : Tree 12 := .split 0 0x0 7 8 (93627359538285) box10544_14_gram11 box10544_14_gram18
private theorem box10544_14_gram10_checked : box10544_14_gram10.checkToFrom row10544Orientation.signs (fun _ => false) box10544_14_gram9_left = true :=
  Tree.checkToFrom_split_eq box10544_14_gram10_run box10544_14_gram10_left_eq box10544_14_gram10_right_eq box10544_14_gram11_checked box10544_14_gram18_checked

private def box10544_14_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_14_gram9_right.bind (run row10544Orientation.signs 32 0x3190938491849084817471838143906243919231324021304310421060b493849184b0738143b04340313240213043104210649870844391403132404310421086b99184b94381434391b97140314310918481434391403143109184b18381434391403143b742a791848174))).map Grid.toRows)
private def box10544_14_gram23_run0 : Option (Grid 12) := box10544_14_gram23_run0Rows.map Grid.ofRows
private theorem box10544_14_gram23_run0_eq : (box10544_14_gram9_right.bind (run row10544Orientation.signs 32 0x3190938491849084817471838143906243919231324021304310421060b493849184b0738143b04340313240213043104210649870844391403132404310421086b99184b94381434391b97140314310918481434391403143109184b18381434391403143b742a791848174)) = box10544_14_gram23_run0 := by decide +kernel

private def box10544_14_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_14_gram23_run0.bind (run row10544Orientation.signs 22 0x3190938491849084817471838143906243919231324021304310421060b493849184b0738143b04340313240))).map Grid.toRows)
private def box10544_14_gram23_run32 : Option (Grid 12) := box10544_14_gram23_run32Rows.map Grid.ofRows
private theorem box10544_14_gram23_run32_eq : (box10544_14_gram23_run0.bind (run row10544Orientation.signs 22 0x3190938491849084817471838143906243919231324021304310421060b493849184b0738143b04340313240)) = box10544_14_gram23_run32 := by decide +kernel

private theorem box10544_14_gram23_run : box10544_14_gram9_right.bind (run row10544Orientation.signs 54 0x3190938491849084817471838143906243919231324021304310421060b493849184b0738143b04340313240213043104210649870844391403132404310421086b99184b94381434391b97140314310918481434391403143109184b18381434391403143b742a791848174) = box10544_14_gram23_run32 :=
  run_from_eq row10544Orientation.signs 32 22 0x3190938491849084817471838143906243919231324021304310421060b493849184b0738143b04340313240213043104210649870844391403132404310421086b99184b94381434391b97140314310918481434391403143109184b18381434391403143b742a791848174 box10544_14_gram23_run0_eq (box10544_14_gram23_run32_eq)

def box10544_14_gram23 : Tree 12 := .close 54 0x3190938491849084817471838143906243919231324021304310421060b493849184b0738143b04340313240213043104210649870844391403132404310421086b99184b94381434391b97140314310918481434391403143109184b18381434391403143b742a791848174
private theorem box10544_14_gram23_checked : box10544_14_gram23.checkToFrom row10544Orientation.signs (fun _ => false) box10544_14_gram9_right = true :=
  Tree.checkToFrom_close_eq box10544_14_gram23_run (by decide +kernel)

def box10544_14_gram9 : Tree 12 := .split 3 0xb07372a8b387 4 7 (-63369827619993) box10544_14_gram10 box10544_14_gram23
private theorem box10544_14_gram9_checked : box10544_14_gram9.checkToFrom row10544Orientation.signs (fun _ => false) box10544_14_gram7_right = true :=
  Tree.checkToFrom_split_eq box10544_14_gram9_run box10544_14_gram9_left_eq box10544_14_gram9_right_eq box10544_14_gram10_checked box10544_14_gram23_checked

def box10544_14_gram7 : Tree 12 := .split 0 0x0 7 8 (73324079302415) box10544_14_gram8 box10544_14_gram9
private theorem box10544_14_gram7_checked : box10544_14_gram7.checkToFrom row10544Orientation.signs (fun _ => false) box10544_14_gram1_right = true :=
  Tree.checkToFrom_split_eq box10544_14_gram7_run box10544_14_gram7_left_eq box10544_14_gram7_right_eq box10544_14_gram8_checked box10544_14_gram9_checked

def box10544_14_gram1 : Tree 12 := .split 10 0x8143431040314310403143104031431040314310 4 7 (-97961292981276) box10544_14_gram2 box10544_14_gram7
private theorem box10544_14_gram1_checked : box10544_14_gram1.checkToFrom row10544Orientation.signs (fun _ => false) box10544_14_gram0_left = true :=
  Tree.checkToFrom_split_eq box10544_14_gram1_run box10544_14_gram1_left_eq box10544_14_gram1_right_eq box10544_14_gram2_checked box10544_14_gram7_checked

private def box10544_14_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_14_gram0_right.bind (run row10544Orientation.signs 13 0x71838143431040314310879440317480431075a8648740314310))).map Grid.toRows)
private def box10544_14_gram24_run0 : Option (Grid 12) := box10544_14_gram24_run0Rows.map Grid.ofRows
private theorem box10544_14_gram24_run0_eq : (box10544_14_gram0_right.bind (run row10544Orientation.signs 13 0x71838143431040314310879440317480431075a8648740314310)) = box10544_14_gram24_run0 := by decide +kernel

private theorem box10544_14_gram24_run : box10544_14_gram0_right.bind (run row10544Orientation.signs 13 0x71838143431040314310879440317480431075a8648740314310) = box10544_14_gram24_run0 :=
  box10544_14_gram24_run0_eq

private def box10544_14_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_14_gram24_run0 0 0 4 7 (-82273175735959) false).map Grid.toRows)
private def box10544_14_gram24_left : Option (Grid 12) := box10544_14_gram24_leftRows.map Grid.ofRows
private theorem box10544_14_gram24_left_eq : splitChild? row10544Orientation.signs box10544_14_gram24_run0 0 0 4 7 (-82273175735959) false = box10544_14_gram24_left := by decide +kernel

private def box10544_14_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_14_gram24_run0 0 0 4 7 (-82273175735959) true).map Grid.toRows)
private def box10544_14_gram24_right : Option (Grid 12) := box10544_14_gram24_rightRows.map Grid.ofRows
private theorem box10544_14_gram24_right_eq : splitChild? row10544Orientation.signs box10544_14_gram24_run0 0 0 4 7 (-82273175735959) true = box10544_14_gram24_right := by decide +kernel

private def box10544_14_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_14_gram24_left.bind (run row10544Orientation.signs 1 0x9487))).map Grid.toRows)
private def box10544_14_gram25_run0 : Option (Grid 12) := box10544_14_gram25_run0Rows.map Grid.ofRows
private theorem box10544_14_gram25_run0_eq : (box10544_14_gram24_left.bind (run row10544Orientation.signs 1 0x9487)) = box10544_14_gram25_run0 := by decide +kernel

private theorem box10544_14_gram25_run : box10544_14_gram24_left.bind (run row10544Orientation.signs 1 0x9487) = box10544_14_gram25_run0 :=
  box10544_14_gram25_run0_eq

def box10544_14_gram25 : Tree 12 := .close 1 0x9487
private theorem box10544_14_gram25_checked : box10544_14_gram25.checkToFrom row10544Orientation.signs (fun _ => false) box10544_14_gram24_left = true :=
  Tree.checkToFrom_close_eq box10544_14_gram25_run (by decide +kernel)

private def box10544_14_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_14_gram24_right.bind (run row10544Orientation.signs 14 0xb07375b8b3a885b742b6ba6575b8649885b786a765a7a687b3878794))).map Grid.toRows)
private def box10544_14_gram26_run0 : Option (Grid 12) := box10544_14_gram26_run0Rows.map Grid.ofRows
private theorem box10544_14_gram26_run0_eq : (box10544_14_gram24_right.bind (run row10544Orientation.signs 14 0xb07375b8b3a885b742b6ba6575b8649885b786a765a7a687b3878794)) = box10544_14_gram26_run0 := by decide +kernel

private theorem box10544_14_gram26_run : box10544_14_gram24_right.bind (run row10544Orientation.signs 14 0xb07375b8b3a885b742b6ba6575b8649885b786a765a7a687b3878794) = box10544_14_gram26_run0 :=
  box10544_14_gram26_run0_eq

private def box10544_14_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_14_gram26_run0 0 0 4 7 (-55525768997335) false).map Grid.toRows)
private def box10544_14_gram26_left : Option (Grid 12) := box10544_14_gram26_leftRows.map Grid.ofRows
private theorem box10544_14_gram26_left_eq : splitChild? row10544Orientation.signs box10544_14_gram26_run0 0 0 4 7 (-55525768997335) false = box10544_14_gram26_left := by decide +kernel

private def box10544_14_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_14_gram26_run0 0 0 4 7 (-55525768997335) true).map Grid.toRows)
private def box10544_14_gram26_right : Option (Grid 12) := box10544_14_gram26_rightRows.map Grid.ofRows
private theorem box10544_14_gram26_right_eq : splitChild? row10544Orientation.signs box10544_14_gram26_run0 0 0 4 7 (-55525768997335) true = box10544_14_gram26_right := by decide +kernel

private def box10544_14_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_14_gram26_left.bind (run row10544Orientation.signs 32 0x806440b3b042427172614231403142a0613021304310321043b921b963b8b4986498b6a74296b986a286a086a6b58694809460846174b1938273b943b06290629271a04140312130321043b96498a1b7b6a72197b986a6b5ba65b265726561b461a486946084b1837183b943927175b8649885b7b6a765a7ba87a6876487b3877265879497848674b1748174))).map Grid.toRows)
private def box10544_14_gram27_run0 : Option (Grid 12) := box10544_14_gram27_run0Rows.map Grid.ofRows
private theorem box10544_14_gram27_run0_eq : (box10544_14_gram26_left.bind (run row10544Orientation.signs 32 0x806440b3b042427172614231403142a0613021304310321043b921b963b8b4986498b6a74296b986a286a086a6b58694809460846174b1938273b943b06290629271a04140312130321043b96498a1b7b6a72197b986a6b5ba65b265726561b461a486946084b1837183b943927175b8649885b7b6a765a7ba87a6876487b3877265879497848674b1748174)) = box10544_14_gram27_run0 := by decide +kernel

private def box10544_14_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_14_gram27_run0.bind (run row10544Orientation.signs 32 0x806440b3b042427172614231403142a0613021304310321043b921b963b8b4986498b6a74296b986a286a086a6b58694809460846174b1938273b943b06290629271a04140312130321043b9))).map Grid.toRows)
private def box10544_14_gram27_run32 : Option (Grid 12) := box10544_14_gram27_run32Rows.map Grid.ofRows
private theorem box10544_14_gram27_run32_eq : (box10544_14_gram27_run0.bind (run row10544Orientation.signs 32 0x806440b3b042427172614231403142a0613021304310321043b921b963b8b4986498b6a74296b986a286a086a6b58694809460846174b1938273b943b06290629271a04140312130321043b9)) = box10544_14_gram27_run32 := by decide +kernel

private def box10544_14_gram27_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_14_gram27_run32.bind (run row10544Orientation.signs 6 0x806440b3b042427172614231))).map Grid.toRows)
private def box10544_14_gram27_run64 : Option (Grid 12) := box10544_14_gram27_run64Rows.map Grid.ofRows
private theorem box10544_14_gram27_run64_eq : (box10544_14_gram27_run32.bind (run row10544Orientation.signs 6 0x806440b3b042427172614231)) = box10544_14_gram27_run64 := by decide +kernel

private theorem box10544_14_gram27_run : box10544_14_gram26_left.bind (run row10544Orientation.signs 70 0x806440b3b042427172614231403142a0613021304310321043b921b963b8b4986498b6a74296b986a286a086a6b58694809460846174b1938273b943b06290629271a04140312130321043b96498a1b7b6a72197b986a6b5ba65b265726561b461a486946084b1837183b943927175b8649885b7b6a765a7ba87a6876487b3877265879497848674b1748174) = box10544_14_gram27_run64 :=
  run_from_eq row10544Orientation.signs 32 38 0x806440b3b042427172614231403142a0613021304310321043b921b963b8b4986498b6a74296b986a286a086a6b58694809460846174b1938273b943b06290629271a04140312130321043b96498a1b7b6a72197b986a6b5ba65b265726561b461a486946084b1837183b943927175b8649885b7b6a765a7ba87a6876487b3877265879497848674b1748174 box10544_14_gram27_run0_eq (run_from_eq row10544Orientation.signs 32 6 0x806440b3b042427172614231403142a0613021304310321043b921b963b8b4986498b6a74296b986a286a086a6b58694809460846174b1938273b943b06290629271a04140312130321043b9 box10544_14_gram27_run32_eq (box10544_14_gram27_run64_eq))

def box10544_14_gram27 : Tree 12 := .close 70 0x806440b3b042427172614231403142a0613021304310321043b921b963b8b4986498b6a74296b986a286a086a6b58694809460846174b1938273b943b06290629271a04140312130321043b96498a1b7b6a72197b986a6b5ba65b265726561b461a486946084b1837183b943927175b8649885b7b6a765a7ba87a6876487b3877265879497848674b1748174
private theorem box10544_14_gram27_checked : box10544_14_gram27.checkToFrom row10544Orientation.signs (fun _ => false) box10544_14_gram26_left = true :=
  Tree.checkToFrom_close_eq box10544_14_gram27_run (by decide +kernel)

private def box10544_14_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_14_gram26_right.bind (run row10544Orientation.signs 32 0x3041438040988073906270919271903140312130431072a8917471838273814390624391927140313240213072a842a742b660849174709371838273814343919031324072a86498b6a786a742a742b6a6b5726591748273324075b885b7b6a765a742a7a687a6b5726587949784ba74))).map Grid.toRows)
private def box10544_14_gram28_run0 : Option (Grid 12) := box10544_14_gram28_run0Rows.map Grid.ofRows
private theorem box10544_14_gram28_run0_eq : (box10544_14_gram26_right.bind (run row10544Orientation.signs 32 0x3041438040988073906270919271903140312130431072a8917471838273814390624391927140313240213072a842a742b660849174709371838273814343919031324072a86498b6a786a742a742b6a6b5726591748273324075b885b7b6a765a742a7a687a6b5726587949784ba74)) = box10544_14_gram28_run0 := by decide +kernel

private def box10544_14_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_14_gram28_run0.bind (run row10544Orientation.signs 24 0x3041438040988073906270919271903140312130431072a8917471838273814390624391927140313240213072a842a7))).map Grid.toRows)
private def box10544_14_gram28_run32 : Option (Grid 12) := box10544_14_gram28_run32Rows.map Grid.ofRows
private theorem box10544_14_gram28_run32_eq : (box10544_14_gram28_run0.bind (run row10544Orientation.signs 24 0x3041438040988073906270919271903140312130431072a8917471838273814390624391927140313240213072a842a7)) = box10544_14_gram28_run32 := by decide +kernel

private theorem box10544_14_gram28_run : box10544_14_gram26_right.bind (run row10544Orientation.signs 56 0x3041438040988073906270919271903140312130431072a8917471838273814390624391927140313240213072a842a742b660849174709371838273814343919031324072a86498b6a786a742a742b6a6b5726591748273324075b885b7b6a765a742a7a687a6b5726587949784ba74) = box10544_14_gram28_run32 :=
  run_from_eq row10544Orientation.signs 32 24 0x3041438040988073906270919271903140312130431072a8917471838273814390624391927140313240213072a842a742b660849174709371838273814343919031324072a86498b6a786a742a742b6a6b5726591748273324075b885b7b6a765a742a7a687a6b5726587949784ba74 box10544_14_gram28_run0_eq (box10544_14_gram28_run32_eq)

def box10544_14_gram28 : Tree 12 := .close 56 0x3041438040988073906270919271903140312130431072a8917471838273814390624391927140313240213072a842a742b660849174709371838273814343919031324072a86498b6a786a742a742b6a6b5726591748273324075b885b7b6a765a742a7a687a6b5726587949784ba74
private theorem box10544_14_gram28_checked : box10544_14_gram28.checkToFrom row10544Orientation.signs (fun _ => false) box10544_14_gram26_right = true :=
  Tree.checkToFrom_close_eq box10544_14_gram28_run (by decide +kernel)

def box10544_14_gram26 : Tree 12 := .split 14 0xb07375b8b3a885b742b6ba6575b8649885b786a765a7a687b3878794 4 7 (-55525768997335) box10544_14_gram27 box10544_14_gram28
private theorem box10544_14_gram26_checked : box10544_14_gram26.checkToFrom row10544Orientation.signs (fun _ => false) box10544_14_gram24_right = true :=
  Tree.checkToFrom_split_eq box10544_14_gram26_run box10544_14_gram26_left_eq box10544_14_gram26_right_eq box10544_14_gram27_checked box10544_14_gram28_checked

def box10544_14_gram24 : Tree 12 := .split 13 0x71838143431040314310879440317480431075a8648740314310 4 7 (-82273175735959) box10544_14_gram25 box10544_14_gram26
private theorem box10544_14_gram24_checked : box10544_14_gram24.checkToFrom row10544Orientation.signs (fun _ => false) box10544_14_gram0_right = true :=
  Tree.checkToFrom_split_eq box10544_14_gram24_run box10544_14_gram24_left_eq box10544_14_gram24_right_eq box10544_14_gram25_checked box10544_14_gram26_checked

def box10544_14_gram0 : Tree 12 := .split 20 0x2130321021303210b265403121304310321040312130321085b682b6a083908365b2439121303210 7 8 (113930639774156) box10544_14_gram1 box10544_14_gram24
private theorem box10544_14_gram0_checked : box10544_14_gram0.checkToFrom row10544Orientation.signs (fun _ => false) box10544_14_start = true :=
  Tree.checkToFrom_split_eq box10544_14_gram0_run box10544_14_gram0_left_eq box10544_14_gram0_right_eq box10544_14_gram1_checked box10544_14_gram24_checked

def box10544_14 : CoherenceTree 12 := .box box10544_14_gram0

theorem box10544_14_checked : box10544_14.withAngles row10544Pattern row10544Orientation.signs row10544Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row10544Pattern) (s := row10544Orientation.signs) (cuts := row10544Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box10544_14_gram0)
    box10544_14_start_eq box10544_14_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
