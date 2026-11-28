module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part57.Row16955Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part57.Row16955Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 16955 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box16955_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row16955Pattern row16955Cuts (205265626766245, 205635062673177)))).map Grid.toRows)
private def box16955_3_start : Option (Grid 12) := box16955_3_startRows.map Grid.ofRows
private theorem box16955_3_start_eq : (some (angleStart row16955Pattern row16955Cuts (205265626766245, 205635062673177))) = box16955_3_start := by decide +kernel

private def box16955_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16955_3_start.bind (run row16955Orientation.signs 4 0x40212140a8b66542))).map Grid.toRows)
private def box16955_3_gram0_run0 : Option (Grid 12) := box16955_3_gram0_run0Rows.map Grid.ofRows
private theorem box16955_3_gram0_run0_eq : (box16955_3_start.bind (run row16955Orientation.signs 4 0x40212140a8b66542)) = box16955_3_gram0_run0 := by decide +kernel

private theorem box16955_3_gram0_run : box16955_3_start.bind (run row16955Orientation.signs 4 0x40212140a8b66542) = box16955_3_gram0_run0 :=
  box16955_3_gram0_run0_eq

private def box16955_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row16955Orientation.signs box16955_3_gram0_run0 0 0 0 4 (67433158844433) false).map Grid.toRows)
private def box16955_3_gram0_left : Option (Grid 12) := box16955_3_gram0_leftRows.map Grid.ofRows
private theorem box16955_3_gram0_left_eq : splitChild? row16955Orientation.signs box16955_3_gram0_run0 0 0 0 4 (67433158844433) false = box16955_3_gram0_left := by decide +kernel

private def box16955_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row16955Orientation.signs box16955_3_gram0_run0 0 0 0 4 (67433158844433) true).map Grid.toRows)
private def box16955_3_gram0_right : Option (Grid 12) := box16955_3_gram0_rightRows.map Grid.ofRows
private theorem box16955_3_gram0_right_eq : splitChild? row16955Orientation.signs box16955_3_gram0_run0 0 0 0 4 (67433158844433) true = box16955_3_gram0_right := by decide +kernel

private def box16955_3_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16955_3_gram0_left.bind (run row16955Orientation.signs 4 0xa186706461422140))).map Grid.toRows)
private def box16955_3_gram1_run0 : Option (Grid 12) := box16955_3_gram1_run0Rows.map Grid.ofRows
private theorem box16955_3_gram1_run0_eq : (box16955_3_gram0_left.bind (run row16955Orientation.signs 4 0xa186706461422140)) = box16955_3_gram1_run0 := by decide +kernel

private theorem box16955_3_gram1_run : box16955_3_gram0_left.bind (run row16955Orientation.signs 4 0xa186706461422140) = box16955_3_gram1_run0 :=
  box16955_3_gram1_run0_eq

private def box16955_3_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row16955Orientation.signs box16955_3_gram1_run0 0 0 0 4 (42669049386171) false).map Grid.toRows)
private def box16955_3_gram1_left : Option (Grid 12) := box16955_3_gram1_leftRows.map Grid.ofRows
private theorem box16955_3_gram1_left_eq : splitChild? row16955Orientation.signs box16955_3_gram1_run0 0 0 0 4 (42669049386171) false = box16955_3_gram1_left := by decide +kernel

private def box16955_3_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row16955Orientation.signs box16955_3_gram1_run0 0 0 0 4 (42669049386171) true).map Grid.toRows)
private def box16955_3_gram1_right : Option (Grid 12) := box16955_3_gram1_rightRows.map Grid.ofRows
private theorem box16955_3_gram1_right_eq : splitChild? row16955Orientation.signs box16955_3_gram1_run0 0 0 0 4 (42669049386171) true = box16955_3_gram1_right := by decide +kernel

private def box16955_3_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16955_3_gram1_left.bind (run row16955Orientation.signs 11 0xa0869043946080a660727042a0414321324021404310))).map Grid.toRows)
private def box16955_3_gram2_run0 : Option (Grid 12) := box16955_3_gram2_run0Rows.map Grid.ofRows
private theorem box16955_3_gram2_run0_eq : (box16955_3_gram1_left.bind (run row16955Orientation.signs 11 0xa0869043946080a660727042a0414321324021404310)) = box16955_3_gram2_run0 := by decide +kernel

private theorem box16955_3_gram2_run : box16955_3_gram1_left.bind (run row16955Orientation.signs 11 0xa0869043946080a660727042a0414321324021404310) = box16955_3_gram2_run0 :=
  box16955_3_gram2_run0_eq

private def box16955_3_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row16955Orientation.signs box16955_3_gram2_run0 0 0 0 4 (30286994657040) false).map Grid.toRows)
private def box16955_3_gram2_left : Option (Grid 12) := box16955_3_gram2_leftRows.map Grid.ofRows
private theorem box16955_3_gram2_left_eq : splitChild? row16955Orientation.signs box16955_3_gram2_run0 0 0 0 4 (30286994657040) false = box16955_3_gram2_left := by decide +kernel

private def box16955_3_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row16955Orientation.signs box16955_3_gram2_run0 0 0 0 4 (30286994657040) true).map Grid.toRows)
private def box16955_3_gram2_right : Option (Grid 12) := box16955_3_gram2_rightRows.map Grid.ofRows
private theorem box16955_3_gram2_right_eq : splitChild? row16955Orientation.signs box16955_3_gram2_run0 0 0 0 4 (30286994657040) true = box16955_3_gram2_right := by decide +kernel

private def box16955_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16955_3_gram2_left.bind (run row16955Orientation.signs 5 0x42a55432a24032404310))).map Grid.toRows)
private def box16955_3_gram3_run0 : Option (Grid 12) := box16955_3_gram3_run0Rows.map Grid.ofRows
private theorem box16955_3_gram3_run0_eq : (box16955_3_gram2_left.bind (run row16955Orientation.signs 5 0x42a55432a24032404310)) = box16955_3_gram3_run0 := by decide +kernel

private theorem box16955_3_gram3_run : box16955_3_gram2_left.bind (run row16955Orientation.signs 5 0x42a55432a24032404310) = box16955_3_gram3_run0 :=
  box16955_3_gram3_run0_eq

def box16955_3_gram3 : Tree 12 := .close 5 0x42a55432a24032404310
private theorem box16955_3_gram3_checked : box16955_3_gram3.checkToFrom row16955Orientation.signs (fun _ => false) box16955_3_gram2_left = true :=
  Tree.checkToFrom_close_eq box16955_3_gram3_run (by decide +kernel)

private def box16955_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16955_3_gram2_right.bind (run row16955Orientation.signs 10 0x40a550a4509454a35432a3419460a34032404310))).map Grid.toRows)
private def box16955_3_gram4_run0 : Option (Grid 12) := box16955_3_gram4_run0Rows.map Grid.ofRows
private theorem box16955_3_gram4_run0_eq : (box16955_3_gram2_right.bind (run row16955Orientation.signs 10 0x40a550a4509454a35432a3419460a34032404310)) = box16955_3_gram4_run0 := by decide +kernel

private theorem box16955_3_gram4_run : box16955_3_gram2_right.bind (run row16955Orientation.signs 10 0x40a550a4509454a35432a3419460a34032404310) = box16955_3_gram4_run0 :=
  box16955_3_gram4_run0_eq

def box16955_3_gram4 : Tree 12 := .close 10 0x40a550a4509454a35432a3419460a34032404310
private theorem box16955_3_gram4_checked : box16955_3_gram4.checkToFrom row16955Orientation.signs (fun _ => false) box16955_3_gram2_right = true :=
  Tree.checkToFrom_close_eq box16955_3_gram4_run (by decide +kernel)

def box16955_3_gram2 : Tree 12 := .split 11 0xa0869043946080a660727042a0414321324021404310 0 4 (30286994657040) box16955_3_gram3 box16955_3_gram4
private theorem box16955_3_gram2_checked : box16955_3_gram2.checkToFrom row16955Orientation.signs (fun _ => false) box16955_3_gram1_left = true :=
  Tree.checkToFrom_split_eq box16955_3_gram2_run box16955_3_gram2_left_eq box16955_3_gram2_right_eq box16955_3_gram3_checked box16955_3_gram4_checked

private def box16955_3_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16955_3_gram1_right.bind (run row16955Orientation.signs 6 0x42a55432a241324021404310))).map Grid.toRows)
private def box16955_3_gram5_run0 : Option (Grid 12) := box16955_3_gram5_run0Rows.map Grid.ofRows
private theorem box16955_3_gram5_run0_eq : (box16955_3_gram1_right.bind (run row16955Orientation.signs 6 0x42a55432a241324021404310)) = box16955_3_gram5_run0 := by decide +kernel

private theorem box16955_3_gram5_run : box16955_3_gram1_right.bind (run row16955Orientation.signs 6 0x42a55432a241324021404310) = box16955_3_gram5_run0 :=
  box16955_3_gram5_run0_eq

def box16955_3_gram5 : Tree 12 := .close 6 0x42a55432a241324021404310
private theorem box16955_3_gram5_checked : box16955_3_gram5.checkToFrom row16955Orientation.signs (fun _ => false) box16955_3_gram1_right = true :=
  Tree.checkToFrom_close_eq box16955_3_gram5_run (by decide +kernel)

def box16955_3_gram1 : Tree 12 := .split 4 0xa186706461422140 0 4 (42669049386171) box16955_3_gram2 box16955_3_gram5
private theorem box16955_3_gram1_checked : box16955_3_gram1.checkToFrom row16955Orientation.signs (fun _ => false) box16955_3_gram0_left = true :=
  Tree.checkToFrom_split_eq box16955_3_gram1_run box16955_3_gram1_left_eq box16955_3_gram1_right_eq box16955_3_gram2_checked box16955_3_gram5_checked

private def box16955_3_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16955_3_gram0_right.bind (run row16955Orientation.signs 32 0xb2a5b1a451a47164a254b493b560b460431054975197b2a6b0a65096a286b086504380726142827197609140214054977164607261427042402165902140b0a680a6a04140212140b096a1867064945391438572617261426042504282714021946021404310))).map Grid.toRows)
private def box16955_3_gram6_run0 : Option (Grid 12) := box16955_3_gram6_run0Rows.map Grid.ofRows
private theorem box16955_3_gram6_run0_eq : (box16955_3_gram0_right.bind (run row16955Orientation.signs 32 0xb2a5b1a451a47164a254b493b560b460431054975197b2a6b0a65096a286b086504380726142827197609140214054977164607261427042402165902140b0a680a6a04140212140b096a1867064945391438572617261426042504282714021946021404310)) = box16955_3_gram6_run0 := by decide +kernel

private def box16955_3_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16955_3_gram6_run0.bind (run row16955Orientation.signs 19 0xb2a5b1a451a47164a254b493b560b460431054975197b2a6b0a65096a286b086504380726142))).map Grid.toRows)
private def box16955_3_gram6_run32 : Option (Grid 12) := box16955_3_gram6_run32Rows.map Grid.ofRows
private theorem box16955_3_gram6_run32_eq : (box16955_3_gram6_run0.bind (run row16955Orientation.signs 19 0xb2a5b1a451a47164a254b493b560b460431054975197b2a6b0a65096a286b086504380726142)) = box16955_3_gram6_run32 := by decide +kernel

private theorem box16955_3_gram6_run : box16955_3_gram0_right.bind (run row16955Orientation.signs 51 0xb2a5b1a451a47164a254b493b560b460431054975197b2a6b0a65096a286b086504380726142827197609140214054977164607261427042402165902140b0a680a6a04140212140b096a1867064945391438572617261426042504282714021946021404310) = box16955_3_gram6_run32 :=
  run_from_eq row16955Orientation.signs 32 19 0xb2a5b1a451a47164a254b493b560b460431054975197b2a6b0a65096a286b086504380726142827197609140214054977164607261427042402165902140b0a680a6a04140212140b096a1867064945391438572617261426042504282714021946021404310 box16955_3_gram6_run0_eq (box16955_3_gram6_run32_eq)

private def box16955_3_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row16955Orientation.signs box16955_3_gram6_run32 0 0 0 4 (86526420536488) false).map Grid.toRows)
private def box16955_3_gram6_left : Option (Grid 12) := box16955_3_gram6_leftRows.map Grid.ofRows
private theorem box16955_3_gram6_left_eq : splitChild? row16955Orientation.signs box16955_3_gram6_run32 0 0 0 4 (86526420536488) false = box16955_3_gram6_left := by decide +kernel

private def box16955_3_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row16955Orientation.signs box16955_3_gram6_run32 0 0 0 4 (86526420536488) true).map Grid.toRows)
private def box16955_3_gram6_right : Option (Grid 12) := box16955_3_gram6_rightRows.map Grid.ofRows
private theorem box16955_3_gram6_right_eq : splitChild? row16955Orientation.signs box16955_3_gram6_run32 0 0 0 4 (86526420536488) true = box16955_3_gram6_right := by decide +kernel

private def box16955_3_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16955_3_gram6_left.bind (run row16955Orientation.signs 10 0x738585a473428432543282718521324021404310))).map Grid.toRows)
private def box16955_3_gram7_run0 : Option (Grid 12) := box16955_3_gram7_run0Rows.map Grid.ofRows
private theorem box16955_3_gram7_run0_eq : (box16955_3_gram6_left.bind (run row16955Orientation.signs 10 0x738585a473428432543282718521324021404310)) = box16955_3_gram7_run0 := by decide +kernel

private theorem box16955_3_gram7_run : box16955_3_gram6_left.bind (run row16955Orientation.signs 10 0x738585a473428432543282718521324021404310) = box16955_3_gram7_run0 :=
  box16955_3_gram7_run0_eq

def box16955_3_gram7 : Tree 12 := .close 10 0x738585a473428432543282718521324021404310
private theorem box16955_3_gram7_checked : box16955_3_gram7.checkToFrom row16955Orientation.signs (fun _ => false) box16955_3_gram6_left = true :=
  Tree.checkToFrom_close_eq box16955_3_gram7_run (by decide +kernel)

private def box16955_3_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16955_3_gram6_right.bind (run row16955Orientation.signs 13 0xb286b2a5a2545493b56386b2b682b28182719460634021404310))).map Grid.toRows)
private def box16955_3_gram8_run0 : Option (Grid 12) := box16955_3_gram8_run0Rows.map Grid.ofRows
private theorem box16955_3_gram8_run0_eq : (box16955_3_gram6_right.bind (run row16955Orientation.signs 13 0xb286b2a5a2545493b56386b2b682b28182719460634021404310)) = box16955_3_gram8_run0 := by decide +kernel

private theorem box16955_3_gram8_run : box16955_3_gram6_right.bind (run row16955Orientation.signs 13 0xb286b2a5a2545493b56386b2b682b28182719460634021404310) = box16955_3_gram8_run0 :=
  box16955_3_gram8_run0_eq

def box16955_3_gram8 : Tree 12 := .close 13 0xb286b2a5a2545493b56386b2b682b28182719460634021404310
private theorem box16955_3_gram8_checked : box16955_3_gram8.checkToFrom row16955Orientation.signs (fun _ => false) box16955_3_gram6_right = true :=
  Tree.checkToFrom_close_eq box16955_3_gram8_run (by decide +kernel)

def box16955_3_gram6 : Tree 12 := .split 51 0xb2a5b1a451a47164a254b493b560b460431054975197b2a6b0a65096a286b086504380726142827197609140214054977164607261427042402165902140b0a680a6a04140212140b096a1867064945391438572617261426042504282714021946021404310 0 4 (86526420536488) box16955_3_gram7 box16955_3_gram8
private theorem box16955_3_gram6_checked : box16955_3_gram6.checkToFrom row16955Orientation.signs (fun _ => false) box16955_3_gram0_right = true :=
  Tree.checkToFrom_split_eq box16955_3_gram6_run box16955_3_gram6_left_eq box16955_3_gram6_right_eq box16955_3_gram7_checked box16955_3_gram8_checked

def box16955_3_gram0 : Tree 12 := .split 4 0x40212140a8b66542 0 4 (67433158844433) box16955_3_gram1 box16955_3_gram6
private theorem box16955_3_gram0_checked : box16955_3_gram0.checkToFrom row16955Orientation.signs (fun _ => false) box16955_3_start = true :=
  Tree.checkToFrom_split_eq box16955_3_gram0_run box16955_3_gram0_left_eq box16955_3_gram0_right_eq box16955_3_gram1_checked box16955_3_gram6_checked

def box16955_3 : CoherenceTree 12 := .box box16955_3_gram0

theorem box16955_3_checked : box16955_3.withAngles row16955Pattern row16955Orientation.signs row16955Cuts
    (fun _ _ => false) (205265626766245, 205635062673177) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row16955Pattern) (s := row16955Orientation.signs) (cuts := row16955Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 205635062673177)) (t := box16955_3_gram0)
    box16955_3_start_eq box16955_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
