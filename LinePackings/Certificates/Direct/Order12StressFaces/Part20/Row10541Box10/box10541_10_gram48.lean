module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10541Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10541Box10.Bounds

/-! # Gram checks for row 10541 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box10541_10_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_10_gram0_right.bind (run row10541Orientation.signs 1 0x6073))).map Grid.toRows)
private def box10541_10_gram48_run0 : Option (Grid 12) := box10541_10_gram48_run0Rows.map Grid.ofRows
private theorem box10541_10_gram48_run0_eq : (box10541_10_gram0_right.bind (run row10541Orientation.signs 1 0x6073)) = box10541_10_gram48_run0 := by decide +kernel

private theorem box10541_10_gram48_run : box10541_10_gram0_right.bind (run row10541Orientation.signs 1 0x6073) = box10541_10_gram48_run0 :=
  box10541_10_gram48_run0_eq

private def box10541_10_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_10_gram48_run0 0 0 4 6 (-116128698489512) false).map Grid.toRows)
private def box10541_10_gram48_left : Option (Grid 12) := box10541_10_gram48_leftRows.map Grid.ofRows
private theorem box10541_10_gram48_left_eq : splitChild? row10541Orientation.signs box10541_10_gram48_run0 0 0 4 6 (-116128698489512) false = box10541_10_gram48_left := by decide +kernel

private def box10541_10_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_10_gram48_run0 0 0 4 6 (-116128698489512) true).map Grid.toRows)
private def box10541_10_gram48_right : Option (Grid 12) := box10541_10_gram48_rightRows.map Grid.ofRows
private theorem box10541_10_gram48_right_eq : splitChild? row10541Orientation.signs box10541_10_gram48_run0 0 0 4 6 (-116128698489512) true = box10541_10_gram48_right := by decide +kernel

private def box10541_10_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_10_gram48_left.bind (run row10541Orientation.signs 1 0x4380))).map Grid.toRows)
private def box10541_10_gram49_run0 : Option (Grid 12) := box10541_10_gram49_run0Rows.map Grid.ofRows
private theorem box10541_10_gram49_run0_eq : (box10541_10_gram48_left.bind (run row10541Orientation.signs 1 0x4380)) = box10541_10_gram49_run0 := by decide +kernel

private theorem box10541_10_gram49_run : box10541_10_gram48_left.bind (run row10541Orientation.signs 1 0x4380) = box10541_10_gram49_run0 :=
  box10541_10_gram49_run0_eq

private def box10541_10_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_10_gram49_run0 0 0 3 4 (96372394937487) false).map Grid.toRows)
private def box10541_10_gram49_left : Option (Grid 12) := box10541_10_gram49_leftRows.map Grid.ofRows
private theorem box10541_10_gram49_left_eq : splitChild? row10541Orientation.signs box10541_10_gram49_run0 0 0 3 4 (96372394937487) false = box10541_10_gram49_left := by decide +kernel

private def box10541_10_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_10_gram49_run0 0 0 3 4 (96372394937487) true).map Grid.toRows)
private def box10541_10_gram49_right : Option (Grid 12) := box10541_10_gram49_rightRows.map Grid.ofRows
private theorem box10541_10_gram49_right_eq : splitChild? row10541Orientation.signs box10541_10_gram49_run0 0 0 3 4 (96372394937487) true = box10541_10_gram49_right := by decide +kernel

private def box10541_10_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_10_gram49_left.bind (run row10541Orientation.signs 7 0x4380403143804031438090414031))).map Grid.toRows)
private def box10541_10_gram50_run0 : Option (Grid 12) := box10541_10_gram50_run0Rows.map Grid.ofRows
private theorem box10541_10_gram50_run0_eq : (box10541_10_gram49_left.bind (run row10541Orientation.signs 7 0x4380403143804031438090414031)) = box10541_10_gram50_run0 := by decide +kernel

private theorem box10541_10_gram50_run : box10541_10_gram49_left.bind (run row10541Orientation.signs 7 0x4380403143804031438090414031) = box10541_10_gram50_run0 :=
  box10541_10_gram50_run0_eq

private def box10541_10_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_10_gram50_run0 0 0 3 6 (161990188302143) false).map Grid.toRows)
private def box10541_10_gram50_left : Option (Grid 12) := box10541_10_gram50_leftRows.map Grid.ofRows
private theorem box10541_10_gram50_left_eq : splitChild? row10541Orientation.signs box10541_10_gram50_run0 0 0 3 6 (161990188302143) false = box10541_10_gram50_left := by decide +kernel

private def box10541_10_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_10_gram50_run0 0 0 3 6 (161990188302143) true).map Grid.toRows)
private def box10541_10_gram50_right : Option (Grid 12) := box10541_10_gram50_rightRows.map Grid.ofRows
private theorem box10541_10_gram50_right_eq : splitChild? row10541Orientation.signs box10541_10_gram50_run0 0 0 3 6 (161990188302143) true = box10541_10_gram50_right := by decide +kernel

private def box10541_10_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_10_gram50_left.bind (run row10541Orientation.signs 2 0x60737063))).map Grid.toRows)
private def box10541_10_gram51_run0 : Option (Grid 12) := box10541_10_gram51_run0Rows.map Grid.ofRows
private theorem box10541_10_gram51_run0_eq : (box10541_10_gram50_left.bind (run row10541Orientation.signs 2 0x60737063)) = box10541_10_gram51_run0 := by decide +kernel

private theorem box10541_10_gram51_run : box10541_10_gram50_left.bind (run row10541Orientation.signs 2 0x60737063) = box10541_10_gram51_run0 :=
  box10541_10_gram51_run0_eq

private def box10541_10_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_10_gram51_run0 0 0 4 6 (-161990188302143) false).map Grid.toRows)
private def box10541_10_gram51_left : Option (Grid 12) := box10541_10_gram51_leftRows.map Grid.ofRows
private theorem box10541_10_gram51_left_eq : splitChild? row10541Orientation.signs box10541_10_gram51_run0 0 0 4 6 (-161990188302143) false = box10541_10_gram51_left := by decide +kernel

private def box10541_10_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_10_gram51_run0 0 0 4 6 (-161990188302143) true).map Grid.toRows)
private def box10541_10_gram51_right : Option (Grid 12) := box10541_10_gram51_rightRows.map Grid.ofRows
private theorem box10541_10_gram51_right_eq : splitChild? row10541Orientation.signs box10541_10_gram51_run0 0 0 4 6 (-161990188302143) true = box10541_10_gram51_right := by decide +kernel

private def box10541_10_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_10_gram51_left.bind (run row10541Orientation.signs 5 0x98a4a9647496a6946194))).map Grid.toRows)
private def box10541_10_gram52_run0 : Option (Grid 12) := box10541_10_gram52_run0Rows.map Grid.ofRows
private theorem box10541_10_gram52_run0_eq : (box10541_10_gram51_left.bind (run row10541Orientation.signs 5 0x98a4a9647496a6946194)) = box10541_10_gram52_run0 := by decide +kernel

private theorem box10541_10_gram52_run : box10541_10_gram51_left.bind (run row10541Orientation.signs 5 0x98a4a9647496a6946194) = box10541_10_gram52_run0 :=
  box10541_10_gram52_run0_eq

private def box10541_10_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_10_gram52_run0 0 0 3 4 (72986263602207) false).map Grid.toRows)
private def box10541_10_gram52_left : Option (Grid 12) := box10541_10_gram52_leftRows.map Grid.ofRows
private theorem box10541_10_gram52_left_eq : splitChild? row10541Orientation.signs box10541_10_gram52_run0 0 0 3 4 (72986263602207) false = box10541_10_gram52_left := by decide +kernel

private def box10541_10_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_10_gram52_run0 0 0 3 4 (72986263602207) true).map Grid.toRows)
private def box10541_10_gram52_right : Option (Grid 12) := box10541_10_gram52_rightRows.map Grid.ofRows
private theorem box10541_10_gram52_right_eq : splitChild? row10541Orientation.signs box10541_10_gram52_run0 0 0 3 4 (72986263602207) true = box10541_10_gram52_right := by decide +kernel

private def box10541_10_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_10_gram52_left.bind (run row10541Orientation.signs 6 0x804343809084408380439341))).map Grid.toRows)
private def box10541_10_gram53_run0 : Option (Grid 12) := box10541_10_gram53_run0Rows.map Grid.ofRows
private theorem box10541_10_gram53_run0_eq : (box10541_10_gram52_left.bind (run row10541Orientation.signs 6 0x804343809084408380439341)) = box10541_10_gram53_run0 := by decide +kernel

private theorem box10541_10_gram53_run : box10541_10_gram52_left.bind (run row10541Orientation.signs 6 0x804343809084408380439341) = box10541_10_gram53_run0 :=
  box10541_10_gram53_run0_eq

private def box10541_10_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_10_gram53_run0 0 0 3 6 (139059443395827) false).map Grid.toRows)
private def box10541_10_gram53_left : Option (Grid 12) := box10541_10_gram53_leftRows.map Grid.ofRows
private theorem box10541_10_gram53_left_eq : splitChild? row10541Orientation.signs box10541_10_gram53_run0 0 0 3 6 (139059443395827) false = box10541_10_gram53_left := by decide +kernel

private def box10541_10_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_10_gram53_run0 0 0 3 6 (139059443395827) true).map Grid.toRows)
private def box10541_10_gram53_right : Option (Grid 12) := box10541_10_gram53_rightRows.map Grid.ofRows
private theorem box10541_10_gram53_right_eq : splitChild? row10541Orientation.signs box10541_10_gram53_run0 0 0 3 6 (139059443395827) true = box10541_10_gram53_right := by decide +kernel

private def box10541_10_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_10_gram53_left.bind (run row10541Orientation.signs 29 0x31909340904393629062603292719764726374323240213042967263426392712170324042967263426392713210976421707430726370634380))).map Grid.toRows)
private def box10541_10_gram54_run0 : Option (Grid 12) := box10541_10_gram54_run0Rows.map Grid.ofRows
private theorem box10541_10_gram54_run0_eq : (box10541_10_gram53_left.bind (run row10541Orientation.signs 29 0x31909340904393629062603292719764726374323240213042967263426392712170324042967263426392713210976421707430726370634380)) = box10541_10_gram54_run0 := by decide +kernel

private theorem box10541_10_gram54_run : box10541_10_gram53_left.bind (run row10541Orientation.signs 29 0x31909340904393629062603292719764726374323240213042967263426392712170324042967263426392713210976421707430726370634380) = box10541_10_gram54_run0 :=
  box10541_10_gram54_run0_eq

def box10541_10_gram54 : Tree 12 := .close 29 0x31909340904393629062603292719764726374323240213042967263426392712170324042967263426392713210976421707430726370634380
private theorem box10541_10_gram54_checked : box10541_10_gram54.checkToFrom row10541Orientation.signs (fun _ => false) box10541_10_gram53_left = true :=
  Tree.checkToFrom_close_eq box10541_10_gram54_run (by decide +kernel)

private def box10541_10_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_10_gram53_right.bind (run row10541Orientation.signs 22 0x80949062927198a07263a04390626032927143803240421042969764927121707430a964a07372637063a643))).map Grid.toRows)
private def box10541_10_gram55_run0 : Option (Grid 12) := box10541_10_gram55_run0Rows.map Grid.ofRows
private theorem box10541_10_gram55_run0_eq : (box10541_10_gram53_right.bind (run row10541Orientation.signs 22 0x80949062927198a07263a04390626032927143803240421042969764927121707430a964a07372637063a643)) = box10541_10_gram55_run0 := by decide +kernel

private theorem box10541_10_gram55_run : box10541_10_gram53_right.bind (run row10541Orientation.signs 22 0x80949062927198a07263a04390626032927143803240421042969764927121707430a964a07372637063a643) = box10541_10_gram55_run0 :=
  box10541_10_gram55_run0_eq

def box10541_10_gram55 : Tree 12 := .close 22 0x80949062927198a07263a04390626032927143803240421042969764927121707430a964a07372637063a643
private theorem box10541_10_gram55_checked : box10541_10_gram55.checkToFrom row10541Orientation.signs (fun _ => false) box10541_10_gram53_right = true :=
  Tree.checkToFrom_close_eq box10541_10_gram55_run (by decide +kernel)

def box10541_10_gram53 : Tree 12 := .split 6 0x804343809084408380439341 3 6 (139059443395827) box10541_10_gram54 box10541_10_gram55
private theorem box10541_10_gram53_checked : box10541_10_gram53.checkToFrom row10541Orientation.signs (fun _ => false) box10541_10_gram52_left = true :=
  Tree.checkToFrom_split_eq box10541_10_gram53_run box10541_10_gram53_left_eq box10541_10_gram53_right_eq box10541_10_gram54_checked box10541_10_gram55_checked

private def box10541_10_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_10_gram52_right.bind (run row10541Orientation.signs 4 0xa964a643a0434031))).map Grid.toRows)
private def box10541_10_gram56_run0 : Option (Grid 12) := box10541_10_gram56_run0Rows.map Grid.ofRows
private theorem box10541_10_gram56_run0_eq : (box10541_10_gram52_right.bind (run row10541Orientation.signs 4 0xa964a643a0434031)) = box10541_10_gram56_run0 := by decide +kernel

private theorem box10541_10_gram56_run : box10541_10_gram52_right.bind (run row10541Orientation.signs 4 0xa964a643a0434031) = box10541_10_gram56_run0 :=
  box10541_10_gram56_run0_eq

private def box10541_10_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_10_gram56_run0 0 0 3 6 (139059443395827) false).map Grid.toRows)
private def box10541_10_gram56_left : Option (Grid 12) := box10541_10_gram56_leftRows.map Grid.ofRows
private theorem box10541_10_gram56_left_eq : splitChild? row10541Orientation.signs box10541_10_gram56_run0 0 0 3 6 (139059443395827) false = box10541_10_gram56_left := by decide +kernel

private def box10541_10_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_10_gram56_run0 0 0 3 6 (139059443395827) true).map Grid.toRows)
private def box10541_10_gram56_right : Option (Grid 12) := box10541_10_gram56_rightRows.map Grid.ofRows
private theorem box10541_10_gram56_right_eq : splitChild? row10541Orientation.signs box10541_10_gram56_run0 0 0 3 6 (139059443395827) true = box10541_10_gram56_right := by decide +kernel

private def box10541_10_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_10_gram56_left.bind (run row10541Orientation.signs 2 0x74307063))).map Grid.toRows)
private def box10541_10_gram57_run0 : Option (Grid 12) := box10541_10_gram57_run0Rows.map Grid.ofRows
private theorem box10541_10_gram57_run0_eq : (box10541_10_gram56_left.bind (run row10541Orientation.signs 2 0x74307063)) = box10541_10_gram57_run0 := by decide +kernel

private theorem box10541_10_gram57_run : box10541_10_gram56_left.bind (run row10541Orientation.signs 2 0x74307063) = box10541_10_gram57_run0 :=
  box10541_10_gram57_run0_eq

private def box10541_10_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_10_gram57_run0 0 0 4 6 (-184920933208459) false).map Grid.toRows)
private def box10541_10_gram57_left : Option (Grid 12) := box10541_10_gram57_leftRows.map Grid.ofRows
private theorem box10541_10_gram57_left_eq : splitChild? row10541Orientation.signs box10541_10_gram57_run0 0 0 4 6 (-184920933208459) false = box10541_10_gram57_left := by decide +kernel

private def box10541_10_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_10_gram57_run0 0 0 4 6 (-184920933208459) true).map Grid.toRows)
private def box10541_10_gram57_right : Option (Grid 12) := box10541_10_gram57_rightRows.map Grid.ofRows
private theorem box10541_10_gram57_right_eq : splitChild? row10541Orientation.signs box10541_10_gram57_run0 0 0 4 6 (-184920933208459) true = box10541_10_gram57_right := by decide +kernel

private def box10541_10_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_10_gram57_left.bind (run row10541Orientation.signs 18 0x908490626032927198a032404296976490629271a04121707496a194a96497647263a643))).map Grid.toRows)
private def box10541_10_gram58_run0 : Option (Grid 12) := box10541_10_gram58_run0Rows.map Grid.ofRows
private theorem box10541_10_gram58_run0_eq : (box10541_10_gram57_left.bind (run row10541Orientation.signs 18 0x908490626032927198a032404296976490629271a04121707496a194a96497647263a643)) = box10541_10_gram58_run0 := by decide +kernel

private theorem box10541_10_gram58_run : box10541_10_gram57_left.bind (run row10541Orientation.signs 18 0x908490626032927198a032404296976490629271a04121707496a194a96497647263a643) = box10541_10_gram58_run0 :=
  box10541_10_gram58_run0_eq

def box10541_10_gram58 : Tree 12 := .close 18 0x908490626032927198a032404296976490629271a04121707496a194a96497647263a643
private theorem box10541_10_gram58_checked : box10541_10_gram58.checkToFrom row10541Orientation.signs (fun _ => false) box10541_10_gram57_left = true :=
  Tree.checkToFrom_close_eq box10541_10_gram58_run (by decide +kernel)

private def box10541_10_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_10_gram57_right.bind (run row10541Orientation.signs 16 0x908490629271976198a061306094908490629271a0412170a194a96497647263))).map Grid.toRows)
private def box10541_10_gram59_run0 : Option (Grid 12) := box10541_10_gram59_run0Rows.map Grid.ofRows
private theorem box10541_10_gram59_run0_eq : (box10541_10_gram57_right.bind (run row10541Orientation.signs 16 0x908490629271976198a061306094908490629271a0412170a194a96497647263)) = box10541_10_gram59_run0 := by decide +kernel

private theorem box10541_10_gram59_run : box10541_10_gram57_right.bind (run row10541Orientation.signs 16 0x908490629271976198a061306094908490629271a0412170a194a96497647263) = box10541_10_gram59_run0 :=
  box10541_10_gram59_run0_eq

def box10541_10_gram59 : Tree 12 := .close 16 0x908490629271976198a061306094908490629271a0412170a194a96497647263
private theorem box10541_10_gram59_checked : box10541_10_gram59.checkToFrom row10541Orientation.signs (fun _ => false) box10541_10_gram57_right = true :=
  Tree.checkToFrom_close_eq box10541_10_gram59_run (by decide +kernel)

def box10541_10_gram57 : Tree 12 := .split 2 0x74307063 4 6 (-184920933208459) box10541_10_gram58 box10541_10_gram59
private theorem box10541_10_gram57_checked : box10541_10_gram57.checkToFrom row10541Orientation.signs (fun _ => false) box10541_10_gram56_left = true :=
  Tree.checkToFrom_split_eq box10541_10_gram57_run box10541_10_gram57_left_eq box10541_10_gram57_right_eq box10541_10_gram58_checked box10541_10_gram59_checked

private def box10541_10_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_10_gram56_right.bind (run row10541Orientation.signs 32 0x923193212170934032404296219670969376917697644263906274326132603292719721217032409384908497647263426374a2423198a0324042104296a0739062927121707430a376607372637063a643))).map Grid.toRows)
private def box10541_10_gram60_run0 : Option (Grid 12) := box10541_10_gram60_run0Rows.map Grid.ofRows
private theorem box10541_10_gram60_run0_eq : (box10541_10_gram56_right.bind (run row10541Orientation.signs 32 0x923193212170934032404296219670969376917697644263906274326132603292719721217032409384908497647263426374a2423198a0324042104296a0739062927121707430a376607372637063a643)) = box10541_10_gram60_run0 := by decide +kernel

private def box10541_10_gram60_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_10_gram60_run0.bind (run row10541Orientation.signs 9 0x923193212170934032404296219670969376))).map Grid.toRows)
private def box10541_10_gram60_run32 : Option (Grid 12) := box10541_10_gram60_run32Rows.map Grid.ofRows
private theorem box10541_10_gram60_run32_eq : (box10541_10_gram60_run0.bind (run row10541Orientation.signs 9 0x923193212170934032404296219670969376)) = box10541_10_gram60_run32 := by decide +kernel

private theorem box10541_10_gram60_run : box10541_10_gram56_right.bind (run row10541Orientation.signs 41 0x923193212170934032404296219670969376917697644263906274326132603292719721217032409384908497647263426374a2423198a0324042104296a0739062927121707430a376607372637063a643) = box10541_10_gram60_run32 :=
  run_from_eq row10541Orientation.signs 32 9 0x923193212170934032404296219670969376917697644263906274326132603292719721217032409384908497647263426374a2423198a0324042104296a0739062927121707430a376607372637063a643 box10541_10_gram60_run0_eq (box10541_10_gram60_run32_eq)

def box10541_10_gram60 : Tree 12 := .close 41 0x923193212170934032404296219670969376917697644263906274326132603292719721217032409384908497647263426374a2423198a0324042104296a0739062927121707430a376607372637063a643
private theorem box10541_10_gram60_checked : box10541_10_gram60.checkToFrom row10541Orientation.signs (fun _ => false) box10541_10_gram56_right = true :=
  Tree.checkToFrom_close_eq box10541_10_gram60_run (by decide +kernel)

def box10541_10_gram56 : Tree 12 := .split 4 0xa964a643a0434031 3 6 (139059443395827) box10541_10_gram57 box10541_10_gram60
private theorem box10541_10_gram56_checked : box10541_10_gram56.checkToFrom row10541Orientation.signs (fun _ => false) box10541_10_gram52_right = true :=
  Tree.checkToFrom_split_eq box10541_10_gram56_run box10541_10_gram56_left_eq box10541_10_gram56_right_eq box10541_10_gram57_checked box10541_10_gram60_checked

def box10541_10_gram52 : Tree 12 := .split 5 0x98a4a9647496a6946194 3 4 (72986263602207) box10541_10_gram53 box10541_10_gram56
private theorem box10541_10_gram52_checked : box10541_10_gram52.checkToFrom row10541Orientation.signs (fun _ => false) box10541_10_gram51_left = true :=
  Tree.checkToFrom_split_eq box10541_10_gram52_run box10541_10_gram52_left_eq box10541_10_gram52_right_eq box10541_10_gram53_checked box10541_10_gram56_checked

private theorem box10541_10_gram61_run : box10541_10_gram51_right.bind (run row10541Orientation.signs 0 0x0) = box10541_10_gram51_right :=
  run_from_zero row10541Orientation.signs 0 box10541_10_gram51_right

private def box10541_10_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_10_gram51_right 0 0 3 4 (72986263602207) false).map Grid.toRows)
private def box10541_10_gram61_left : Option (Grid 12) := box10541_10_gram61_leftRows.map Grid.ofRows
private theorem box10541_10_gram61_left_eq : splitChild? row10541Orientation.signs box10541_10_gram51_right 0 0 3 4 (72986263602207) false = box10541_10_gram61_left := by decide +kernel

private def box10541_10_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_10_gram51_right 0 0 3 4 (72986263602207) true).map Grid.toRows)
private def box10541_10_gram61_right : Option (Grid 12) := box10541_10_gram61_rightRows.map Grid.ofRows
private theorem box10541_10_gram61_right_eq : splitChild? row10541Orientation.signs box10541_10_gram51_right 0 0 3 4 (72986263602207) true = box10541_10_gram61_right := by decide +kernel

private def box10541_10_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_10_gram61_left.bind (run row10541Orientation.signs 30 0x904390629231934032402130429693769084906298719271976143803260613021309764726381438043604343803260743040838043604393414031))).map Grid.toRows)
private def box10541_10_gram62_run0 : Option (Grid 12) := box10541_10_gram62_run0Rows.map Grid.ofRows
private theorem box10541_10_gram62_run0_eq : (box10541_10_gram61_left.bind (run row10541Orientation.signs 30 0x904390629231934032402130429693769084906298719271976143803260613021309764726381438043604343803260743040838043604393414031)) = box10541_10_gram62_run0 := by decide +kernel

private theorem box10541_10_gram62_run : box10541_10_gram61_left.bind (run row10541Orientation.signs 30 0x904390629231934032402130429693769084906298719271976143803260613021309764726381438043604343803260743040838043604393414031) = box10541_10_gram62_run0 :=
  box10541_10_gram62_run0_eq

def box10541_10_gram62 : Tree 12 := .close 30 0x904390629231934032402130429693769084906298719271976143803260613021309764726381438043604343803260743040838043604393414031
private theorem box10541_10_gram62_checked : box10541_10_gram62.checkToFrom row10541Orientation.signs (fun _ => false) box10541_10_gram61_left = true :=
  Tree.checkToFrom_close_eq box10541_10_gram62_run (by decide +kernel)

private def box10541_10_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_10_gram61_right.bind (run row10541Orientation.signs 6 0x976474308143804390414031))).map Grid.toRows)
private def box10541_10_gram63_run0 : Option (Grid 12) := box10541_10_gram63_run0Rows.map Grid.ofRows
private theorem box10541_10_gram63_run0_eq : (box10541_10_gram61_right.bind (run row10541Orientation.signs 6 0x976474308143804390414031)) = box10541_10_gram63_run0 := by decide +kernel

private theorem box10541_10_gram63_run : box10541_10_gram61_right.bind (run row10541Orientation.signs 6 0x976474308143804390414031) = box10541_10_gram63_run0 :=
  box10541_10_gram63_run0_eq

private def box10541_10_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_10_gram63_run0 0 0 3 6 (139059443395827) false).map Grid.toRows)
private def box10541_10_gram63_left : Option (Grid 12) := box10541_10_gram63_leftRows.map Grid.ofRows
private theorem box10541_10_gram63_left_eq : splitChild? row10541Orientation.signs box10541_10_gram63_run0 0 0 3 6 (139059443395827) false = box10541_10_gram63_left := by decide +kernel

private def box10541_10_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_10_gram63_run0 0 0 3 6 (139059443395827) true).map Grid.toRows)
private def box10541_10_gram63_right : Option (Grid 12) := box10541_10_gram63_rightRows.map Grid.ofRows
private theorem box10541_10_gram63_right_eq : splitChild? row10541Orientation.signs box10541_10_gram63_run0 0 0 3 6 (139059443395827) true = box10541_10_gram63_right := by decide +kernel

private def box10541_10_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_10_gram63_left.bind (run row10541Orientation.signs 10 0x8094906298719271976121706130726370636043))).map Grid.toRows)
private def box10541_10_gram64_run0 : Option (Grid 12) := box10541_10_gram64_run0Rows.map Grid.ofRows
private theorem box10541_10_gram64_run0_eq : (box10541_10_gram63_left.bind (run row10541Orientation.signs 10 0x8094906298719271976121706130726370636043)) = box10541_10_gram64_run0 := by decide +kernel

private theorem box10541_10_gram64_run : box10541_10_gram63_left.bind (run row10541Orientation.signs 10 0x8094906298719271976121706130726370636043) = box10541_10_gram64_run0 :=
  box10541_10_gram64_run0_eq

def box10541_10_gram64 : Tree 12 := .close 10 0x8094906298719271976121706130726370636043
private theorem box10541_10_gram64_checked : box10541_10_gram64.checkToFrom row10541Orientation.signs (fun _ => false) box10541_10_gram63_left = true :=
  Tree.checkToFrom_close_eq box10541_10_gram64_run (by decide +kernel)

private def box10541_10_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_10_gram63_right.bind (run row10541Orientation.signs 17 0x98408094908490629871927197616130609497649062927121707430607372637063))).map Grid.toRows)
private def box10541_10_gram65_run0 : Option (Grid 12) := box10541_10_gram65_run0Rows.map Grid.ofRows
private theorem box10541_10_gram65_run0_eq : (box10541_10_gram63_right.bind (run row10541Orientation.signs 17 0x98408094908490629871927197616130609497649062927121707430607372637063)) = box10541_10_gram65_run0 := by decide +kernel

private theorem box10541_10_gram65_run : box10541_10_gram63_right.bind (run row10541Orientation.signs 17 0x98408094908490629871927197616130609497649062927121707430607372637063) = box10541_10_gram65_run0 :=
  box10541_10_gram65_run0_eq

def box10541_10_gram65 : Tree 12 := .close 17 0x98408094908490629871927197616130609497649062927121707430607372637063
private theorem box10541_10_gram65_checked : box10541_10_gram65.checkToFrom row10541Orientation.signs (fun _ => false) box10541_10_gram63_right = true :=
  Tree.checkToFrom_close_eq box10541_10_gram65_run (by decide +kernel)

def box10541_10_gram63 : Tree 12 := .split 6 0x976474308143804390414031 3 6 (139059443395827) box10541_10_gram64 box10541_10_gram65
private theorem box10541_10_gram63_checked : box10541_10_gram63.checkToFrom row10541Orientation.signs (fun _ => false) box10541_10_gram61_right = true :=
  Tree.checkToFrom_split_eq box10541_10_gram63_run box10541_10_gram63_left_eq box10541_10_gram63_right_eq box10541_10_gram64_checked box10541_10_gram65_checked

def box10541_10_gram61 : Tree 12 := .split 0 0x0 3 4 (72986263602207) box10541_10_gram62 box10541_10_gram63
private theorem box10541_10_gram61_checked : box10541_10_gram61.checkToFrom row10541Orientation.signs (fun _ => false) box10541_10_gram51_right = true :=
  Tree.checkToFrom_split_eq box10541_10_gram61_run box10541_10_gram61_left_eq box10541_10_gram61_right_eq box10541_10_gram62_checked box10541_10_gram63_checked

def box10541_10_gram51 : Tree 12 := .split 2 0x60737063 4 6 (-161990188302143) box10541_10_gram52 box10541_10_gram61
private theorem box10541_10_gram51_checked : box10541_10_gram51.checkToFrom row10541Orientation.signs (fun _ => false) box10541_10_gram50_left = true :=
  Tree.checkToFrom_split_eq box10541_10_gram51_run box10541_10_gram51_left_eq box10541_10_gram51_right_eq box10541_10_gram52_checked box10541_10_gram61_checked

private def box10541_10_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_10_gram50_right.bind (run row10541Orientation.signs 8 0x21303210814372602130327660737063))).map Grid.toRows)
private def box10541_10_gram66_run0 : Option (Grid 12) := box10541_10_gram66_run0Rows.map Grid.ofRows
private theorem box10541_10_gram66_run0_eq : (box10541_10_gram50_right.bind (run row10541Orientation.signs 8 0x21303210814372602130327660737063)) = box10541_10_gram66_run0 := by decide +kernel

private theorem box10541_10_gram66_run : box10541_10_gram50_right.bind (run row10541Orientation.signs 8 0x21303210814372602130327660737063) = box10541_10_gram66_run0 :=
  box10541_10_gram66_run0_eq

private def box10541_10_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_10_gram66_run0 0 0 4 6 (-161990188302143) false).map Grid.toRows)
private def box10541_10_gram66_left : Option (Grid 12) := box10541_10_gram66_leftRows.map Grid.ofRows
private theorem box10541_10_gram66_left_eq : splitChild? row10541Orientation.signs box10541_10_gram66_run0 0 0 4 6 (-161990188302143) false = box10541_10_gram66_left := by decide +kernel

private def box10541_10_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_10_gram66_run0 0 0 4 6 (-161990188302143) true).map Grid.toRows)
private def box10541_10_gram66_right : Option (Grid 12) := box10541_10_gram66_rightRows.map Grid.ofRows
private theorem box10541_10_gram66_right_eq : splitChild? row10541Orientation.signs box10541_10_gram66_run0 0 0 4 6 (-161990188302143) true = box10541_10_gram66_right := by decide +kernel

private def box10541_10_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_10_gram66_left.bind (run row10541Orientation.signs 3 0x824161944263))).map Grid.toRows)
private def box10541_10_gram67_run0 : Option (Grid 12) := box10541_10_gram67_run0Rows.map Grid.ofRows
private theorem box10541_10_gram67_run0_eq : (box10541_10_gram66_left.bind (run row10541Orientation.signs 3 0x824161944263)) = box10541_10_gram67_run0 := by decide +kernel

private theorem box10541_10_gram67_run : box10541_10_gram66_left.bind (run row10541Orientation.signs 3 0x824161944263) = box10541_10_gram67_run0 :=
  box10541_10_gram67_run0_eq

private def box10541_10_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_10_gram67_run0 0 0 3 4 (73046545413119) false).map Grid.toRows)
private def box10541_10_gram67_left : Option (Grid 12) := box10541_10_gram67_leftRows.map Grid.ofRows
private theorem box10541_10_gram67_left_eq : splitChild? row10541Orientation.signs box10541_10_gram67_run0 0 0 3 4 (73046545413119) false = box10541_10_gram67_left := by decide +kernel

private def box10541_10_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_10_gram67_run0 0 0 3 4 (73046545413119) true).map Grid.toRows)
private def box10541_10_gram67_right : Option (Grid 12) := box10541_10_gram67_rightRows.map Grid.ofRows
private theorem box10541_10_gram67_right_eq : splitChild? row10541Orientation.signs box10541_10_gram67_run0 0 0 3 4 (73046545413119) true = box10541_10_gram67_right := by decide +kernel

private def box10541_10_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_10_gram67_left.bind (run row10541Orientation.signs 5 0x97647430438040838143))).map Grid.toRows)
private def box10541_10_gram68_run0 : Option (Grid 12) := box10541_10_gram68_run0Rows.map Grid.ofRows
private theorem box10541_10_gram68_run0_eq : (box10541_10_gram67_left.bind (run row10541Orientation.signs 5 0x97647430438040838143)) = box10541_10_gram68_run0 := by decide +kernel

private theorem box10541_10_gram68_run : box10541_10_gram67_left.bind (run row10541Orientation.signs 5 0x97647430438040838143) = box10541_10_gram68_run0 :=
  box10541_10_gram68_run0_eq

private def box10541_10_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_10_gram68_run0 0 0 4 6 (-184920933208459) false).map Grid.toRows)
private def box10541_10_gram68_left : Option (Grid 12) := box10541_10_gram68_leftRows.map Grid.ofRows
private theorem box10541_10_gram68_left_eq : splitChild? row10541Orientation.signs box10541_10_gram68_run0 0 0 4 6 (-184920933208459) false = box10541_10_gram68_left := by decide +kernel

private def box10541_10_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_10_gram68_run0 0 0 4 6 (-184920933208459) true).map Grid.toRows)
private def box10541_10_gram68_right : Option (Grid 12) := box10541_10_gram68_rightRows.map Grid.ofRows
private theorem box10541_10_gram68_right_eq : splitChild? row10541Orientation.signs box10541_10_gram68_run0 0 0 4 6 (-184920933208459) true = box10541_10_gram68_right := by decide +kernel

private def box10541_10_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_10_gram68_left.bind (run row10541Orientation.signs 7 0x9084906298719271976161406130))).map Grid.toRows)
private def box10541_10_gram69_run0 : Option (Grid 12) := box10541_10_gram69_run0Rows.map Grid.ofRows
private theorem box10541_10_gram69_run0_eq : (box10541_10_gram68_left.bind (run row10541Orientation.signs 7 0x9084906298719271976161406130)) = box10541_10_gram69_run0 := by decide +kernel

private theorem box10541_10_gram69_run : box10541_10_gram68_left.bind (run row10541Orientation.signs 7 0x9084906298719271976161406130) = box10541_10_gram69_run0 :=
  box10541_10_gram69_run0_eq

def box10541_10_gram69 : Tree 12 := .close 7 0x9084906298719271976161406130
private theorem box10541_10_gram69_checked : box10541_10_gram69.checkToFrom row10541Orientation.signs (fun _ => false) box10541_10_gram68_left = true :=
  Tree.checkToFrom_close_eq box10541_10_gram69_run (by decide +kernel)

private def box10541_10_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_10_gram68_right.bind (run row10541Orientation.signs 9 0x80949062987192719761613072a897648231))).map Grid.toRows)
private def box10541_10_gram70_run0 : Option (Grid 12) := box10541_10_gram70_run0Rows.map Grid.ofRows
private theorem box10541_10_gram70_run0_eq : (box10541_10_gram68_right.bind (run row10541Orientation.signs 9 0x80949062987192719761613072a897648231)) = box10541_10_gram70_run0 := by decide +kernel

private theorem box10541_10_gram70_run : box10541_10_gram68_right.bind (run row10541Orientation.signs 9 0x80949062987192719761613072a897648231) = box10541_10_gram70_run0 :=
  box10541_10_gram70_run0_eq

def box10541_10_gram70 : Tree 12 := .close 9 0x80949062987192719761613072a897648231
private theorem box10541_10_gram70_checked : box10541_10_gram70.checkToFrom row10541Orientation.signs (fun _ => false) box10541_10_gram68_right = true :=
  Tree.checkToFrom_close_eq box10541_10_gram70_run (by decide +kernel)

def box10541_10_gram68 : Tree 12 := .split 5 0x97647430438040838143 4 6 (-184920933208459) box10541_10_gram69 box10541_10_gram70
private theorem box10541_10_gram68_checked : box10541_10_gram68.checkToFrom row10541Orientation.signs (fun _ => false) box10541_10_gram67_left = true :=
  Tree.checkToFrom_split_eq box10541_10_gram68_run box10541_10_gram68_left_eq box10541_10_gram68_right_eq box10541_10_gram69_checked box10541_10_gram70_checked

private def box10541_10_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_10_gram67_right.bind (run row10541Orientation.signs 8 0x74969721217074307263706363a7a643))).map Grid.toRows)
private def box10541_10_gram71_run0 : Option (Grid 12) := box10541_10_gram71_run0Rows.map Grid.ofRows
private theorem box10541_10_gram71_run0_eq : (box10541_10_gram67_right.bind (run row10541Orientation.signs 8 0x74969721217074307263706363a7a643)) = box10541_10_gram71_run0 := by decide +kernel

private theorem box10541_10_gram71_run : box10541_10_gram67_right.bind (run row10541Orientation.signs 8 0x74969721217074307263706363a7a643) = box10541_10_gram71_run0 :=
  box10541_10_gram71_run0_eq

def box10541_10_gram71 : Tree 12 := .close 8 0x74969721217074307263706363a7a643
private theorem box10541_10_gram71_checked : box10541_10_gram71.checkToFrom row10541Orientation.signs (fun _ => false) box10541_10_gram67_right = true :=
  Tree.checkToFrom_close_eq box10541_10_gram71_run (by decide +kernel)

def box10541_10_gram67 : Tree 12 := .split 3 0x824161944263 3 4 (73046545413119) box10541_10_gram68 box10541_10_gram71
private theorem box10541_10_gram67_checked : box10541_10_gram67.checkToFrom row10541Orientation.signs (fun _ => false) box10541_10_gram66_left = true :=
  Tree.checkToFrom_split_eq box10541_10_gram67_run box10541_10_gram67_left_eq box10541_10_gram67_right_eq box10541_10_gram68_checked box10541_10_gram71_checked

private theorem box10541_10_gram72_run : box10541_10_gram66_right.bind (run row10541Orientation.signs 0 0x0) = box10541_10_gram66_right :=
  run_from_zero row10541Orientation.signs 0 box10541_10_gram66_right

private def box10541_10_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_10_gram66_right 0 0 3 4 (73046545413119) false).map Grid.toRows)
private def box10541_10_gram72_left : Option (Grid 12) := box10541_10_gram72_leftRows.map Grid.ofRows
private theorem box10541_10_gram72_left_eq : splitChild? row10541Orientation.signs box10541_10_gram66_right 0 0 3 4 (73046545413119) false = box10541_10_gram72_left := by decide +kernel

private def box10541_10_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_10_gram66_right 0 0 3 4 (73046545413119) true).map Grid.toRows)
private def box10541_10_gram72_right : Option (Grid 12) := box10541_10_gram72_rightRows.map Grid.ofRows
private theorem box10541_10_gram72_right_eq : splitChild? row10541Orientation.signs box10541_10_gram66_right 0 0 3 4 (73046545413119) true = box10541_10_gram72_right := by decide +kernel

private def box10541_10_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_10_gram72_left.bind (run row10541Orientation.signs 21 0x9761972172407230213061206132324021404296927172a8976482317430824143804210408381438043))).map Grid.toRows)
private def box10541_10_gram73_run0 : Option (Grid 12) := box10541_10_gram73_run0Rows.map Grid.ofRows
private theorem box10541_10_gram73_run0_eq : (box10541_10_gram72_left.bind (run row10541Orientation.signs 21 0x9761972172407230213061206132324021404296927172a8976482317430824143804210408381438043)) = box10541_10_gram73_run0 := by decide +kernel

private theorem box10541_10_gram73_run : box10541_10_gram72_left.bind (run row10541Orientation.signs 21 0x9761972172407230213061206132324021404296927172a8976482317430824143804210408381438043) = box10541_10_gram73_run0 :=
  box10541_10_gram73_run0_eq

def box10541_10_gram73 : Tree 12 := .close 21 0x9761972172407230213061206132324021404296927172a8976482317430824143804210408381438043
private theorem box10541_10_gram73_checked : box10541_10_gram73.checkToFrom row10541Orientation.signs (fun _ => false) box10541_10_gram72_left = true :=
  Tree.checkToFrom_close_eq box10541_10_gram73_run (by decide +kernel)

private def box10541_10_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_10_gram72_right.bind (run row10541Orientation.signs 4 0x9764743042104031))).map Grid.toRows)
private def box10541_10_gram74_run0 : Option (Grid 12) := box10541_10_gram74_run0Rows.map Grid.ofRows
private theorem box10541_10_gram74_run0_eq : (box10541_10_gram72_right.bind (run row10541Orientation.signs 4 0x9764743042104031)) = box10541_10_gram74_run0 := by decide +kernel

private theorem box10541_10_gram74_run : box10541_10_gram72_right.bind (run row10541Orientation.signs 4 0x9764743042104031) = box10541_10_gram74_run0 :=
  box10541_10_gram74_run0_eq

private def box10541_10_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_10_gram74_run0 0 0 3 6 (184920933208458) false).map Grid.toRows)
private def box10541_10_gram74_left : Option (Grid 12) := box10541_10_gram74_leftRows.map Grid.ofRows
private theorem box10541_10_gram74_left_eq : splitChild? row10541Orientation.signs box10541_10_gram74_run0 0 0 3 6 (184920933208458) false = box10541_10_gram74_left := by decide +kernel

private def box10541_10_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_10_gram74_run0 0 0 3 6 (184920933208458) true).map Grid.toRows)
private def box10541_10_gram74_right : Option (Grid 12) := box10541_10_gram74_rightRows.map Grid.ofRows
private theorem box10541_10_gram74_right_eq : splitChild? row10541Orientation.signs box10541_10_gram74_run0 0 0 3 6 (184920933208458) true = box10541_10_gram74_right := by decide +kernel

private def box10541_10_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_10_gram74_left.bind (run row10541Orientation.signs 16 0x9721217097407240214074307420429690847263706390629871927197616130))).map Grid.toRows)
private def box10541_10_gram75_run0 : Option (Grid 12) := box10541_10_gram75_run0Rows.map Grid.ofRows
private theorem box10541_10_gram75_run0_eq : (box10541_10_gram74_left.bind (run row10541Orientation.signs 16 0x9721217097407240214074307420429690847263706390629871927197616130)) = box10541_10_gram75_run0 := by decide +kernel

private theorem box10541_10_gram75_run : box10541_10_gram74_left.bind (run row10541Orientation.signs 16 0x9721217097407240214074307420429690847263706390629871927197616130) = box10541_10_gram75_run0 :=
  box10541_10_gram75_run0_eq

def box10541_10_gram75 : Tree 12 := .close 16 0x9721217097407240214074307420429690847263706390629871927197616130
private theorem box10541_10_gram75_checked : box10541_10_gram75.checkToFrom row10541Orientation.signs (fun _ => false) box10541_10_gram74_left = true :=
  Tree.checkToFrom_close_eq box10541_10_gram75_run (by decide +kernel)

private def box10541_10_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_10_gram74_right.bind (run row10541Orientation.signs 7 0x7291976172616130213032766073))).map Grid.toRows)
private def box10541_10_gram76_run0 : Option (Grid 12) := box10541_10_gram76_run0Rows.map Grid.ofRows
private theorem box10541_10_gram76_run0_eq : (box10541_10_gram74_right.bind (run row10541Orientation.signs 7 0x7291976172616130213032766073)) = box10541_10_gram76_run0 := by decide +kernel

private theorem box10541_10_gram76_run : box10541_10_gram74_right.bind (run row10541Orientation.signs 7 0x7291976172616130213032766073) = box10541_10_gram76_run0 :=
  box10541_10_gram76_run0_eq

def box10541_10_gram76 : Tree 12 := .close 7 0x7291976172616130213032766073
private theorem box10541_10_gram76_checked : box10541_10_gram76.checkToFrom row10541Orientation.signs (fun _ => false) box10541_10_gram74_right = true :=
  Tree.checkToFrom_close_eq box10541_10_gram76_run (by decide +kernel)

def box10541_10_gram74 : Tree 12 := .split 4 0x9764743042104031 3 6 (184920933208458) box10541_10_gram75 box10541_10_gram76
private theorem box10541_10_gram74_checked : box10541_10_gram74.checkToFrom row10541Orientation.signs (fun _ => false) box10541_10_gram72_right = true :=
  Tree.checkToFrom_split_eq box10541_10_gram74_run box10541_10_gram74_left_eq box10541_10_gram74_right_eq box10541_10_gram75_checked box10541_10_gram76_checked

def box10541_10_gram72 : Tree 12 := .split 0 0x0 3 4 (73046545413119) box10541_10_gram73 box10541_10_gram74
private theorem box10541_10_gram72_checked : box10541_10_gram72.checkToFrom row10541Orientation.signs (fun _ => false) box10541_10_gram66_right = true :=
  Tree.checkToFrom_split_eq box10541_10_gram72_run box10541_10_gram72_left_eq box10541_10_gram72_right_eq box10541_10_gram73_checked box10541_10_gram74_checked

def box10541_10_gram66 : Tree 12 := .split 8 0x21303210814372602130327660737063 4 6 (-161990188302143) box10541_10_gram67 box10541_10_gram72
private theorem box10541_10_gram66_checked : box10541_10_gram66.checkToFrom row10541Orientation.signs (fun _ => false) box10541_10_gram50_right = true :=
  Tree.checkToFrom_split_eq box10541_10_gram66_run box10541_10_gram66_left_eq box10541_10_gram66_right_eq box10541_10_gram67_checked box10541_10_gram72_checked

def box10541_10_gram50 : Tree 12 := .split 7 0x4380403143804031438090414031 3 6 (161990188302143) box10541_10_gram51 box10541_10_gram66
private theorem box10541_10_gram50_checked : box10541_10_gram50.checkToFrom row10541Orientation.signs (fun _ => false) box10541_10_gram49_left = true :=
  Tree.checkToFrom_split_eq box10541_10_gram50_run box10541_10_gram50_left_eq box10541_10_gram50_right_eq box10541_10_gram51_checked box10541_10_gram66_checked

private def box10541_10_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_10_gram49_right.bind (run row10541Orientation.signs 13 0x7083804340314310403143104031431040314310403143104031))).map Grid.toRows)
private def box10541_10_gram77_run0 : Option (Grid 12) := box10541_10_gram77_run0Rows.map Grid.ofRows
private theorem box10541_10_gram77_run0_eq : (box10541_10_gram49_right.bind (run row10541Orientation.signs 13 0x7083804340314310403143104031431040314310403143104031)) = box10541_10_gram77_run0 := by decide +kernel

private theorem box10541_10_gram77_run : box10541_10_gram49_right.bind (run row10541Orientation.signs 13 0x7083804340314310403143104031431040314310403143104031) = box10541_10_gram77_run0 :=
  box10541_10_gram77_run0_eq

private def box10541_10_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_10_gram77_run0 0 0 3 6 (161990188302143) false).map Grid.toRows)
private def box10541_10_gram77_left : Option (Grid 12) := box10541_10_gram77_leftRows.map Grid.ofRows
private theorem box10541_10_gram77_left_eq : splitChild? row10541Orientation.signs box10541_10_gram77_run0 0 0 3 6 (161990188302143) false = box10541_10_gram77_left := by decide +kernel

private def box10541_10_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_10_gram77_run0 0 0 3 6 (161990188302143) true).map Grid.toRows)
private def box10541_10_gram77_right : Option (Grid 12) := box10541_10_gram77_rightRows.map Grid.ofRows
private theorem box10541_10_gram77_right_eq : splitChild? row10541Orientation.signs box10541_10_gram77_run0 0 0 3 6 (161990188302143) true = box10541_10_gram77_right := by decide +kernel

private def box10541_10_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_10_gram77_left.bind (run row10541Orientation.signs 11 0xa0437430431042106073726370638143904140314310))).map Grid.toRows)
private def box10541_10_gram78_run0 : Option (Grid 12) := box10541_10_gram78_run0Rows.map Grid.ofRows
private theorem box10541_10_gram78_run0_eq : (box10541_10_gram77_left.bind (run row10541Orientation.signs 11 0xa0437430431042106073726370638143904140314310)) = box10541_10_gram78_run0 := by decide +kernel

private theorem box10541_10_gram78_run : box10541_10_gram77_left.bind (run row10541Orientation.signs 11 0xa0437430431042106073726370638143904140314310) = box10541_10_gram78_run0 :=
  box10541_10_gram78_run0_eq

private def box10541_10_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_10_gram78_run0 0 0 4 6 (-161990188302143) false).map Grid.toRows)
private def box10541_10_gram78_left : Option (Grid 12) := box10541_10_gram78_leftRows.map Grid.ofRows
private theorem box10541_10_gram78_left_eq : splitChild? row10541Orientation.signs box10541_10_gram78_run0 0 0 4 6 (-161990188302143) false = box10541_10_gram78_left := by decide +kernel

private def box10541_10_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_10_gram78_run0 0 0 4 6 (-161990188302143) true).map Grid.toRows)
private def box10541_10_gram78_right : Option (Grid 12) := box10541_10_gram78_rightRows.map Grid.ofRows
private theorem box10541_10_gram78_right_eq : splitChild? row10541Orientation.signs box10541_10_gram78_run0 0 0 4 6 (-161990188302143) true = box10541_10_gram78_right := by decide +kernel

private def box10541_10_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_10_gram78_left.bind (run row10541Orientation.signs 32 0x90849062927198a021309764726374a29062a0429271423132402130429697647263426392713240213072634263324042a3a3949384749698a4a9644263a643))).map Grid.toRows)
private def box10541_10_gram79_run0 : Option (Grid 12) := box10541_10_gram79_run0Rows.map Grid.ofRows
private theorem box10541_10_gram79_run0_eq : (box10541_10_gram78_left.bind (run row10541Orientation.signs 32 0x90849062927198a021309764726374a29062a0429271423132402130429697647263426392713240213072634263324042a3a3949384749698a4a9644263a643)) = box10541_10_gram79_run0 := by decide +kernel

private theorem box10541_10_gram79_run : box10541_10_gram78_left.bind (run row10541Orientation.signs 32 0x90849062927198a021309764726374a29062a0429271423132402130429697647263426392713240213072634263324042a3a3949384749698a4a9644263a643) = box10541_10_gram79_run0 :=
  box10541_10_gram79_run0_eq

def box10541_10_gram79 : Tree 12 := .close 32 0x90849062927198a021309764726374a29062a0429271423132402130429697647263426392713240213072634263324042a3a3949384749698a4a9644263a643
private theorem box10541_10_gram79_checked : box10541_10_gram79.checkToFrom row10541Orientation.signs (fun _ => false) box10541_10_gram78_left = true :=
  Tree.checkToFrom_close_eq box10541_10_gram79_run (by decide +kernel)

private def box10541_10_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_10_gram78_right.bind (run row10541Orientation.signs 19 0x9084906298719271976172402130612042967263214361329271423132402140429692719764))).map Grid.toRows)
private def box10541_10_gram80_run0 : Option (Grid 12) := box10541_10_gram80_run0Rows.map Grid.ofRows
private theorem box10541_10_gram80_run0_eq : (box10541_10_gram78_right.bind (run row10541Orientation.signs 19 0x9084906298719271976172402130612042967263214361329271423132402140429692719764)) = box10541_10_gram80_run0 := by decide +kernel

private theorem box10541_10_gram80_run : box10541_10_gram78_right.bind (run row10541Orientation.signs 19 0x9084906298719271976172402130612042967263214361329271423132402140429692719764) = box10541_10_gram80_run0 :=
  box10541_10_gram80_run0_eq

def box10541_10_gram80 : Tree 12 := .close 19 0x9084906298719271976172402130612042967263214361329271423132402140429692719764
private theorem box10541_10_gram80_checked : box10541_10_gram80.checkToFrom row10541Orientation.signs (fun _ => false) box10541_10_gram78_right = true :=
  Tree.checkToFrom_close_eq box10541_10_gram80_run (by decide +kernel)

def box10541_10_gram78 : Tree 12 := .split 11 0xa0437430431042106073726370638143904140314310 4 6 (-161990188302143) box10541_10_gram79 box10541_10_gram80
private theorem box10541_10_gram78_checked : box10541_10_gram78.checkToFrom row10541Orientation.signs (fun _ => false) box10541_10_gram77_left = true :=
  Tree.checkToFrom_split_eq box10541_10_gram78_run box10541_10_gram78_left_eq box10541_10_gram78_right_eq box10541_10_gram79_checked box10541_10_gram80_checked

private def box10541_10_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_10_gram77_right.bind (run row10541Orientation.signs 28 0x904393729362906263429271976172403240614064204296976474a292717261403142702170726061407430643061304310421060737063))).map Grid.toRows)
private def box10541_10_gram81_run0 : Option (Grid 12) := box10541_10_gram81_run0Rows.map Grid.ofRows
private theorem box10541_10_gram81_run0_eq : (box10541_10_gram77_right.bind (run row10541Orientation.signs 28 0x904393729362906263429271976172403240614064204296976474a292717261403142702170726061407430643061304310421060737063)) = box10541_10_gram81_run0 := by decide +kernel

private theorem box10541_10_gram81_run : box10541_10_gram77_right.bind (run row10541Orientation.signs 28 0x904393729362906263429271976172403240614064204296976474a292717261403142702170726061407430643061304310421060737063) = box10541_10_gram81_run0 :=
  box10541_10_gram81_run0_eq

def box10541_10_gram81 : Tree 12 := .close 28 0x904393729362906263429271976172403240614064204296976474a292717261403142702170726061407430643061304310421060737063
private theorem box10541_10_gram81_checked : box10541_10_gram81.checkToFrom row10541Orientation.signs (fun _ => false) box10541_10_gram77_right = true :=
  Tree.checkToFrom_close_eq box10541_10_gram81_run (by decide +kernel)

def box10541_10_gram77 : Tree 12 := .split 13 0x7083804340314310403143104031431040314310403143104031 3 6 (161990188302143) box10541_10_gram78 box10541_10_gram81
private theorem box10541_10_gram77_checked : box10541_10_gram77.checkToFrom row10541Orientation.signs (fun _ => false) box10541_10_gram49_right = true :=
  Tree.checkToFrom_split_eq box10541_10_gram77_run box10541_10_gram77_left_eq box10541_10_gram77_right_eq box10541_10_gram78_checked box10541_10_gram81_checked

def box10541_10_gram49 : Tree 12 := .split 1 0x4380 3 4 (96372394937487) box10541_10_gram50 box10541_10_gram77
private theorem box10541_10_gram49_checked : box10541_10_gram49.checkToFrom row10541Orientation.signs (fun _ => false) box10541_10_gram48_left = true :=
  Tree.checkToFrom_split_eq box10541_10_gram49_run box10541_10_gram49_left_eq box10541_10_gram49_right_eq box10541_10_gram50_checked box10541_10_gram77_checked

private def box10541_10_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_10_gram48_right.bind (run row10541Orientation.signs 4 0x4310403143804031))).map Grid.toRows)
private def box10541_10_gram82_run0 : Option (Grid 12) := box10541_10_gram82_run0Rows.map Grid.ofRows
private theorem box10541_10_gram82_run0_eq : (box10541_10_gram48_right.bind (run row10541Orientation.signs 4 0x4310403143804031)) = box10541_10_gram82_run0 := by decide +kernel

private theorem box10541_10_gram82_run : box10541_10_gram48_right.bind (run row10541Orientation.signs 4 0x4310403143804031) = box10541_10_gram82_run0 :=
  box10541_10_gram82_run0_eq

private def box10541_10_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_10_gram82_run0 0 0 3 4 (96372394937487) false).map Grid.toRows)
private def box10541_10_gram82_left : Option (Grid 12) := box10541_10_gram82_leftRows.map Grid.ofRows
private theorem box10541_10_gram82_left_eq : splitChild? row10541Orientation.signs box10541_10_gram82_run0 0 0 3 4 (96372394937487) false = box10541_10_gram82_left := by decide +kernel

private def box10541_10_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_10_gram82_run0 0 0 3 4 (96372394937487) true).map Grid.toRows)
private def box10541_10_gram82_right : Option (Grid 12) := box10541_10_gram82_rightRows.map Grid.ofRows
private theorem box10541_10_gram82_right_eq : splitChild? row10541Orientation.signs box10541_10_gram82_run0 0 0 3 4 (96372394937487) true = box10541_10_gram82_right := by decide +kernel

private def box10541_10_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_10_gram82_left.bind (run row10541Orientation.signs 5 0x40314380403143804031))).map Grid.toRows)
private def box10541_10_gram83_run0 : Option (Grid 12) := box10541_10_gram83_run0Rows.map Grid.ofRows
private theorem box10541_10_gram83_run0_eq : (box10541_10_gram82_left.bind (run row10541Orientation.signs 5 0x40314380403143804031)) = box10541_10_gram83_run0 := by decide +kernel

private theorem box10541_10_gram83_run : box10541_10_gram82_left.bind (run row10541Orientation.signs 5 0x40314380403143804031) = box10541_10_gram83_run0 :=
  box10541_10_gram83_run0_eq

private def box10541_10_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_10_gram83_run0 0 0 3 6 (161990188302143) false).map Grid.toRows)
private def box10541_10_gram83_left : Option (Grid 12) := box10541_10_gram83_leftRows.map Grid.ofRows
private theorem box10541_10_gram83_left_eq : splitChild? row10541Orientation.signs box10541_10_gram83_run0 0 0 3 6 (161990188302143) false = box10541_10_gram83_left := by decide +kernel

private def box10541_10_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_10_gram83_run0 0 0 3 6 (161990188302143) true).map Grid.toRows)
private def box10541_10_gram83_right : Option (Grid 12) := box10541_10_gram83_rightRows.map Grid.ofRows
private theorem box10541_10_gram83_right_eq : splitChild? row10541Orientation.signs box10541_10_gram83_run0 0 0 3 6 (161990188302143) true = box10541_10_gram83_right := by decide +kernel

private def box10541_10_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_10_gram83_left.bind (run row10541Orientation.signs 1 0x6043))).map Grid.toRows)
private def box10541_10_gram84_run0 : Option (Grid 12) := box10541_10_gram84_run0Rows.map Grid.ofRows
private theorem box10541_10_gram84_run0_eq : (box10541_10_gram83_left.bind (run row10541Orientation.signs 1 0x6043)) = box10541_10_gram84_run0 := by decide +kernel

private theorem box10541_10_gram84_run : box10541_10_gram83_left.bind (run row10541Orientation.signs 1 0x6043) = box10541_10_gram84_run0 :=
  box10541_10_gram84_run0_eq

private def box10541_10_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_10_gram84_run0 0 0 3 4 (72986263602207) false).map Grid.toRows)
private def box10541_10_gram84_left : Option (Grid 12) := box10541_10_gram84_leftRows.map Grid.ofRows
private theorem box10541_10_gram84_left_eq : splitChild? row10541Orientation.signs box10541_10_gram84_run0 0 0 3 4 (72986263602207) false = box10541_10_gram84_left := by decide +kernel

private def box10541_10_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_10_gram84_run0 0 0 3 4 (72986263602207) true).map Grid.toRows)
private def box10541_10_gram84_right : Option (Grid 12) := box10541_10_gram84_rightRows.map Grid.ofRows
private theorem box10541_10_gram84_right_eq : splitChild? row10541Orientation.signs box10541_10_gram84_run0 0 0 3 4 (72986263602207) true = box10541_10_gram84_right := by decide +kernel

private def box10541_10_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_10_gram84_left.bind (run row10541Orientation.signs 3 0x408340636340))).map Grid.toRows)
private def box10541_10_gram85_run0 : Option (Grid 12) := box10541_10_gram85_run0Rows.map Grid.ofRows
private theorem box10541_10_gram85_run0_eq : (box10541_10_gram84_left.bind (run row10541Orientation.signs 3 0x408340636340)) = box10541_10_gram85_run0 := by decide +kernel

private theorem box10541_10_gram85_run : box10541_10_gram84_left.bind (run row10541Orientation.signs 3 0x408340636340) = box10541_10_gram85_run0 :=
  box10541_10_gram85_run0_eq

def box10541_10_gram85 : Tree 12 := .close 3 0x408340636340
private theorem box10541_10_gram85_checked : box10541_10_gram85.checkToFrom row10541Orientation.signs (fun _ => false) box10541_10_gram84_left = true :=
  Tree.checkToFrom_close_eq box10541_10_gram85_run (by decide +kernel)

private def box10541_10_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_10_gram84_right.bind (run row10541Orientation.signs 5 0x64306043403163406430))).map Grid.toRows)
private def box10541_10_gram86_run0 : Option (Grid 12) := box10541_10_gram86_run0Rows.map Grid.ofRows
private theorem box10541_10_gram86_run0_eq : (box10541_10_gram84_right.bind (run row10541Orientation.signs 5 0x64306043403163406430)) = box10541_10_gram86_run0 := by decide +kernel

private theorem box10541_10_gram86_run : box10541_10_gram84_right.bind (run row10541Orientation.signs 5 0x64306043403163406430) = box10541_10_gram86_run0 :=
  box10541_10_gram86_run0_eq

def box10541_10_gram86 : Tree 12 := .close 5 0x64306043403163406430
private theorem box10541_10_gram86_checked : box10541_10_gram86.checkToFrom row10541Orientation.signs (fun _ => false) box10541_10_gram84_right = true :=
  Tree.checkToFrom_close_eq box10541_10_gram86_run (by decide +kernel)

def box10541_10_gram84 : Tree 12 := .split 1 0x6043 3 4 (72986263602207) box10541_10_gram85 box10541_10_gram86
private theorem box10541_10_gram84_checked : box10541_10_gram84.checkToFrom row10541Orientation.signs (fun _ => false) box10541_10_gram83_left = true :=
  Tree.checkToFrom_split_eq box10541_10_gram84_run box10541_10_gram84_left_eq box10541_10_gram84_right_eq box10541_10_gram85_checked box10541_10_gram86_checked

private def box10541_10_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_10_gram83_right.bind (run row10541Orientation.signs 9 0x403121303210438072602130327660737063))).map Grid.toRows)
private def box10541_10_gram87_run0 : Option (Grid 12) := box10541_10_gram87_run0Rows.map Grid.ofRows
private theorem box10541_10_gram87_run0_eq : (box10541_10_gram83_right.bind (run row10541Orientation.signs 9 0x403121303210438072602130327660737063)) = box10541_10_gram87_run0 := by decide +kernel

private theorem box10541_10_gram87_run : box10541_10_gram83_right.bind (run row10541Orientation.signs 9 0x403121303210438072602130327660737063) = box10541_10_gram87_run0 :=
  box10541_10_gram87_run0_eq

private def box10541_10_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_10_gram87_run0 0 0 4 6 (-70267208676881) false).map Grid.toRows)
private def box10541_10_gram87_left : Option (Grid 12) := box10541_10_gram87_leftRows.map Grid.ofRows
private theorem box10541_10_gram87_left_eq : splitChild? row10541Orientation.signs box10541_10_gram87_run0 0 0 4 6 (-70267208676881) false = box10541_10_gram87_left := by decide +kernel

private def box10541_10_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_10_gram87_run0 0 0 4 6 (-70267208676881) true).map Grid.toRows)
private def box10541_10_gram87_right : Option (Grid 12) := box10541_10_gram87_rightRows.map Grid.ofRows
private theorem box10541_10_gram87_right_eq : splitChild? row10541Orientation.signs box10541_10_gram87_run0 0 0 4 6 (-70267208676881) true = box10541_10_gram87_right := by decide +kernel

private def box10541_10_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_10_gram87_left.bind (run row10541Orientation.signs 1 0x4276))).map Grid.toRows)
private def box10541_10_gram88_run0 : Option (Grid 12) := box10541_10_gram88_run0Rows.map Grid.ofRows
private theorem box10541_10_gram88_run0_eq : (box10541_10_gram87_left.bind (run row10541Orientation.signs 1 0x4276)) = box10541_10_gram88_run0 := by decide +kernel

private theorem box10541_10_gram88_run : box10541_10_gram87_left.bind (run row10541Orientation.signs 1 0x4276) = box10541_10_gram88_run0 :=
  box10541_10_gram88_run0_eq

private def box10541_10_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_10_gram88_run0 0 0 3 4 (73046545413119) false).map Grid.toRows)
private def box10541_10_gram88_left : Option (Grid 12) := box10541_10_gram88_leftRows.map Grid.ofRows
private theorem box10541_10_gram88_left_eq : splitChild? row10541Orientation.signs box10541_10_gram88_run0 0 0 3 4 (73046545413119) false = box10541_10_gram88_left := by decide +kernel

private def box10541_10_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_10_gram88_run0 0 0 3 4 (73046545413119) true).map Grid.toRows)
private def box10541_10_gram88_right : Option (Grid 12) := box10541_10_gram88_rightRows.map Grid.ofRows
private theorem box10541_10_gram88_right_eq : splitChild? row10541Orientation.signs box10541_10_gram88_run0 0 0 3 4 (73046545413119) true = box10541_10_gram88_right := by decide +kernel

private def box10541_10_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_10_gram88_left.bind (run row10541Orientation.signs 32 0x70949764706490627432927172619721618021707260426086403240743064304230613070864276327686738143804360439041438086406340324087307430421040838643804360434031))).map Grid.toRows)
private def box10541_10_gram89_run0 : Option (Grid 12) := box10541_10_gram89_run0Rows.map Grid.ofRows
private theorem box10541_10_gram89_run0_eq : (box10541_10_gram88_left.bind (run row10541Orientation.signs 32 0x70949764706490627432927172619721618021707260426086403240743064304230613070864276327686738143804360439041438086406340324087307430421040838643804360434031)) = box10541_10_gram89_run0 := by decide +kernel

private def box10541_10_gram89_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_10_gram89_run0.bind (run row10541Orientation.signs 6 0x709497647064906274329271))).map Grid.toRows)
private def box10541_10_gram89_run32 : Option (Grid 12) := box10541_10_gram89_run32Rows.map Grid.ofRows
private theorem box10541_10_gram89_run32_eq : (box10541_10_gram89_run0.bind (run row10541Orientation.signs 6 0x709497647064906274329271)) = box10541_10_gram89_run32 := by decide +kernel

private theorem box10541_10_gram89_run : box10541_10_gram88_left.bind (run row10541Orientation.signs 38 0x70949764706490627432927172619721618021707260426086403240743064304230613070864276327686738143804360439041438086406340324087307430421040838643804360434031) = box10541_10_gram89_run32 :=
  run_from_eq row10541Orientation.signs 32 6 0x70949764706490627432927172619721618021707260426086403240743064304230613070864276327686738143804360439041438086406340324087307430421040838643804360434031 box10541_10_gram89_run0_eq (box10541_10_gram89_run32_eq)

def box10541_10_gram89 : Tree 12 := .close 38 0x70949764706490627432927172619721618021707260426086403240743064304230613070864276327686738143804360439041438086406340324087307430421040838643804360434031
private theorem box10541_10_gram89_checked : box10541_10_gram89.checkToFrom row10541Orientation.signs (fun _ => false) box10541_10_gram88_left = true :=
  Tree.checkToFrom_close_eq box10541_10_gram89_run (by decide +kernel)

private def box10541_10_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_10_gram88_right.bind (run row10541Orientation.signs 32 0x432042969271726161302130642072a84276976474a26042823132404230427674a2423132402130427674a24231324021308241423132407430421081434031))).map Grid.toRows)
private def box10541_10_gram90_run0 : Option (Grid 12) := box10541_10_gram90_run0Rows.map Grid.ofRows
private theorem box10541_10_gram90_run0_eq : (box10541_10_gram88_right.bind (run row10541Orientation.signs 32 0x432042969271726161302130642072a84276976474a26042823132404230427674a2423132402130427674a24231324021308241423132407430421081434031)) = box10541_10_gram90_run0 := by decide +kernel

private theorem box10541_10_gram90_run : box10541_10_gram88_right.bind (run row10541Orientation.signs 32 0x432042969271726161302130642072a84276976474a26042823132404230427674a2423132402130427674a24231324021308241423132407430421081434031) = box10541_10_gram90_run0 :=
  box10541_10_gram90_run0_eq

def box10541_10_gram90 : Tree 12 := .close 32 0x432042969271726161302130642072a84276976474a26042823132404230427674a2423132402130427674a24231324021308241423132407430421081434031
private theorem box10541_10_gram90_checked : box10541_10_gram90.checkToFrom row10541Orientation.signs (fun _ => false) box10541_10_gram88_right = true :=
  Tree.checkToFrom_close_eq box10541_10_gram90_run (by decide +kernel)

def box10541_10_gram88 : Tree 12 := .split 1 0x4276 3 4 (73046545413119) box10541_10_gram89 box10541_10_gram90
private theorem box10541_10_gram88_checked : box10541_10_gram88.checkToFrom row10541Orientation.signs (fun _ => false) box10541_10_gram87_left = true :=
  Tree.checkToFrom_split_eq box10541_10_gram88_run box10541_10_gram88_left_eq box10541_10_gram88_right_eq box10541_10_gram89_checked box10541_10_gram90_checked

private def box10541_10_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_10_gram87_right.bind (run row10541Orientation.signs 7 0x4320421042763276726063406043))).map Grid.toRows)
private def box10541_10_gram91_run0 : Option (Grid 12) := box10541_10_gram91_run0Rows.map Grid.ofRows
private theorem box10541_10_gram91_run0_eq : (box10541_10_gram87_right.bind (run row10541Orientation.signs 7 0x4320421042763276726063406043)) = box10541_10_gram91_run0 := by decide +kernel

private theorem box10541_10_gram91_run : box10541_10_gram87_right.bind (run row10541Orientation.signs 7 0x4320421042763276726063406043) = box10541_10_gram91_run0 :=
  box10541_10_gram91_run0_eq

def box10541_10_gram91 : Tree 12 := .close 7 0x4320421042763276726063406043
private theorem box10541_10_gram91_checked : box10541_10_gram91.checkToFrom row10541Orientation.signs (fun _ => false) box10541_10_gram87_right = true :=
  Tree.checkToFrom_close_eq box10541_10_gram91_run (by decide +kernel)

def box10541_10_gram87 : Tree 12 := .split 9 0x403121303210438072602130327660737063 4 6 (-70267208676881) box10541_10_gram88 box10541_10_gram91
private theorem box10541_10_gram87_checked : box10541_10_gram87.checkToFrom row10541Orientation.signs (fun _ => false) box10541_10_gram83_right = true :=
  Tree.checkToFrom_split_eq box10541_10_gram87_run box10541_10_gram87_left_eq box10541_10_gram87_right_eq box10541_10_gram88_checked box10541_10_gram91_checked

def box10541_10_gram83 : Tree 12 := .split 5 0x40314380403143804031 3 6 (161990188302143) box10541_10_gram84 box10541_10_gram87
private theorem box10541_10_gram83_checked : box10541_10_gram83.checkToFrom row10541Orientation.signs (fun _ => false) box10541_10_gram82_left = true :=
  Tree.checkToFrom_split_eq box10541_10_gram83_run box10541_10_gram83_left_eq box10541_10_gram83_right_eq box10541_10_gram84_checked box10541_10_gram87_checked

private def box10541_10_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_10_gram82_right.bind (run row10541Orientation.signs 32 0x6073634060736340708360738043403163404310607363407083607380434031634043107083607380434031634043107083607380434031431070838043403143104031431040314310403143104031))).map Grid.toRows)
private def box10541_10_gram92_run0 : Option (Grid 12) := box10541_10_gram92_run0Rows.map Grid.ofRows
private theorem box10541_10_gram92_run0_eq : (box10541_10_gram82_right.bind (run row10541Orientation.signs 32 0x6073634060736340708360738043403163404310607363407083607380434031634043107083607380434031634043107083607380434031431070838043403143104031431040314310403143104031)) = box10541_10_gram92_run0 := by decide +kernel

private def box10541_10_gram92_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_10_gram92_run0.bind (run row10541Orientation.signs 8 0x60736340607363407083607380434031))).map Grid.toRows)
private def box10541_10_gram92_run32 : Option (Grid 12) := box10541_10_gram92_run32Rows.map Grid.ofRows
private theorem box10541_10_gram92_run32_eq : (box10541_10_gram92_run0.bind (run row10541Orientation.signs 8 0x60736340607363407083607380434031)) = box10541_10_gram92_run32 := by decide +kernel

private theorem box10541_10_gram92_run : box10541_10_gram82_right.bind (run row10541Orientation.signs 40 0x6073634060736340708360738043403163404310607363407083607380434031634043107083607380434031634043107083607380434031431070838043403143104031431040314310403143104031) = box10541_10_gram92_run32 :=
  run_from_eq row10541Orientation.signs 32 8 0x6073634060736340708360738043403163404310607363407083607380434031634043107083607380434031634043107083607380434031431070838043403143104031431040314310403143104031 box10541_10_gram92_run0_eq (box10541_10_gram92_run32_eq)

private def box10541_10_gram92_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_10_gram92_run32 0 0 4 6 (-70267208676881) false).map Grid.toRows)
private def box10541_10_gram92_left : Option (Grid 12) := box10541_10_gram92_leftRows.map Grid.ofRows
private theorem box10541_10_gram92_left_eq : splitChild? row10541Orientation.signs box10541_10_gram92_run32 0 0 4 6 (-70267208676881) false = box10541_10_gram92_left := by decide +kernel

private def box10541_10_gram92_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_10_gram92_run32 0 0 4 6 (-70267208676881) true).map Grid.toRows)
private def box10541_10_gram92_right : Option (Grid 12) := box10541_10_gram92_rightRows.map Grid.ofRows
private theorem box10541_10_gram92_right_eq : splitChild? row10541Orientation.signs box10541_10_gram92_run32 0 0 4 6 (-70267208676881) true = box10541_10_gram92_right := by decide +kernel

private def box10541_10_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_10_gram92_left.bind (run row10541Orientation.signs 2 0x97647430))).map Grid.toRows)
private def box10541_10_gram93_run0 : Option (Grid 12) := box10541_10_gram93_run0Rows.map Grid.ofRows
private theorem box10541_10_gram93_run0_eq : (box10541_10_gram92_left.bind (run row10541Orientation.signs 2 0x97647430)) = box10541_10_gram93_run0 := by decide +kernel

private theorem box10541_10_gram93_run : box10541_10_gram92_left.bind (run row10541Orientation.signs 2 0x97647430) = box10541_10_gram93_run0 :=
  box10541_10_gram93_run0_eq

private def box10541_10_gram93_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_10_gram93_run0 0 0 3 6 (166480796799027) false).map Grid.toRows)
private def box10541_10_gram93_left : Option (Grid 12) := box10541_10_gram93_leftRows.map Grid.ofRows
private theorem box10541_10_gram93_left_eq : splitChild? row10541Orientation.signs box10541_10_gram93_run0 0 0 3 6 (166480796799027) false = box10541_10_gram93_left := by decide +kernel

private def box10541_10_gram93_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_10_gram93_run0 0 0 3 6 (166480796799027) true).map Grid.toRows)
private def box10541_10_gram93_right : Option (Grid 12) := box10541_10_gram93_rightRows.map Grid.ofRows
private theorem box10541_10_gram93_right_eq : splitChild? row10541Orientation.signs box10541_10_gram93_run0 0 0 3 6 (166480796799027) true = box10541_10_gram93_right := by decide +kernel

private def box10541_10_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_10_gram93_left.bind (run row10541Orientation.signs 2 0x64306043))).map Grid.toRows)
private def box10541_10_gram94_run0 : Option (Grid 12) := box10541_10_gram94_run0Rows.map Grid.ofRows
private theorem box10541_10_gram94_run0_eq : (box10541_10_gram93_left.bind (run row10541Orientation.signs 2 0x64306043)) = box10541_10_gram94_run0 := by decide +kernel

private theorem box10541_10_gram94_run : box10541_10_gram93_left.bind (run row10541Orientation.signs 2 0x64306043) = box10541_10_gram94_run0 :=
  box10541_10_gram94_run0_eq

def box10541_10_gram94 : Tree 12 := .close 2 0x64306043
private theorem box10541_10_gram94_checked : box10541_10_gram94.checkToFrom row10541Orientation.signs (fun _ => false) box10541_10_gram93_left = true :=
  Tree.checkToFrom_close_eq box10541_10_gram94_run (by decide +kernel)

private def box10541_10_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_10_gram93_right.bind (run row10541Orientation.signs 10 0x9761972161702170726061407130706460737063))).map Grid.toRows)
private def box10541_10_gram95_run0 : Option (Grid 12) := box10541_10_gram95_run0Rows.map Grid.ofRows
private theorem box10541_10_gram95_run0_eq : (box10541_10_gram93_right.bind (run row10541Orientation.signs 10 0x9761972161702170726061407130706460737063)) = box10541_10_gram95_run0 := by decide +kernel

private theorem box10541_10_gram95_run : box10541_10_gram93_right.bind (run row10541Orientation.signs 10 0x9761972161702170726061407130706460737063) = box10541_10_gram95_run0 :=
  box10541_10_gram95_run0_eq

def box10541_10_gram95 : Tree 12 := .close 10 0x9761972161702170726061407130706460737063
private theorem box10541_10_gram95_checked : box10541_10_gram95.checkToFrom row10541Orientation.signs (fun _ => false) box10541_10_gram93_right = true :=
  Tree.checkToFrom_close_eq box10541_10_gram95_run (by decide +kernel)

def box10541_10_gram93 : Tree 12 := .split 2 0x97647430 3 6 (166480796799027) box10541_10_gram94 box10541_10_gram95
private theorem box10541_10_gram93_checked : box10541_10_gram93.checkToFrom row10541Orientation.signs (fun _ => false) box10541_10_gram92_left = true :=
  Tree.checkToFrom_split_eq box10541_10_gram93_run box10541_10_gram93_left_eq box10541_10_gram93_right_eq box10541_10_gram94_checked box10541_10_gram95_checked

private def box10541_10_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_10_gram92_right.bind (run row10541Orientation.signs 4 0x4063604363404310))).map Grid.toRows)
private def box10541_10_gram96_run0 : Option (Grid 12) := box10541_10_gram96_run0Rows.map Grid.ofRows
private theorem box10541_10_gram96_run0_eq : (box10541_10_gram92_right.bind (run row10541Orientation.signs 4 0x4063604363404310)) = box10541_10_gram96_run0 := by decide +kernel

private theorem box10541_10_gram96_run : box10541_10_gram92_right.bind (run row10541Orientation.signs 4 0x4063604363404310) = box10541_10_gram96_run0 :=
  box10541_10_gram96_run0_eq

def box10541_10_gram96 : Tree 12 := .close 4 0x4063604363404310
private theorem box10541_10_gram96_checked : box10541_10_gram96.checkToFrom row10541Orientation.signs (fun _ => false) box10541_10_gram92_right = true :=
  Tree.checkToFrom_close_eq box10541_10_gram96_run (by decide +kernel)

def box10541_10_gram92 : Tree 12 := .split 40 0x6073634060736340708360738043403163404310607363407083607380434031634043107083607380434031634043107083607380434031431070838043403143104031431040314310403143104031 4 6 (-70267208676881) box10541_10_gram93 box10541_10_gram96
private theorem box10541_10_gram92_checked : box10541_10_gram92.checkToFrom row10541Orientation.signs (fun _ => false) box10541_10_gram82_right = true :=
  Tree.checkToFrom_split_eq box10541_10_gram92_run box10541_10_gram92_left_eq box10541_10_gram92_right_eq box10541_10_gram93_checked box10541_10_gram96_checked

def box10541_10_gram82 : Tree 12 := .split 4 0x4310403143804031 3 4 (96372394937487) box10541_10_gram83 box10541_10_gram92
private theorem box10541_10_gram82_checked : box10541_10_gram82.checkToFrom row10541Orientation.signs (fun _ => false) box10541_10_gram48_right = true :=
  Tree.checkToFrom_split_eq box10541_10_gram82_run box10541_10_gram82_left_eq box10541_10_gram82_right_eq box10541_10_gram83_checked box10541_10_gram92_checked

def box10541_10_gram48 : Tree 12 := .split 1 0x6073 4 6 (-116128698489512) box10541_10_gram49 box10541_10_gram82
theorem box10541_10_gram48_checked : box10541_10_gram48.checkToFrom row10541Orientation.signs (fun _ => false) box10541_10_gram0_right = true :=
  Tree.checkToFrom_split_eq box10541_10_gram48_run box10541_10_gram48_left_eq box10541_10_gram48_right_eq box10541_10_gram49_checked box10541_10_gram82_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
