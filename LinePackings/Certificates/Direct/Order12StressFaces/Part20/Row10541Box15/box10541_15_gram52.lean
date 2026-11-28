module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10541Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10541Box15.Bounds

/-! # Gram checks for row 10541 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box10541_15_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_15_gram0_right.bind (run row10541Orientation.signs 1 0x6073))).map Grid.toRows)
private def box10541_15_gram52_run0 : Option (Grid 12) := box10541_15_gram52_run0Rows.map Grid.ofRows
private theorem box10541_15_gram52_run0_eq : (box10541_15_gram0_right.bind (run row10541Orientation.signs 1 0x6073)) = box10541_15_gram52_run0 := by decide +kernel

private theorem box10541_15_gram52_run : box10541_15_gram0_right.bind (run row10541Orientation.signs 1 0x6073) = box10541_15_gram52_run0 :=
  box10541_15_gram52_run0_eq

private def box10541_15_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_15_gram52_run0 0 0 4 6 (-119787614801521) false).map Grid.toRows)
private def box10541_15_gram52_left : Option (Grid 12) := box10541_15_gram52_leftRows.map Grid.ofRows
private theorem box10541_15_gram52_left_eq : splitChild? row10541Orientation.signs box10541_15_gram52_run0 0 0 4 6 (-119787614801521) false = box10541_15_gram52_left := by decide +kernel

private def box10541_15_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_15_gram52_run0 0 0 4 6 (-119787614801521) true).map Grid.toRows)
private def box10541_15_gram52_right : Option (Grid 12) := box10541_15_gram52_rightRows.map Grid.ofRows
private theorem box10541_15_gram52_right_eq : splitChild? row10541Orientation.signs box10541_15_gram52_run0 0 0 4 6 (-119787614801521) true = box10541_15_gram52_right := by decide +kernel

private theorem box10541_15_gram53_run : box10541_15_gram52_left.bind (run row10541Orientation.signs 0 0x0) = box10541_15_gram52_left :=
  run_from_zero row10541Orientation.signs 0 box10541_15_gram52_left

private def box10541_15_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_15_gram52_left 0 0 3 4 (101006883574646) false).map Grid.toRows)
private def box10541_15_gram53_left : Option (Grid 12) := box10541_15_gram53_leftRows.map Grid.ofRows
private theorem box10541_15_gram53_left_eq : splitChild? row10541Orientation.signs box10541_15_gram52_left 0 0 3 4 (101006883574646) false = box10541_15_gram53_left := by decide +kernel

private def box10541_15_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_15_gram52_left 0 0 3 4 (101006883574646) true).map Grid.toRows)
private def box10541_15_gram53_right : Option (Grid 12) := box10541_15_gram53_rightRows.map Grid.ofRows
private theorem box10541_15_gram53_right_eq : splitChild? row10541Orientation.signs box10541_15_gram52_left 0 0 3 4 (101006883574646) true = box10541_15_gram53_right := by decide +kernel

private theorem box10541_15_gram54_run : box10541_15_gram53_left.bind (run row10541Orientation.signs 0 0x0) = box10541_15_gram53_left :=
  run_from_zero row10541Orientation.signs 0 box10541_15_gram53_left

private def box10541_15_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_15_gram53_left 0 0 3 6 (164743236225479) false).map Grid.toRows)
private def box10541_15_gram54_left : Option (Grid 12) := box10541_15_gram54_leftRows.map Grid.ofRows
private theorem box10541_15_gram54_left_eq : splitChild? row10541Orientation.signs box10541_15_gram53_left 0 0 3 6 (164743236225479) false = box10541_15_gram54_left := by decide +kernel

private def box10541_15_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_15_gram53_left 0 0 3 6 (164743236225479) true).map Grid.toRows)
private def box10541_15_gram54_right : Option (Grid 12) := box10541_15_gram54_rightRows.map Grid.ofRows
private theorem box10541_15_gram54_right_eq : splitChild? row10541Orientation.signs box10541_15_gram53_left 0 0 3 6 (164743236225479) true = box10541_15_gram54_right := by decide +kernel

private def box10541_15_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_15_gram54_left.bind (run row10541Orientation.signs 1 0x7063))).map Grid.toRows)
private def box10541_15_gram55_run0 : Option (Grid 12) := box10541_15_gram55_run0Rows.map Grid.ofRows
private theorem box10541_15_gram55_run0_eq : (box10541_15_gram54_left.bind (run row10541Orientation.signs 1 0x7063)) = box10541_15_gram55_run0 := by decide +kernel

private theorem box10541_15_gram55_run : box10541_15_gram54_left.bind (run row10541Orientation.signs 1 0x7063) = box10541_15_gram55_run0 :=
  box10541_15_gram55_run0_eq

private def box10541_15_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_15_gram55_run0 0 0 4 6 (-164743236225480) false).map Grid.toRows)
private def box10541_15_gram55_left : Option (Grid 12) := box10541_15_gram55_leftRows.map Grid.ofRows
private theorem box10541_15_gram55_left_eq : splitChild? row10541Orientation.signs box10541_15_gram55_run0 0 0 4 6 (-164743236225480) false = box10541_15_gram55_left := by decide +kernel

private def box10541_15_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_15_gram55_run0 0 0 4 6 (-164743236225480) true).map Grid.toRows)
private def box10541_15_gram55_right : Option (Grid 12) := box10541_15_gram55_rightRows.map Grid.ofRows
private theorem box10541_15_gram55_right_eq : splitChild? row10541Orientation.signs box10541_15_gram55_run0 0 0 4 6 (-164743236225480) true = box10541_15_gram55_right := by decide +kernel

private def box10541_15_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_15_gram55_left.bind (run row10541Orientation.signs 1 0x6194))).map Grid.toRows)
private def box10541_15_gram56_run0 : Option (Grid 12) := box10541_15_gram56_run0Rows.map Grid.ofRows
private theorem box10541_15_gram56_run0_eq : (box10541_15_gram55_left.bind (run row10541Orientation.signs 1 0x6194)) = box10541_15_gram56_run0 := by decide +kernel

private theorem box10541_15_gram56_run : box10541_15_gram55_left.bind (run row10541Orientation.signs 1 0x6194) = box10541_15_gram56_run0 :=
  box10541_15_gram56_run0_eq

private def box10541_15_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_15_gram56_run0 0 0 3 4 (77154851588062) false).map Grid.toRows)
private def box10541_15_gram56_left : Option (Grid 12) := box10541_15_gram56_leftRows.map Grid.ofRows
private theorem box10541_15_gram56_left_eq : splitChild? row10541Orientation.signs box10541_15_gram56_run0 0 0 3 4 (77154851588062) false = box10541_15_gram56_left := by decide +kernel

private def box10541_15_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_15_gram56_run0 0 0 3 4 (77154851588062) true).map Grid.toRows)
private def box10541_15_gram56_right : Option (Grid 12) := box10541_15_gram56_rightRows.map Grid.ofRows
private theorem box10541_15_gram56_right_eq : splitChild? row10541Orientation.signs box10541_15_gram56_run0 0 0 3 4 (77154851588062) true = box10541_15_gram56_right := by decide +kernel

private def box10541_15_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_15_gram56_left.bind (run row10541Orientation.signs 4 0x8043904140839341))).map Grid.toRows)
private def box10541_15_gram57_run0 : Option (Grid 12) := box10541_15_gram57_run0Rows.map Grid.ofRows
private theorem box10541_15_gram57_run0_eq : (box10541_15_gram56_left.bind (run row10541Orientation.signs 4 0x8043904140839341)) = box10541_15_gram57_run0 := by decide +kernel

private theorem box10541_15_gram57_run : box10541_15_gram56_left.bind (run row10541Orientation.signs 4 0x8043904140839341) = box10541_15_gram57_run0 :=
  box10541_15_gram57_run0_eq

private def box10541_15_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_15_gram57_run0 0 0 3 6 (142265425513499) false).map Grid.toRows)
private def box10541_15_gram57_left : Option (Grid 12) := box10541_15_gram57_leftRows.map Grid.ofRows
private theorem box10541_15_gram57_left_eq : splitChild? row10541Orientation.signs box10541_15_gram57_run0 0 0 3 6 (142265425513499) false = box10541_15_gram57_left := by decide +kernel

private def box10541_15_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_15_gram57_run0 0 0 3 6 (142265425513499) true).map Grid.toRows)
private def box10541_15_gram57_right : Option (Grid 12) := box10541_15_gram57_rightRows.map Grid.ofRows
private theorem box10541_15_gram57_right_eq : splitChild? row10541Orientation.signs box10541_15_gram57_run0 0 0 3 6 (142265425513499) true = box10541_15_gram57_right := by decide +kernel

private def box10541_15_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_15_gram57_left.bind (run row10541Orientation.signs 12 0x217074306073726343803210803121707263706381434380))).map Grid.toRows)
private def box10541_15_gram58_run0 : Option (Grid 12) := box10541_15_gram58_run0Rows.map Grid.ofRows
private theorem box10541_15_gram58_run0_eq : (box10541_15_gram57_left.bind (run row10541Orientation.signs 12 0x217074306073726343803210803121707263706381434380)) = box10541_15_gram58_run0 := by decide +kernel

private theorem box10541_15_gram58_run : box10541_15_gram57_left.bind (run row10541Orientation.signs 12 0x217074306073726343803210803121707263706381434380) = box10541_15_gram58_run0 :=
  box10541_15_gram58_run0_eq

private def box10541_15_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_15_gram58_run0 0 0 4 6 (-187221046937460) false).map Grid.toRows)
private def box10541_15_gram58_left : Option (Grid 12) := box10541_15_gram58_leftRows.map Grid.ofRows
private theorem box10541_15_gram58_left_eq : splitChild? row10541Orientation.signs box10541_15_gram58_run0 0 0 4 6 (-187221046937460) false = box10541_15_gram58_left := by decide +kernel

private def box10541_15_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_15_gram58_run0 0 0 4 6 (-187221046937460) true).map Grid.toRows)
private def box10541_15_gram58_right : Option (Grid 12) := box10541_15_gram58_rightRows.map Grid.ofRows
private theorem box10541_15_gram58_right_eq : splitChild? row10541Orientation.signs box10541_15_gram58_run0 0 0 4 6 (-187221046937460) true = box10541_15_gram58_right := by decide +kernel

private def box10541_15_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_15_gram58_left.bind (run row10541Orientation.signs 24 0x93429231934032402140429692747263426393629062927132404296908497649271749698a4a96497644263a6433210))).map Grid.toRows)
private def box10541_15_gram59_run0 : Option (Grid 12) := box10541_15_gram59_run0Rows.map Grid.ofRows
private theorem box10541_15_gram59_run0_eq : (box10541_15_gram58_left.bind (run row10541Orientation.signs 24 0x93429231934032402140429692747263426393629062927132404296908497649271749698a4a96497644263a6433210)) = box10541_15_gram59_run0 := by decide +kernel

private theorem box10541_15_gram59_run : box10541_15_gram58_left.bind (run row10541Orientation.signs 24 0x93429231934032402140429692747263426393629062927132404296908497649271749698a4a96497644263a6433210) = box10541_15_gram59_run0 :=
  box10541_15_gram59_run0_eq

def box10541_15_gram59 : Tree 12 := .close 24 0x93429231934032402140429692747263426393629062927132404296908497649271749698a4a96497644263a6433210
private theorem box10541_15_gram59_checked : box10541_15_gram59.checkToFrom row10541Orientation.signs (fun _ => false) box10541_15_gram58_left = true :=
  Tree.checkToFrom_close_eq box10541_15_gram59_run (by decide +kernel)

private def box10541_15_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_15_gram58_right.bind (run row10541Orientation.signs 21 0x109390629231217093403240429693769084726390629871927197612170326061309764726360433210))).map Grid.toRows)
private def box10541_15_gram60_run0 : Option (Grid 12) := box10541_15_gram60_run0Rows.map Grid.ofRows
private theorem box10541_15_gram60_run0_eq : (box10541_15_gram58_right.bind (run row10541Orientation.signs 21 0x109390629231217093403240429693769084726390629871927197612170326061309764726360433210)) = box10541_15_gram60_run0 := by decide +kernel

private theorem box10541_15_gram60_run : box10541_15_gram58_right.bind (run row10541Orientation.signs 21 0x109390629231217093403240429693769084726390629871927197612170326061309764726360433210) = box10541_15_gram60_run0 :=
  box10541_15_gram60_run0_eq

def box10541_15_gram60 : Tree 12 := .close 21 0x109390629231217093403240429693769084726390629871927197612170326061309764726360433210
private theorem box10541_15_gram60_checked : box10541_15_gram60.checkToFrom row10541Orientation.signs (fun _ => false) box10541_15_gram58_right = true :=
  Tree.checkToFrom_close_eq box10541_15_gram60_run (by decide +kernel)

def box10541_15_gram58 : Tree 12 := .split 12 0x217074306073726343803210803121707263706381434380 4 6 (-187221046937460) box10541_15_gram59 box10541_15_gram60
private theorem box10541_15_gram58_checked : box10541_15_gram58.checkToFrom row10541Orientation.signs (fun _ => false) box10541_15_gram57_left = true :=
  Tree.checkToFrom_split_eq box10541_15_gram58_run box10541_15_gram58_left_eq box10541_15_gram58_right_eq box10541_15_gram59_checked box10541_15_gram60_checked

private def box10541_15_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_15_gram57_right.bind (run row10541Orientation.signs 32 0x90439372936290626032927197613240429692749764726342637432613232404296726342639271217032407430429672636143927143804270324032109764803142a021707430a07372634263706381434380))).map Grid.toRows)
private def box10541_15_gram61_run0 : Option (Grid 12) := box10541_15_gram61_run0Rows.map Grid.ofRows
private theorem box10541_15_gram61_run0_eq : (box10541_15_gram57_right.bind (run row10541Orientation.signs 32 0x90439372936290626032927197613240429692749764726342637432613232404296726342639271217032407430429672636143927143804270324032109764803142a021707430a07372634263706381434380)) = box10541_15_gram61_run0 := by decide +kernel

private def box10541_15_gram61_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_15_gram61_run0.bind (run row10541Orientation.signs 10 0x9043937293629062603292719761324042969274))).map Grid.toRows)
private def box10541_15_gram61_run32 : Option (Grid 12) := box10541_15_gram61_run32Rows.map Grid.ofRows
private theorem box10541_15_gram61_run32_eq : (box10541_15_gram61_run0.bind (run row10541Orientation.signs 10 0x9043937293629062603292719761324042969274)) = box10541_15_gram61_run32 := by decide +kernel

private theorem box10541_15_gram61_run : box10541_15_gram57_right.bind (run row10541Orientation.signs 42 0x90439372936290626032927197613240429692749764726342637432613232404296726342639271217032407430429672636143927143804270324032109764803142a021707430a07372634263706381434380) = box10541_15_gram61_run32 :=
  run_from_eq row10541Orientation.signs 32 10 0x90439372936290626032927197613240429692749764726342637432613232404296726342639271217032407430429672636143927143804270324032109764803142a021707430a07372634263706381434380 box10541_15_gram61_run0_eq (box10541_15_gram61_run32_eq)

def box10541_15_gram61 : Tree 12 := .close 42 0x90439372936290626032927197613240429692749764726342637432613232404296726342639271217032407430429672636143927143804270324032109764803142a021707430a07372634263706381434380
private theorem box10541_15_gram61_checked : box10541_15_gram61.checkToFrom row10541Orientation.signs (fun _ => false) box10541_15_gram57_right = true :=
  Tree.checkToFrom_close_eq box10541_15_gram61_run (by decide +kernel)

def box10541_15_gram57 : Tree 12 := .split 4 0x8043904140839341 3 6 (142265425513499) box10541_15_gram58 box10541_15_gram61
private theorem box10541_15_gram57_checked : box10541_15_gram57.checkToFrom row10541Orientation.signs (fun _ => false) box10541_15_gram56_left = true :=
  Tree.checkToFrom_split_eq box10541_15_gram57_run box10541_15_gram57_left_eq box10541_15_gram57_right_eq box10541_15_gram58_checked box10541_15_gram61_checked

private def box10541_15_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_15_gram56_right.bind (run row10541Orientation.signs 4 0xa964a64390414031))).map Grid.toRows)
private def box10541_15_gram62_run0 : Option (Grid 12) := box10541_15_gram62_run0Rows.map Grid.ofRows
private theorem box10541_15_gram62_run0_eq : (box10541_15_gram56_right.bind (run row10541Orientation.signs 4 0xa964a64390414031)) = box10541_15_gram62_run0 := by decide +kernel

private theorem box10541_15_gram62_run : box10541_15_gram56_right.bind (run row10541Orientation.signs 4 0xa964a64390414031) = box10541_15_gram62_run0 :=
  box10541_15_gram62_run0_eq

private def box10541_15_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_15_gram62_run0 0 0 3 6 (142265425513499) false).map Grid.toRows)
private def box10541_15_gram62_left : Option (Grid 12) := box10541_15_gram62_leftRows.map Grid.ofRows
private theorem box10541_15_gram62_left_eq : splitChild? row10541Orientation.signs box10541_15_gram62_run0 0 0 3 6 (142265425513499) false = box10541_15_gram62_left := by decide +kernel

private def box10541_15_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_15_gram62_run0 0 0 3 6 (142265425513499) true).map Grid.toRows)
private def box10541_15_gram62_right : Option (Grid 12) := box10541_15_gram62_rightRows.map Grid.ofRows
private theorem box10541_15_gram62_right_eq : splitChild? row10541Orientation.signs box10541_15_gram62_run0 0 0 3 6 (142265425513499) true = box10541_15_gram62_right := by decide +kernel

private def box10541_15_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_15_gram62_left.bind (run row10541Orientation.signs 4 0x2170743072637063))).map Grid.toRows)
private def box10541_15_gram63_run0 : Option (Grid 12) := box10541_15_gram63_run0Rows.map Grid.ofRows
private theorem box10541_15_gram63_run0_eq : (box10541_15_gram62_left.bind (run row10541Orientation.signs 4 0x2170743072637063)) = box10541_15_gram63_run0 := by decide +kernel

private theorem box10541_15_gram63_run : box10541_15_gram62_left.bind (run row10541Orientation.signs 4 0x2170743072637063) = box10541_15_gram63_run0 :=
  box10541_15_gram63_run0_eq

private def box10541_15_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_15_gram63_run0 0 0 4 6 (-187221046937460) false).map Grid.toRows)
private def box10541_15_gram63_left : Option (Grid 12) := box10541_15_gram63_leftRows.map Grid.ofRows
private theorem box10541_15_gram63_left_eq : splitChild? row10541Orientation.signs box10541_15_gram63_run0 0 0 4 6 (-187221046937460) false = box10541_15_gram63_left := by decide +kernel

private def box10541_15_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_15_gram63_run0 0 0 4 6 (-187221046937460) true).map Grid.toRows)
private def box10541_15_gram63_right : Option (Grid 12) := box10541_15_gram63_rightRows.map Grid.ofRows
private theorem box10541_15_gram63_right_eq : splitChild? row10541Orientation.signs box10541_15_gram63_run0 0 0 4 6 (-187221046937460) true = box10541_15_gram63_right := by decide +kernel

private def box10541_15_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_15_gram63_left.bind (run row10541Orientation.signs 27 0x9062923193406094938490842163936290626032927198a032404296976490629271a041217097a67496a1946194a9647263a6433210))).map Grid.toRows)
private def box10541_15_gram64_run0 : Option (Grid 12) := box10541_15_gram64_run0Rows.map Grid.ofRows
private theorem box10541_15_gram64_run0_eq : (box10541_15_gram63_left.bind (run row10541Orientation.signs 27 0x9062923193406094938490842163936290626032927198a032404296976490629271a041217097a67496a1946194a9647263a6433210)) = box10541_15_gram64_run0 := by decide +kernel

private theorem box10541_15_gram64_run : box10541_15_gram63_left.bind (run row10541Orientation.signs 27 0x9062923193406094938490842163936290626032927198a032404296976490629271a041217097a67496a1946194a9647263a6433210) = box10541_15_gram64_run0 :=
  box10541_15_gram64_run0_eq

def box10541_15_gram64 : Tree 12 := .close 27 0x9062923193406094938490842163936290626032927198a032404296976490629271a041217097a67496a1946194a9647263a6433210
private theorem box10541_15_gram64_checked : box10541_15_gram64.checkToFrom row10541Orientation.signs (fun _ => false) box10541_15_gram63_left = true :=
  Tree.checkToFrom_close_eq box10541_15_gram64_run (by decide +kernel)

private def box10541_15_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_15_gram63_right.bind (run row10541Orientation.signs 27 0x9130931093849084936290629271976198a02130726321439062613260323240214042969271a0412170a194a9649764726342633210))).map Grid.toRows)
private def box10541_15_gram65_run0 : Option (Grid 12) := box10541_15_gram65_run0Rows.map Grid.ofRows
private theorem box10541_15_gram65_run0_eq : (box10541_15_gram63_right.bind (run row10541Orientation.signs 27 0x9130931093849084936290629271976198a02130726321439062613260323240214042969271a0412170a194a9649764726342633210)) = box10541_15_gram65_run0 := by decide +kernel

private theorem box10541_15_gram65_run : box10541_15_gram63_right.bind (run row10541Orientation.signs 27 0x9130931093849084936290629271976198a02130726321439062613260323240214042969271a0412170a194a9649764726342633210) = box10541_15_gram65_run0 :=
  box10541_15_gram65_run0_eq

def box10541_15_gram65 : Tree 12 := .close 27 0x9130931093849084936290629271976198a02130726321439062613260323240214042969271a0412170a194a9649764726342633210
private theorem box10541_15_gram65_checked : box10541_15_gram65.checkToFrom row10541Orientation.signs (fun _ => false) box10541_15_gram63_right = true :=
  Tree.checkToFrom_close_eq box10541_15_gram65_run (by decide +kernel)

def box10541_15_gram63 : Tree 12 := .split 4 0x2170743072637063 4 6 (-187221046937460) box10541_15_gram64 box10541_15_gram65
private theorem box10541_15_gram63_checked : box10541_15_gram63.checkToFrom row10541Orientation.signs (fun _ => false) box10541_15_gram62_left = true :=
  Tree.checkToFrom_split_eq box10541_15_gram63_run box10541_15_gram63_left_eq box10541_15_gram63_right_eq box10541_15_gram64_checked box10541_15_gram65_checked

private def box10541_15_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_15_gram62_right.bind (run row10541Orientation.signs 32 0x908490629271976198a09764726374a29062a04261326032927121703240429697647263426374a29271423132404296976474a2927142702170743070837263321087a32170a376726342637063a643))).map Grid.toRows)
private def box10541_15_gram66_run0 : Option (Grid 12) := box10541_15_gram66_run0Rows.map Grid.ofRows
private theorem box10541_15_gram66_run0_eq : (box10541_15_gram62_right.bind (run row10541Orientation.signs 32 0x908490629271976198a09764726374a29062a04261326032927121703240429697647263426374a29271423132404296976474a2927142702170743070837263321087a32170a376726342637063a643)) = box10541_15_gram66_run0 := by decide +kernel

private def box10541_15_gram66_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_15_gram66_run0.bind (run row10541Orientation.signs 8 0x908490629271976198a09764726374a2))).map Grid.toRows)
private def box10541_15_gram66_run32 : Option (Grid 12) := box10541_15_gram66_run32Rows.map Grid.ofRows
private theorem box10541_15_gram66_run32_eq : (box10541_15_gram66_run0.bind (run row10541Orientation.signs 8 0x908490629271976198a09764726374a2)) = box10541_15_gram66_run32 := by decide +kernel

private theorem box10541_15_gram66_run : box10541_15_gram62_right.bind (run row10541Orientation.signs 40 0x908490629271976198a09764726374a29062a04261326032927121703240429697647263426374a29271423132404296976474a2927142702170743070837263321087a32170a376726342637063a643) = box10541_15_gram66_run32 :=
  run_from_eq row10541Orientation.signs 32 8 0x908490629271976198a09764726374a29062a04261326032927121703240429697647263426374a29271423132404296976474a2927142702170743070837263321087a32170a376726342637063a643 box10541_15_gram66_run0_eq (box10541_15_gram66_run32_eq)

def box10541_15_gram66 : Tree 12 := .close 40 0x908490629271976198a09764726374a29062a04261326032927121703240429697647263426374a29271423132404296976474a2927142702170743070837263321087a32170a376726342637063a643
private theorem box10541_15_gram66_checked : box10541_15_gram66.checkToFrom row10541Orientation.signs (fun _ => false) box10541_15_gram62_right = true :=
  Tree.checkToFrom_close_eq box10541_15_gram66_run (by decide +kernel)

def box10541_15_gram62 : Tree 12 := .split 4 0xa964a64390414031 3 6 (142265425513499) box10541_15_gram63 box10541_15_gram66
private theorem box10541_15_gram62_checked : box10541_15_gram62.checkToFrom row10541Orientation.signs (fun _ => false) box10541_15_gram56_right = true :=
  Tree.checkToFrom_split_eq box10541_15_gram62_run box10541_15_gram62_left_eq box10541_15_gram62_right_eq box10541_15_gram63_checked box10541_15_gram66_checked

def box10541_15_gram56 : Tree 12 := .split 1 0x6194 3 4 (77154851588062) box10541_15_gram57 box10541_15_gram62
private theorem box10541_15_gram56_checked : box10541_15_gram56.checkToFrom row10541Orientation.signs (fun _ => false) box10541_15_gram55_left = true :=
  Tree.checkToFrom_split_eq box10541_15_gram56_run box10541_15_gram56_left_eq box10541_15_gram56_right_eq box10541_15_gram57_checked box10541_15_gram62_checked

private theorem box10541_15_gram67_run : box10541_15_gram55_right.bind (run row10541Orientation.signs 0 0x0) = box10541_15_gram55_right :=
  run_from_zero row10541Orientation.signs 0 box10541_15_gram55_right

private def box10541_15_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_15_gram55_right 0 0 3 4 (77154851588062) false).map Grid.toRows)
private def box10541_15_gram67_left : Option (Grid 12) := box10541_15_gram67_leftRows.map Grid.ofRows
private theorem box10541_15_gram67_left_eq : splitChild? row10541Orientation.signs box10541_15_gram55_right 0 0 3 4 (77154851588062) false = box10541_15_gram67_left := by decide +kernel

private def box10541_15_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_15_gram55_right 0 0 3 4 (77154851588062) true).map Grid.toRows)
private def box10541_15_gram67_right : Option (Grid 12) := box10541_15_gram67_rightRows.map Grid.ofRows
private theorem box10541_15_gram67_right_eq : splitChild? row10541Orientation.signs box10541_15_gram55_right 0 0 3 4 (77154851588062) true = box10541_15_gram67_right := by decide +kernel

private def box10541_15_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_15_gram67_left.bind (run row10541Orientation.signs 7 0x8043438080434380408380439341))).map Grid.toRows)
private def box10541_15_gram68_run0 : Option (Grid 12) := box10541_15_gram68_run0Rows.map Grid.ofRows
private theorem box10541_15_gram68_run0_eq : (box10541_15_gram67_left.bind (run row10541Orientation.signs 7 0x8043438080434380408380439341)) = box10541_15_gram68_run0 := by decide +kernel

private theorem box10541_15_gram68_run : box10541_15_gram67_left.bind (run row10541Orientation.signs 7 0x8043438080434380408380439341) = box10541_15_gram68_run0 :=
  box10541_15_gram68_run0_eq

private def box10541_15_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_15_gram68_run0 0 0 3 6 (142265425513499) false).map Grid.toRows)
private def box10541_15_gram68_left : Option (Grid 12) := box10541_15_gram68_leftRows.map Grid.ofRows
private theorem box10541_15_gram68_left_eq : splitChild? row10541Orientation.signs box10541_15_gram68_run0 0 0 3 6 (142265425513499) false = box10541_15_gram68_left := by decide +kernel

private def box10541_15_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_15_gram68_run0 0 0 3 6 (142265425513499) true).map Grid.toRows)
private def box10541_15_gram68_right : Option (Grid 12) := box10541_15_gram68_rightRows.map Grid.ofRows
private theorem box10541_15_gram68_right_eq : splitChild? row10541Orientation.signs box10541_15_gram68_run0 0 0 3 6 (142265425513499) true = box10541_15_gram68_right := by decide +kernel

private def box10541_15_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_15_gram68_left.bind (run row10541Orientation.signs 15 0x209660949084906298719271976121707260613097647063814360437430))).map Grid.toRows)
private def box10541_15_gram69_run0 : Option (Grid 12) := box10541_15_gram69_run0Rows.map Grid.ofRows
private theorem box10541_15_gram69_run0_eq : (box10541_15_gram68_left.bind (run row10541Orientation.signs 15 0x209660949084906298719271976121707260613097647063814360437430)) = box10541_15_gram69_run0 := by decide +kernel

private theorem box10541_15_gram69_run : box10541_15_gram68_left.bind (run row10541Orientation.signs 15 0x209660949084906298719271976121707260613097647063814360437430) = box10541_15_gram69_run0 :=
  box10541_15_gram69_run0_eq

def box10541_15_gram69 : Tree 12 := .close 15 0x209660949084906298719271976121707260613097647063814360437430
private theorem box10541_15_gram69_checked : box10541_15_gram69.checkToFrom row10541Orientation.signs (fun _ => false) box10541_15_gram68_left = true :=
  Tree.checkToFrom_close_eq box10541_15_gram69_run (by decide +kernel)

private def box10541_15_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_15_gram68_right.bind (run row10541Orientation.signs 24 0x913093109084936290629871927197613240214061304210429660439271438021709764607374637263706381437430))).map Grid.toRows)
private def box10541_15_gram70_run0 : Option (Grid 12) := box10541_15_gram70_run0Rows.map Grid.ofRows
private theorem box10541_15_gram70_run0_eq : (box10541_15_gram68_right.bind (run row10541Orientation.signs 24 0x913093109084936290629871927197613240214061304210429660439271438021709764607374637263706381437430)) = box10541_15_gram70_run0 := by decide +kernel

private theorem box10541_15_gram70_run : box10541_15_gram68_right.bind (run row10541Orientation.signs 24 0x913093109084936290629871927197613240214061304210429660439271438021709764607374637263706381437430) = box10541_15_gram70_run0 :=
  box10541_15_gram70_run0_eq

def box10541_15_gram70 : Tree 12 := .close 24 0x913093109084936290629871927197613240214061304210429660439271438021709764607374637263706381437430
private theorem box10541_15_gram70_checked : box10541_15_gram70.checkToFrom row10541Orientation.signs (fun _ => false) box10541_15_gram68_right = true :=
  Tree.checkToFrom_close_eq box10541_15_gram70_run (by decide +kernel)

def box10541_15_gram68 : Tree 12 := .split 7 0x8043438080434380408380439341 3 6 (142265425513499) box10541_15_gram69 box10541_15_gram70
private theorem box10541_15_gram68_checked : box10541_15_gram68.checkToFrom row10541Orientation.signs (fun _ => false) box10541_15_gram67_left = true :=
  Tree.checkToFrom_split_eq box10541_15_gram68_run box10541_15_gram68_left_eq box10541_15_gram68_right_eq box10541_15_gram69_checked box10541_15_gram70_checked

private def box10541_15_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_15_gram67_right.bind (run row10541Orientation.signs 4 0x9764743081434031))).map Grid.toRows)
private def box10541_15_gram71_run0 : Option (Grid 12) := box10541_15_gram71_run0Rows.map Grid.ofRows
private theorem box10541_15_gram71_run0_eq : (box10541_15_gram67_right.bind (run row10541Orientation.signs 4 0x9764743081434031)) = box10541_15_gram71_run0 := by decide +kernel

private theorem box10541_15_gram71_run : box10541_15_gram67_right.bind (run row10541Orientation.signs 4 0x9764743081434031) = box10541_15_gram71_run0 :=
  box10541_15_gram71_run0_eq

private def box10541_15_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_15_gram71_run0 0 0 3 6 (142265425513499) false).map Grid.toRows)
private def box10541_15_gram71_left : Option (Grid 12) := box10541_15_gram71_leftRows.map Grid.ofRows
private theorem box10541_15_gram71_left_eq : splitChild? row10541Orientation.signs box10541_15_gram71_run0 0 0 3 6 (142265425513499) false = box10541_15_gram71_left := by decide +kernel

private def box10541_15_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_15_gram71_run0 0 0 3 6 (142265425513499) true).map Grid.toRows)
private def box10541_15_gram71_right : Option (Grid 12) := box10541_15_gram71_rightRows.map Grid.ofRows
private theorem box10541_15_gram71_right_eq : splitChild? row10541Orientation.signs box10541_15_gram71_run0 0 0 3 6 (142265425513499) true = box10541_15_gram71_right := by decide +kernel

private def box10541_15_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_15_gram71_left.bind (run row10541Orientation.signs 32 0x9840809490849062927197619831213072639362613292713240613021304296726360436032927142313240213072634231324042104296976492712170743072637063))).map Grid.toRows)
private def box10541_15_gram72_run0 : Option (Grid 12) := box10541_15_gram72_run0Rows.map Grid.ofRows
private theorem box10541_15_gram72_run0_eq : (box10541_15_gram71_left.bind (run row10541Orientation.signs 32 0x9840809490849062927197619831213072639362613292713240613021304296726360436032927142313240213072634231324042104296976492712170743072637063)) = box10541_15_gram72_run0 := by decide +kernel

private def box10541_15_gram72_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_15_gram72_run0.bind (run row10541Orientation.signs 2 0x98408094))).map Grid.toRows)
private def box10541_15_gram72_run32 : Option (Grid 12) := box10541_15_gram72_run32Rows.map Grid.ofRows
private theorem box10541_15_gram72_run32_eq : (box10541_15_gram72_run0.bind (run row10541Orientation.signs 2 0x98408094)) = box10541_15_gram72_run32 := by decide +kernel

private theorem box10541_15_gram72_run : box10541_15_gram71_left.bind (run row10541Orientation.signs 34 0x9840809490849062927197619831213072639362613292713240613021304296726360436032927142313240213072634231324042104296976492712170743072637063) = box10541_15_gram72_run32 :=
  run_from_eq row10541Orientation.signs 32 2 0x9840809490849062927197619831213072639362613292713240613021304296726360436032927142313240213072634231324042104296976492712170743072637063 box10541_15_gram72_run0_eq (box10541_15_gram72_run32_eq)

def box10541_15_gram72 : Tree 12 := .close 34 0x9840809490849062927197619831213072639362613292713240613021304296726360436032927142313240213072634231324042104296976492712170743072637063
private theorem box10541_15_gram72_checked : box10541_15_gram72.checkToFrom row10541Orientation.signs (fun _ => false) box10541_15_gram71_left = true :=
  Tree.checkToFrom_close_eq box10541_15_gram72_run (by decide +kernel)

private def box10541_15_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_15_gram71_right.bind (run row10541Orientation.signs 29 0x97407430971090849062704292719761423197212170724061304296726321436132603292713240214042104296976492712170743072637063))).map Grid.toRows)
private def box10541_15_gram73_run0 : Option (Grid 12) := box10541_15_gram73_run0Rows.map Grid.ofRows
private theorem box10541_15_gram73_run0_eq : (box10541_15_gram71_right.bind (run row10541Orientation.signs 29 0x97407430971090849062704292719761423197212170724061304296726321436132603292713240214042104296976492712170743072637063)) = box10541_15_gram73_run0 := by decide +kernel

private theorem box10541_15_gram73_run : box10541_15_gram71_right.bind (run row10541Orientation.signs 29 0x97407430971090849062704292719761423197212170724061304296726321436132603292713240214042104296976492712170743072637063) = box10541_15_gram73_run0 :=
  box10541_15_gram73_run0_eq

def box10541_15_gram73 : Tree 12 := .close 29 0x97407430971090849062704292719761423197212170724061304296726321436132603292713240214042104296976492712170743072637063
private theorem box10541_15_gram73_checked : box10541_15_gram73.checkToFrom row10541Orientation.signs (fun _ => false) box10541_15_gram71_right = true :=
  Tree.checkToFrom_close_eq box10541_15_gram73_run (by decide +kernel)

def box10541_15_gram71 : Tree 12 := .split 4 0x9764743081434031 3 6 (142265425513499) box10541_15_gram72 box10541_15_gram73
private theorem box10541_15_gram71_checked : box10541_15_gram71.checkToFrom row10541Orientation.signs (fun _ => false) box10541_15_gram67_right = true :=
  Tree.checkToFrom_split_eq box10541_15_gram71_run box10541_15_gram71_left_eq box10541_15_gram71_right_eq box10541_15_gram72_checked box10541_15_gram73_checked

def box10541_15_gram67 : Tree 12 := .split 0 0x0 3 4 (77154851588062) box10541_15_gram68 box10541_15_gram71
private theorem box10541_15_gram67_checked : box10541_15_gram67.checkToFrom row10541Orientation.signs (fun _ => false) box10541_15_gram55_right = true :=
  Tree.checkToFrom_split_eq box10541_15_gram67_run box10541_15_gram67_left_eq box10541_15_gram67_right_eq box10541_15_gram68_checked box10541_15_gram71_checked

def box10541_15_gram55 : Tree 12 := .split 1 0x7063 4 6 (-164743236225480) box10541_15_gram56 box10541_15_gram67
private theorem box10541_15_gram55_checked : box10541_15_gram55.checkToFrom row10541Orientation.signs (fun _ => false) box10541_15_gram54_left = true :=
  Tree.checkToFrom_split_eq box10541_15_gram55_run box10541_15_gram55_left_eq box10541_15_gram55_right_eq box10541_15_gram56_checked box10541_15_gram67_checked

private def box10541_15_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_15_gram54_right.bind (run row10541Orientation.signs 7 0x32102130321021303276a0737063))).map Grid.toRows)
private def box10541_15_gram74_run0 : Option (Grid 12) := box10541_15_gram74_run0Rows.map Grid.ofRows
private theorem box10541_15_gram74_run0_eq : (box10541_15_gram54_right.bind (run row10541Orientation.signs 7 0x32102130321021303276a0737063)) = box10541_15_gram74_run0 := by decide +kernel

private theorem box10541_15_gram74_run : box10541_15_gram54_right.bind (run row10541Orientation.signs 7 0x32102130321021303276a0737063) = box10541_15_gram74_run0 :=
  box10541_15_gram74_run0_eq

private def box10541_15_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_15_gram74_run0 0 0 4 6 (-164584079140733) false).map Grid.toRows)
private def box10541_15_gram74_left : Option (Grid 12) := box10541_15_gram74_leftRows.map Grid.ofRows
private theorem box10541_15_gram74_left_eq : splitChild? row10541Orientation.signs box10541_15_gram74_run0 0 0 4 6 (-164584079140733) false = box10541_15_gram74_left := by decide +kernel

private def box10541_15_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_15_gram74_run0 0 0 4 6 (-164584079140733) true).map Grid.toRows)
private def box10541_15_gram74_right : Option (Grid 12) := box10541_15_gram74_rightRows.map Grid.ofRows
private theorem box10541_15_gram74_right_eq : splitChild? row10541Orientation.signs box10541_15_gram74_run0 0 0 4 6 (-164584079140733) true = box10541_15_gram74_right := by decide +kernel

private def box10541_15_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_15_gram74_left.bind (run row10541Orientation.signs 12 0x42a082414031438060734263814340314380403143806194))).map Grid.toRows)
private def box10541_15_gram75_run0 : Option (Grid 12) := box10541_15_gram75_run0Rows.map Grid.ofRows
private theorem box10541_15_gram75_run0_eq : (box10541_15_gram74_left.bind (run row10541Orientation.signs 12 0x42a082414031438060734263814340314380403143806194)) = box10541_15_gram75_run0 := by decide +kernel

private theorem box10541_15_gram75_run : box10541_15_gram74_left.bind (run row10541Orientation.signs 12 0x42a082414031438060734263814340314380403143806194) = box10541_15_gram75_run0 :=
  box10541_15_gram75_run0_eq

private def box10541_15_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_15_gram75_run0 0 0 3 4 (77288179407964) false).map Grid.toRows)
private def box10541_15_gram75_left : Option (Grid 12) := box10541_15_gram75_leftRows.map Grid.ofRows
private theorem box10541_15_gram75_left_eq : splitChild? row10541Orientation.signs box10541_15_gram75_run0 0 0 3 4 (77288179407964) false = box10541_15_gram75_left := by decide +kernel

private def box10541_15_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_15_gram75_run0 0 0 3 4 (77288179407964) true).map Grid.toRows)
private def box10541_15_gram75_right : Option (Grid 12) := box10541_15_gram75_rightRows.map Grid.ofRows
private theorem box10541_15_gram75_right_eq : splitChild? row10541Orientation.signs box10541_15_gram75_run0 0 0 3 4 (77288179407964) true = box10541_15_gram75_right := by decide +kernel

private def box10541_15_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_15_gram75_left.bind (run row10541Orientation.signs 32 0x72919271976197212170724074306130429697646073726342637063614392717261438032407430643042306130213072a863a74263a6438043823142a043803240408381438043))).map Grid.toRows)
private def box10541_15_gram76_run0 : Option (Grid 12) := box10541_15_gram76_run0Rows.map Grid.ofRows
private theorem box10541_15_gram76_run0_eq : (box10541_15_gram75_left.bind (run row10541Orientation.signs 32 0x72919271976197212170724074306130429697646073726342637063614392717261438032407430643042306130213072a863a74263a6438043823142a043803240408381438043)) = box10541_15_gram76_run0 := by decide +kernel

private def box10541_15_gram76_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_15_gram76_run0.bind (run row10541Orientation.signs 4 0x7291927197619721))).map Grid.toRows)
private def box10541_15_gram76_run32 : Option (Grid 12) := box10541_15_gram76_run32Rows.map Grid.ofRows
private theorem box10541_15_gram76_run32_eq : (box10541_15_gram76_run0.bind (run row10541Orientation.signs 4 0x7291927197619721)) = box10541_15_gram76_run32 := by decide +kernel

private theorem box10541_15_gram76_run : box10541_15_gram75_left.bind (run row10541Orientation.signs 36 0x72919271976197212170724074306130429697646073726342637063614392717261438032407430643042306130213072a863a74263a6438043823142a043803240408381438043) = box10541_15_gram76_run32 :=
  run_from_eq row10541Orientation.signs 32 4 0x72919271976197212170724074306130429697646073726342637063614392717261438032407430643042306130213072a863a74263a6438043823142a043803240408381438043 box10541_15_gram76_run0_eq (box10541_15_gram76_run32_eq)

def box10541_15_gram76 : Tree 12 := .close 36 0x72919271976197212170724074306130429697646073726342637063614392717261438032407430643042306130213072a863a74263a6438043823142a043803240408381438043
private theorem box10541_15_gram76_checked : box10541_15_gram76.checkToFrom row10541Orientation.signs (fun _ => false) box10541_15_gram75_left = true :=
  Tree.checkToFrom_close_eq box10541_15_gram76_run (by decide +kernel)

private def box10541_15_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_15_gram75_right.bind (run row10541Orientation.signs 2 0x63a7a643))).map Grid.toRows)
private def box10541_15_gram77_run0 : Option (Grid 12) := box10541_15_gram77_run0Rows.map Grid.ofRows
private theorem box10541_15_gram77_run0_eq : (box10541_15_gram75_right.bind (run row10541Orientation.signs 2 0x63a7a643)) = box10541_15_gram77_run0 := by decide +kernel

private theorem box10541_15_gram77_run : box10541_15_gram75_right.bind (run row10541Orientation.signs 2 0x63a7a643) = box10541_15_gram77_run0 :=
  box10541_15_gram77_run0_eq

def box10541_15_gram77 : Tree 12 := .close 2 0x63a7a643
private theorem box10541_15_gram77_checked : box10541_15_gram77.checkToFrom row10541Orientation.signs (fun _ => false) box10541_15_gram75_right = true :=
  Tree.checkToFrom_close_eq box10541_15_gram77_run (by decide +kernel)

def box10541_15_gram75 : Tree 12 := .split 12 0x42a082414031438060734263814340314380403143806194 3 4 (77288179407964) box10541_15_gram76 box10541_15_gram77
private theorem box10541_15_gram75_checked : box10541_15_gram75.checkToFrom row10541Orientation.signs (fun _ => false) box10541_15_gram74_left = true :=
  Tree.checkToFrom_split_eq box10541_15_gram75_run box10541_15_gram75_left_eq box10541_15_gram75_right_eq box10541_15_gram76_checked box10541_15_gram77_checked

private theorem box10541_15_gram78_run : box10541_15_gram74_right.bind (run row10541Orientation.signs 0 0x0) = box10541_15_gram74_right :=
  run_from_zero row10541Orientation.signs 0 box10541_15_gram74_right

private def box10541_15_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_15_gram74_right 0 0 3 4 (77271748053273) false).map Grid.toRows)
private def box10541_15_gram78_left : Option (Grid 12) := box10541_15_gram78_leftRows.map Grid.ofRows
private theorem box10541_15_gram78_left_eq : splitChild? row10541Orientation.signs box10541_15_gram74_right 0 0 3 4 (77271748053273) false = box10541_15_gram78_left := by decide +kernel

private def box10541_15_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_15_gram74_right 0 0 3 4 (77271748053273) true).map Grid.toRows)
private def box10541_15_gram78_right : Option (Grid 12) := box10541_15_gram78_rightRows.map Grid.ofRows
private theorem box10541_15_gram78_right_eq : splitChild? row10541Orientation.signs box10541_15_gram74_right 0 0 3 4 (77271748053273) true = box10541_15_gram78_right := by decide +kernel

private def box10541_15_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_15_gram78_left.bind (run row10541Orientation.signs 32 0x90439372936290627291927197617261972193217240324072302130632061206132603242313240214042969271213072a89764823132407430824142a0438042104083814380439341))).map Grid.toRows)
private def box10541_15_gram79_run0 : Option (Grid 12) := box10541_15_gram79_run0Rows.map Grid.ofRows
private theorem box10541_15_gram79_run0_eq : (box10541_15_gram78_left.bind (run row10541Orientation.signs 32 0x90439372936290627291927197617261972193217240324072302130632061206132603242313240214042969271213072a89764823132407430824142a0438042104083814380439341)) = box10541_15_gram79_run0 := by decide +kernel

private def box10541_15_gram79_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_15_gram79_run0.bind (run row10541Orientation.signs 5 0x90439372936290627291))).map Grid.toRows)
private def box10541_15_gram79_run32 : Option (Grid 12) := box10541_15_gram79_run32Rows.map Grid.ofRows
private theorem box10541_15_gram79_run32_eq : (box10541_15_gram79_run0.bind (run row10541Orientation.signs 5 0x90439372936290627291)) = box10541_15_gram79_run32 := by decide +kernel

private theorem box10541_15_gram79_run : box10541_15_gram78_left.bind (run row10541Orientation.signs 37 0x90439372936290627291927197617261972193217240324072302130632061206132603242313240214042969271213072a89764823132407430824142a0438042104083814380439341) = box10541_15_gram79_run32 :=
  run_from_eq row10541Orientation.signs 32 5 0x90439372936290627291927197617261972193217240324072302130632061206132603242313240214042969271213072a89764823132407430824142a0438042104083814380439341 box10541_15_gram79_run0_eq (box10541_15_gram79_run32_eq)

def box10541_15_gram79 : Tree 12 := .close 37 0x90439372936290627291927197617261972193217240324072302130632061206132603242313240214042969271213072a89764823132407430824142a0438042104083814380439341
private theorem box10541_15_gram79_checked : box10541_15_gram79.checkToFrom row10541Orientation.signs (fun _ => false) box10541_15_gram78_left = true :=
  Tree.checkToFrom_close_eq box10541_15_gram79_run (by decide +kernel)

private def box10541_15_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_15_gram78_right.bind (run row10541Orientation.signs 5 0x97647430421090414031))).map Grid.toRows)
private def box10541_15_gram80_run0 : Option (Grid 12) := box10541_15_gram80_run0Rows.map Grid.ofRows
private theorem box10541_15_gram80_run0_eq : (box10541_15_gram78_right.bind (run row10541Orientation.signs 5 0x97647430421090414031)) = box10541_15_gram80_run0 := by decide +kernel

private theorem box10541_15_gram80_run : box10541_15_gram78_right.bind (run row10541Orientation.signs 5 0x97647430421090414031) = box10541_15_gram80_run0 :=
  box10541_15_gram80_run0_eq

private def box10541_15_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_15_gram80_run0 0 0 3 6 (187221046937459) false).map Grid.toRows)
private def box10541_15_gram80_left : Option (Grid 12) := box10541_15_gram80_leftRows.map Grid.ofRows
private theorem box10541_15_gram80_left_eq : splitChild? row10541Orientation.signs box10541_15_gram80_run0 0 0 3 6 (187221046937459) false = box10541_15_gram80_left := by decide +kernel

private def box10541_15_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_15_gram80_run0 0 0 3 6 (187221046937459) true).map Grid.toRows)
private def box10541_15_gram80_right : Option (Grid 12) := box10541_15_gram80_rightRows.map Grid.ofRows
private theorem box10541_15_gram80_right_eq : splitChild? row10541Orientation.signs box10541_15_gram80_run0 0 0 3 6 (187221046937459) true = box10541_15_gram80_right := by decide +kernel

private def box10541_15_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_15_gram80_left.bind (run row10541Orientation.signs 19 0x9642643292714231217097407240324074204296976474a29062927142702170743072637063))).map Grid.toRows)
private def box10541_15_gram81_run0 : Option (Grid 12) := box10541_15_gram81_run0Rows.map Grid.ofRows
private theorem box10541_15_gram81_run0_eq : (box10541_15_gram80_left.bind (run row10541Orientation.signs 19 0x9642643292714231217097407240324074204296976474a29062927142702170743072637063)) = box10541_15_gram81_run0 := by decide +kernel

private theorem box10541_15_gram81_run : box10541_15_gram80_left.bind (run row10541Orientation.signs 19 0x9642643292714231217097407240324074204296976474a29062927142702170743072637063) = box10541_15_gram81_run0 :=
  box10541_15_gram81_run0_eq

def box10541_15_gram81 : Tree 12 := .close 19 0x9642643292714231217097407240324074204296976474a29062927142702170743072637063
private theorem box10541_15_gram81_checked : box10541_15_gram81.checkToFrom row10541Orientation.signs (fun _ => false) box10541_15_gram80_left = true :=
  Tree.checkToFrom_close_eq box10541_15_gram81_run (by decide +kernel)

private def box10541_15_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_15_gram80_right.bind (run row10541Orientation.signs 16 0x74a2749272919271976172619721726074304230713061302130327660737063))).map Grid.toRows)
private def box10541_15_gram82_run0 : Option (Grid 12) := box10541_15_gram82_run0Rows.map Grid.ofRows
private theorem box10541_15_gram82_run0_eq : (box10541_15_gram80_right.bind (run row10541Orientation.signs 16 0x74a2749272919271976172619721726074304230713061302130327660737063)) = box10541_15_gram82_run0 := by decide +kernel

private theorem box10541_15_gram82_run : box10541_15_gram80_right.bind (run row10541Orientation.signs 16 0x74a2749272919271976172619721726074304230713061302130327660737063) = box10541_15_gram82_run0 :=
  box10541_15_gram82_run0_eq

def box10541_15_gram82 : Tree 12 := .close 16 0x74a2749272919271976172619721726074304230713061302130327660737063
private theorem box10541_15_gram82_checked : box10541_15_gram82.checkToFrom row10541Orientation.signs (fun _ => false) box10541_15_gram80_right = true :=
  Tree.checkToFrom_close_eq box10541_15_gram82_run (by decide +kernel)

def box10541_15_gram80 : Tree 12 := .split 5 0x97647430421090414031 3 6 (187221046937459) box10541_15_gram81 box10541_15_gram82
private theorem box10541_15_gram80_checked : box10541_15_gram80.checkToFrom row10541Orientation.signs (fun _ => false) box10541_15_gram78_right = true :=
  Tree.checkToFrom_split_eq box10541_15_gram80_run box10541_15_gram80_left_eq box10541_15_gram80_right_eq box10541_15_gram81_checked box10541_15_gram82_checked

def box10541_15_gram78 : Tree 12 := .split 0 0x0 3 4 (77271748053273) box10541_15_gram79 box10541_15_gram80
private theorem box10541_15_gram78_checked : box10541_15_gram78.checkToFrom row10541Orientation.signs (fun _ => false) box10541_15_gram74_right = true :=
  Tree.checkToFrom_split_eq box10541_15_gram78_run box10541_15_gram78_left_eq box10541_15_gram78_right_eq box10541_15_gram79_checked box10541_15_gram80_checked

def box10541_15_gram74 : Tree 12 := .split 7 0x32102130321021303276a0737063 4 6 (-164584079140733) box10541_15_gram75 box10541_15_gram78
private theorem box10541_15_gram74_checked : box10541_15_gram74.checkToFrom row10541Orientation.signs (fun _ => false) box10541_15_gram54_right = true :=
  Tree.checkToFrom_split_eq box10541_15_gram74_run box10541_15_gram74_left_eq box10541_15_gram74_right_eq box10541_15_gram75_checked box10541_15_gram78_checked

def box10541_15_gram54 : Tree 12 := .split 0 0x0 3 6 (164743236225479) box10541_15_gram55 box10541_15_gram74
private theorem box10541_15_gram54_checked : box10541_15_gram54.checkToFrom row10541Orientation.signs (fun _ => false) box10541_15_gram53_left = true :=
  Tree.checkToFrom_split_eq box10541_15_gram54_run box10541_15_gram54_left_eq box10541_15_gram54_right_eq box10541_15_gram55_checked box10541_15_gram74_checked

private def box10541_15_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_15_gram53_right.bind (run row10541Orientation.signs 32 0xa0424231403142a032402130431087a3a0424231403132402130431042a03240a342a042423142a032402130a0424231403142a0324021304310a043a0424231403132402130431042314031324021304310403143104210403143104031431042a34031))).map Grid.toRows)
private def box10541_15_gram83_run0 : Option (Grid 12) := box10541_15_gram83_run0Rows.map Grid.ofRows
private theorem box10541_15_gram83_run0_eq : (box10541_15_gram53_right.bind (run row10541Orientation.signs 32 0xa0424231403142a032402130431087a3a0424231403132402130431042a03240a342a042423142a032402130a0424231403142a0324021304310a043a0424231403132402130431042314031324021304310403143104210403143104031431042a34031)) = box10541_15_gram83_run0 := by decide +kernel

private def box10541_15_gram83_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_15_gram83_run0.bind (run row10541Orientation.signs 18 0xa0424231403142a032402130431087a3a0424231403132402130431042a03240a342a042))).map Grid.toRows)
private def box10541_15_gram83_run32 : Option (Grid 12) := box10541_15_gram83_run32Rows.map Grid.ofRows
private theorem box10541_15_gram83_run32_eq : (box10541_15_gram83_run0.bind (run row10541Orientation.signs 18 0xa0424231403142a032402130431087a3a0424231403132402130431042a03240a342a042)) = box10541_15_gram83_run32 := by decide +kernel

private theorem box10541_15_gram83_run : box10541_15_gram53_right.bind (run row10541Orientation.signs 50 0xa0424231403142a032402130431087a3a0424231403132402130431042a03240a342a042423142a032402130a0424231403142a0324021304310a043a0424231403132402130431042314031324021304310403143104210403143104031431042a34031) = box10541_15_gram83_run32 :=
  run_from_eq row10541Orientation.signs 32 18 0xa0424231403142a032402130431087a3a0424231403132402130431042a03240a342a042423142a032402130a0424231403142a0324021304310a043a0424231403132402130431042314031324021304310403143104210403143104031431042a34031 box10541_15_gram83_run0_eq (box10541_15_gram83_run32_eq)

private def box10541_15_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_15_gram83_run32 0 0 3 6 (164743236225479) false).map Grid.toRows)
private def box10541_15_gram83_left : Option (Grid 12) := box10541_15_gram83_leftRows.map Grid.ofRows
private theorem box10541_15_gram83_left_eq : splitChild? row10541Orientation.signs box10541_15_gram83_run32 0 0 3 6 (164743236225479) false = box10541_15_gram83_left := by decide +kernel

private def box10541_15_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_15_gram83_run32 0 0 3 6 (164743236225479) true).map Grid.toRows)
private def box10541_15_gram83_right : Option (Grid 12) := box10541_15_gram83_rightRows.map Grid.ofRows
private theorem box10541_15_gram83_right_eq : splitChild? row10541Orientation.signs box10541_15_gram83_run32 0 0 3 6 (164743236225479) true = box10541_15_gram83_right := by decide +kernel

private def box10541_15_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_15_gram83_left.bind (run row10541Orientation.signs 13 0x324070837263706381432143a04380436032423142a032402130))).map Grid.toRows)
private def box10541_15_gram84_run0 : Option (Grid 12) := box10541_15_gram84_run0Rows.map Grid.ofRows
private theorem box10541_15_gram84_run0_eq : (box10541_15_gram83_left.bind (run row10541Orientation.signs 13 0x324070837263706381432143a04380436032423142a032402130)) = box10541_15_gram84_run0 := by decide +kernel

private theorem box10541_15_gram84_run : box10541_15_gram83_left.bind (run row10541Orientation.signs 13 0x324070837263706381432143a04380436032423142a032402130) = box10541_15_gram84_run0 :=
  box10541_15_gram84_run0_eq

private def box10541_15_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_15_gram84_run0 0 0 4 6 (-164743236225480) false).map Grid.toRows)
private def box10541_15_gram84_left : Option (Grid 12) := box10541_15_gram84_leftRows.map Grid.ofRows
private theorem box10541_15_gram84_left_eq : splitChild? row10541Orientation.signs box10541_15_gram84_run0 0 0 4 6 (-164743236225480) false = box10541_15_gram84_left := by decide +kernel

private def box10541_15_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_15_gram84_run0 0 0 4 6 (-164743236225480) true).map Grid.toRows)
private def box10541_15_gram84_right : Option (Grid 12) := box10541_15_gram84_rightRows.map Grid.ofRows
private theorem box10541_15_gram84_right_eq : splitChild? row10541Orientation.signs box10541_15_gram84_run0 0 0 4 6 (-164743236225480) true = box10541_15_gram84_right := by decide +kernel

private def box10541_15_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_15_gram84_left.bind (run row10541Orientation.signs 10 0x90849062987192719761976474a2613261407430))).map Grid.toRows)
private def box10541_15_gram85_run0 : Option (Grid 12) := box10541_15_gram85_run0Rows.map Grid.ofRows
private theorem box10541_15_gram85_run0_eq : (box10541_15_gram84_left.bind (run row10541Orientation.signs 10 0x90849062987192719761976474a2613261407430)) = box10541_15_gram85_run0 := by decide +kernel

private theorem box10541_15_gram85_run : box10541_15_gram84_left.bind (run row10541Orientation.signs 10 0x90849062987192719761976474a2613261407430) = box10541_15_gram85_run0 :=
  box10541_15_gram85_run0_eq

def box10541_15_gram85 : Tree 12 := .close 10 0x90849062987192719761976474a2613261407430
private theorem box10541_15_gram85_checked : box10541_15_gram85.checkToFrom row10541Orientation.signs (fun _ => false) box10541_15_gram84_left = true :=
  Tree.checkToFrom_close_eq box10541_15_gram85_run (by decide +kernel)

private def box10541_15_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_15_gram84_right.bind (run row10541Orientation.signs 23 0x90849062987192719761724061402140642042969274976487a3726374a2a342604261329271423142a074302130))).map Grid.toRows)
private def box10541_15_gram86_run0 : Option (Grid 12) := box10541_15_gram86_run0Rows.map Grid.ofRows
private theorem box10541_15_gram86_run0_eq : (box10541_15_gram84_right.bind (run row10541Orientation.signs 23 0x90849062987192719761724061402140642042969274976487a3726374a2a342604261329271423142a074302130)) = box10541_15_gram86_run0 := by decide +kernel

private theorem box10541_15_gram86_run : box10541_15_gram84_right.bind (run row10541Orientation.signs 23 0x90849062987192719761724061402140642042969274976487a3726374a2a342604261329271423142a074302130) = box10541_15_gram86_run0 :=
  box10541_15_gram86_run0_eq

def box10541_15_gram86 : Tree 12 := .close 23 0x90849062987192719761724061402140642042969274976487a3726374a2a342604261329271423142a074302130
private theorem box10541_15_gram86_checked : box10541_15_gram86.checkToFrom row10541Orientation.signs (fun _ => false) box10541_15_gram84_right = true :=
  Tree.checkToFrom_close_eq box10541_15_gram86_run (by decide +kernel)

def box10541_15_gram84 : Tree 12 := .split 13 0x324070837263706381432143a04380436032423142a032402130 4 6 (-164743236225480) box10541_15_gram85 box10541_15_gram86
private theorem box10541_15_gram84_checked : box10541_15_gram84.checkToFrom row10541Orientation.signs (fun _ => false) box10541_15_gram83_left = true :=
  Tree.checkToFrom_split_eq box10541_15_gram84_run box10541_15_gram84_left_eq box10541_15_gram84_right_eq box10541_15_gram85_checked box10541_15_gram86_checked

private def box10541_15_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_15_gram83_right.bind (run row10541Orientation.signs 28 0x7294976442a374a2a34264324231972142a07240324021407430723042302130327670837063a0438043a0424231403142a0324021304310))).map Grid.toRows)
private def box10541_15_gram87_run0 : Option (Grid 12) := box10541_15_gram87_run0Rows.map Grid.ofRows
private theorem box10541_15_gram87_run0_eq : (box10541_15_gram83_right.bind (run row10541Orientation.signs 28 0x7294976442a374a2a34264324231972142a07240324021407430723042302130327670837063a0438043a0424231403142a0324021304310)) = box10541_15_gram87_run0 := by decide +kernel

private theorem box10541_15_gram87_run : box10541_15_gram83_right.bind (run row10541Orientation.signs 28 0x7294976442a374a2a34264324231972142a07240324021407430723042302130327670837063a0438043a0424231403142a0324021304310) = box10541_15_gram87_run0 :=
  box10541_15_gram87_run0_eq

def box10541_15_gram87 : Tree 12 := .close 28 0x7294976442a374a2a34264324231972142a07240324021407430723042302130327670837063a0438043a0424231403142a0324021304310
private theorem box10541_15_gram87_checked : box10541_15_gram87.checkToFrom row10541Orientation.signs (fun _ => false) box10541_15_gram83_right = true :=
  Tree.checkToFrom_close_eq box10541_15_gram87_run (by decide +kernel)

def box10541_15_gram83 : Tree 12 := .split 50 0xa0424231403142a032402130431087a3a0424231403132402130431042a03240a342a042423142a032402130a0424231403142a0324021304310a043a0424231403132402130431042314031324021304310403143104210403143104031431042a34031 3 6 (164743236225479) box10541_15_gram84 box10541_15_gram87
private theorem box10541_15_gram83_checked : box10541_15_gram83.checkToFrom row10541Orientation.signs (fun _ => false) box10541_15_gram53_right = true :=
  Tree.checkToFrom_split_eq box10541_15_gram83_run box10541_15_gram83_left_eq box10541_15_gram83_right_eq box10541_15_gram84_checked box10541_15_gram87_checked

def box10541_15_gram53 : Tree 12 := .split 0 0x0 3 4 (101006883574646) box10541_15_gram54 box10541_15_gram83
private theorem box10541_15_gram53_checked : box10541_15_gram53.checkToFrom row10541Orientation.signs (fun _ => false) box10541_15_gram52_left = true :=
  Tree.checkToFrom_split_eq box10541_15_gram53_run box10541_15_gram53_left_eq box10541_15_gram53_right_eq box10541_15_gram54_checked box10541_15_gram83_checked

private def box10541_15_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_15_gram52_right.bind (run row10541Orientation.signs 4 0x4310403143804031))).map Grid.toRows)
private def box10541_15_gram88_run0 : Option (Grid 12) := box10541_15_gram88_run0Rows.map Grid.ofRows
private theorem box10541_15_gram88_run0_eq : (box10541_15_gram52_right.bind (run row10541Orientation.signs 4 0x4310403143804031)) = box10541_15_gram88_run0 := by decide +kernel

private theorem box10541_15_gram88_run : box10541_15_gram52_right.bind (run row10541Orientation.signs 4 0x4310403143804031) = box10541_15_gram88_run0 :=
  box10541_15_gram88_run0_eq

private def box10541_15_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_15_gram88_run0 0 0 3 4 (101006883574646) false).map Grid.toRows)
private def box10541_15_gram88_left : Option (Grid 12) := box10541_15_gram88_leftRows.map Grid.ofRows
private theorem box10541_15_gram88_left_eq : splitChild? row10541Orientation.signs box10541_15_gram88_run0 0 0 3 4 (101006883574646) false = box10541_15_gram88_left := by decide +kernel

private def box10541_15_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_15_gram88_run0 0 0 3 4 (101006883574646) true).map Grid.toRows)
private def box10541_15_gram88_right : Option (Grid 12) := box10541_15_gram88_rightRows.map Grid.ofRows
private theorem box10541_15_gram88_right_eq : splitChild? row10541Orientation.signs box10541_15_gram88_run0 0 0 3 4 (101006883574646) true = box10541_15_gram88_right := by decide +kernel

private def box10541_15_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_15_gram88_left.bind (run row10541Orientation.signs 6 0x403143804031438040314380))).map Grid.toRows)
private def box10541_15_gram89_run0 : Option (Grid 12) := box10541_15_gram89_run0Rows.map Grid.ofRows
private theorem box10541_15_gram89_run0_eq : (box10541_15_gram88_left.bind (run row10541Orientation.signs 6 0x403143804031438040314380)) = box10541_15_gram89_run0 := by decide +kernel

private theorem box10541_15_gram89_run : box10541_15_gram88_left.bind (run row10541Orientation.signs 6 0x403143804031438040314380) = box10541_15_gram89_run0 :=
  box10541_15_gram89_run0_eq

private def box10541_15_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_15_gram89_run0 0 0 3 6 (164743236225479) false).map Grid.toRows)
private def box10541_15_gram89_left : Option (Grid 12) := box10541_15_gram89_leftRows.map Grid.ofRows
private theorem box10541_15_gram89_left_eq : splitChild? row10541Orientation.signs box10541_15_gram89_run0 0 0 3 6 (164743236225479) false = box10541_15_gram89_left := by decide +kernel

private def box10541_15_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_15_gram89_run0 0 0 3 6 (164743236225479) true).map Grid.toRows)
private def box10541_15_gram89_right : Option (Grid 12) := box10541_15_gram89_rightRows.map Grid.ofRows
private theorem box10541_15_gram89_right_eq : splitChild? row10541Orientation.signs box10541_15_gram89_run0 0 0 3 6 (164743236225479) true = box10541_15_gram89_right := by decide +kernel

private def box10541_15_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_15_gram89_left.bind (run row10541Orientation.signs 3 0x726370636043))).map Grid.toRows)
private def box10541_15_gram90_run0 : Option (Grid 12) := box10541_15_gram90_run0Rows.map Grid.ofRows
private theorem box10541_15_gram90_run0_eq : (box10541_15_gram89_left.bind (run row10541Orientation.signs 3 0x726370636043)) = box10541_15_gram90_run0 := by decide +kernel

private theorem box10541_15_gram90_run : box10541_15_gram89_left.bind (run row10541Orientation.signs 3 0x726370636043) = box10541_15_gram90_run0 :=
  box10541_15_gram90_run0_eq

private def box10541_15_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_15_gram90_run0 0 0 4 6 (-89863107140470) false).map Grid.toRows)
private def box10541_15_gram90_left : Option (Grid 12) := box10541_15_gram90_leftRows.map Grid.ofRows
private theorem box10541_15_gram90_left_eq : splitChild? row10541Orientation.signs box10541_15_gram90_run0 0 0 4 6 (-89863107140470) false = box10541_15_gram90_left := by decide +kernel

private def box10541_15_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_15_gram90_run0 0 0 4 6 (-89863107140470) true).map Grid.toRows)
private def box10541_15_gram90_right : Option (Grid 12) := box10541_15_gram90_rightRows.map Grid.ofRows
private theorem box10541_15_gram90_right_eq : splitChild? row10541Orientation.signs box10541_15_gram90_run0 0 0 4 6 (-89863107140470) true = box10541_15_gram90_right := by decide +kernel

private theorem box10541_15_gram91_run : box10541_15_gram90_left.bind (run row10541Orientation.signs 0 0x0) = box10541_15_gram90_left :=
  run_from_zero row10541Orientation.signs 0 box10541_15_gram90_left

private def box10541_15_gram91_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_15_gram90_left 0 0 3 4 (77154851588062) false).map Grid.toRows)
private def box10541_15_gram91_left : Option (Grid 12) := box10541_15_gram91_leftRows.map Grid.ofRows
private theorem box10541_15_gram91_left_eq : splitChild? row10541Orientation.signs box10541_15_gram90_left 0 0 3 4 (77154851588062) false = box10541_15_gram91_left := by decide +kernel

private def box10541_15_gram91_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_15_gram90_left 0 0 3 4 (77154851588062) true).map Grid.toRows)
private def box10541_15_gram91_right : Option (Grid 12) := box10541_15_gram91_rightRows.map Grid.ofRows
private theorem box10541_15_gram91_right_eq : splitChild? row10541Orientation.signs box10541_15_gram90_left 0 0 3 4 (77154851588062) true = box10541_15_gram91_right := by decide +kernel

private def box10541_15_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_15_gram91_left.bind (run row10541Orientation.signs 3 0x643040836043))).map Grid.toRows)
private def box10541_15_gram92_run0 : Option (Grid 12) := box10541_15_gram92_run0Rows.map Grid.ofRows
private theorem box10541_15_gram92_run0_eq : (box10541_15_gram91_left.bind (run row10541Orientation.signs 3 0x643040836043)) = box10541_15_gram92_run0 := by decide +kernel

private theorem box10541_15_gram92_run : box10541_15_gram91_left.bind (run row10541Orientation.signs 3 0x643040836043) = box10541_15_gram92_run0 :=
  box10541_15_gram92_run0_eq

def box10541_15_gram92 : Tree 12 := .close 3 0x643040836043
private theorem box10541_15_gram92_checked : box10541_15_gram92.checkToFrom row10541Orientation.signs (fun _ => false) box10541_15_gram91_left = true :=
  Tree.checkToFrom_close_eq box10541_15_gram92_run (by decide +kernel)

private def box10541_15_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_15_gram91_right.bind (run row10541Orientation.signs 20 0x74307420429670647463726342637063604392719761326063407430643061309764604340317430))).map Grid.toRows)
private def box10541_15_gram93_run0 : Option (Grid 12) := box10541_15_gram93_run0Rows.map Grid.ofRows
private theorem box10541_15_gram93_run0_eq : (box10541_15_gram91_right.bind (run row10541Orientation.signs 20 0x74307420429670647463726342637063604392719761326063407430643061309764604340317430)) = box10541_15_gram93_run0 := by decide +kernel

private theorem box10541_15_gram93_run : box10541_15_gram91_right.bind (run row10541Orientation.signs 20 0x74307420429670647463726342637063604392719761326063407430643061309764604340317430) = box10541_15_gram93_run0 :=
  box10541_15_gram93_run0_eq

def box10541_15_gram93 : Tree 12 := .close 20 0x74307420429670647463726342637063604392719761326063407430643061309764604340317430
private theorem box10541_15_gram93_checked : box10541_15_gram93.checkToFrom row10541Orientation.signs (fun _ => false) box10541_15_gram91_right = true :=
  Tree.checkToFrom_close_eq box10541_15_gram93_run (by decide +kernel)

def box10541_15_gram91 : Tree 12 := .split 0 0x0 3 4 (77154851588062) box10541_15_gram92 box10541_15_gram93
private theorem box10541_15_gram91_checked : box10541_15_gram91.checkToFrom row10541Orientation.signs (fun _ => false) box10541_15_gram90_left = true :=
  Tree.checkToFrom_split_eq box10541_15_gram91_run box10541_15_gram91_left_eq box10541_15_gram91_right_eq box10541_15_gram92_checked box10541_15_gram93_checked

private def box10541_15_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_15_gram90_right.bind (run row10541Orientation.signs 4 0x6430406360436340))).map Grid.toRows)
private def box10541_15_gram94_run0 : Option (Grid 12) := box10541_15_gram94_run0Rows.map Grid.ofRows
private theorem box10541_15_gram94_run0_eq : (box10541_15_gram90_right.bind (run row10541Orientation.signs 4 0x6430406360436340)) = box10541_15_gram94_run0 := by decide +kernel

private theorem box10541_15_gram94_run : box10541_15_gram90_right.bind (run row10541Orientation.signs 4 0x6430406360436340) = box10541_15_gram94_run0 :=
  box10541_15_gram94_run0_eq

def box10541_15_gram94 : Tree 12 := .close 4 0x6430406360436340
private theorem box10541_15_gram94_checked : box10541_15_gram94.checkToFrom row10541Orientation.signs (fun _ => false) box10541_15_gram90_right = true :=
  Tree.checkToFrom_close_eq box10541_15_gram94_run (by decide +kernel)

def box10541_15_gram90 : Tree 12 := .split 3 0x726370636043 4 6 (-89863107140470) box10541_15_gram91 box10541_15_gram94
private theorem box10541_15_gram90_checked : box10541_15_gram90.checkToFrom row10541Orientation.signs (fun _ => false) box10541_15_gram89_left = true :=
  Tree.checkToFrom_split_eq box10541_15_gram90_run box10541_15_gram90_left_eq box10541_15_gram90_right_eq box10541_15_gram91_checked box10541_15_gram94_checked

private def box10541_15_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_15_gram89_right.bind (run row10541Orientation.signs 9 0x213032104276726074302130327660737063))).map Grid.toRows)
private def box10541_15_gram95_run0 : Option (Grid 12) := box10541_15_gram95_run0Rows.map Grid.ofRows
private theorem box10541_15_gram95_run0_eq : (box10541_15_gram89_right.bind (run row10541Orientation.signs 9 0x213032104276726074302130327660737063)) = box10541_15_gram95_run0 := by decide +kernel

private theorem box10541_15_gram95_run : box10541_15_gram89_right.bind (run row10541Orientation.signs 9 0x213032104276726074302130327660737063) = box10541_15_gram95_run0 :=
  box10541_15_gram95_run0_eq

private def box10541_15_gram95_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_15_gram95_run0 0 0 4 6 (-74831993377562) false).map Grid.toRows)
private def box10541_15_gram95_left : Option (Grid 12) := box10541_15_gram95_leftRows.map Grid.ofRows
private theorem box10541_15_gram95_left_eq : splitChild? row10541Orientation.signs box10541_15_gram95_run0 0 0 4 6 (-74831993377562) false = box10541_15_gram95_left := by decide +kernel

private def box10541_15_gram95_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_15_gram95_run0 0 0 4 6 (-74831993377562) true).map Grid.toRows)
private def box10541_15_gram95_right : Option (Grid 12) := box10541_15_gram95_rightRows.map Grid.ofRows
private theorem box10541_15_gram95_right_eq : splitChild? row10541Orientation.signs box10541_15_gram95_run0 0 0 4 6 (-74831993377562) true = box10541_15_gram95_right := by decide +kernel

private theorem box10541_15_gram96_run : box10541_15_gram95_left.bind (run row10541Orientation.signs 0 0x0) = box10541_15_gram95_left :=
  run_from_zero row10541Orientation.signs 0 box10541_15_gram95_left

private def box10541_15_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_15_gram95_left 0 0 3 4 (77271748053273) false).map Grid.toRows)
private def box10541_15_gram96_left : Option (Grid 12) := box10541_15_gram96_leftRows.map Grid.ofRows
private theorem box10541_15_gram96_left_eq : splitChild? row10541Orientation.signs box10541_15_gram95_left 0 0 3 4 (77271748053273) false = box10541_15_gram96_left := by decide +kernel

private def box10541_15_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_15_gram95_left 0 0 3 4 (77271748053273) true).map Grid.toRows)
private def box10541_15_gram96_right : Option (Grid 12) := box10541_15_gram96_rightRows.map Grid.ofRows
private theorem box10541_15_gram96_right_eq : splitChild? row10541Orientation.signs box10541_15_gram95_left 0 0 3 4 (77271748053273) true = box10541_15_gram96_right := by decide +kernel

private def box10541_15_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_15_gram96_left.bind (run row10541Orientation.signs 25 0x20644062604242306420421042969271213072a8976482313240743021304276814343803240743082104210408381438043))).map Grid.toRows)
private def box10541_15_gram97_run0 : Option (Grid 12) := box10541_15_gram97_run0Rows.map Grid.ofRows
private theorem box10541_15_gram97_run0_eq : (box10541_15_gram96_left.bind (run row10541Orientation.signs 25 0x20644062604242306420421042969271213072a8976482313240743021304276814343803240743082104210408381438043)) = box10541_15_gram97_run0 := by decide +kernel

private theorem box10541_15_gram97_run : box10541_15_gram96_left.bind (run row10541Orientation.signs 25 0x20644062604242306420421042969271213072a8976482313240743021304276814343803240743082104210408381438043) = box10541_15_gram97_run0 :=
  box10541_15_gram97_run0_eq

def box10541_15_gram97 : Tree 12 := .close 25 0x20644062604242306420421042969271213072a8976482313240743021304276814343803240743082104210408381438043
private theorem box10541_15_gram97_checked : box10541_15_gram97.checkToFrom row10541Orientation.signs (fun _ => false) box10541_15_gram96_left = true :=
  Tree.checkToFrom_close_eq box10541_15_gram97_run (by decide +kernel)

private def box10541_15_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_15_gram96_right.bind (run row10541Orientation.signs 4 0x9764743042104031))).map Grid.toRows)
private def box10541_15_gram98_run0 : Option (Grid 12) := box10541_15_gram98_run0Rows.map Grid.ofRows
private theorem box10541_15_gram98_run0_eq : (box10541_15_gram96_right.bind (run row10541Orientation.signs 4 0x9764743042104031)) = box10541_15_gram98_run0 := by decide +kernel

private theorem box10541_15_gram98_run : box10541_15_gram96_right.bind (run row10541Orientation.signs 4 0x9764743042104031) = box10541_15_gram98_run0 :=
  box10541_15_gram98_run0_eq

private def box10541_15_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_15_gram98_run0 0 0 3 6 (187221046937459) false).map Grid.toRows)
private def box10541_15_gram98_left : Option (Grid 12) := box10541_15_gram98_leftRows.map Grid.ofRows
private theorem box10541_15_gram98_left_eq : splitChild? row10541Orientation.signs box10541_15_gram98_run0 0 0 3 6 (187221046937459) false = box10541_15_gram98_left := by decide +kernel

private def box10541_15_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_15_gram98_run0 0 0 3 6 (187221046937459) true).map Grid.toRows)
private def box10541_15_gram98_right : Option (Grid 12) := box10541_15_gram98_rightRows.map Grid.ofRows
private theorem box10541_15_gram98_right_eq : splitChild? row10541Orientation.signs box10541_15_gram98_run0 0 0 3 6 (187221046937459) true = box10541_15_gram98_right := by decide +kernel

private def box10541_15_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_15_gram98_left.bind (run row10541Orientation.signs 11 0x64204296927172614270217072607430613070636043))).map Grid.toRows)
private def box10541_15_gram99_run0 : Option (Grid 12) := box10541_15_gram99_run0Rows.map Grid.ofRows
private theorem box10541_15_gram99_run0_eq : (box10541_15_gram98_left.bind (run row10541Orientation.signs 11 0x64204296927172614270217072607430613070636043)) = box10541_15_gram99_run0 := by decide +kernel

private theorem box10541_15_gram99_run : box10541_15_gram98_left.bind (run row10541Orientation.signs 11 0x64204296927172614270217072607430613070636043) = box10541_15_gram99_run0 :=
  box10541_15_gram99_run0_eq

def box10541_15_gram99 : Tree 12 := .close 11 0x64204296927172614270217072607430613070636043
private theorem box10541_15_gram99_checked : box10541_15_gram99.checkToFrom row10541Orientation.signs (fun _ => false) box10541_15_gram98_left = true :=
  Tree.checkToFrom_close_eq box10541_15_gram99_run (by decide +kernel)

private def box10541_15_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_15_gram98_right.bind (run row10541Orientation.signs 16 0x407670949074976474a290629271972172607430423071302130327660737063))).map Grid.toRows)
private def box10541_15_gram100_run0 : Option (Grid 12) := box10541_15_gram100_run0Rows.map Grid.ofRows
private theorem box10541_15_gram100_run0_eq : (box10541_15_gram98_right.bind (run row10541Orientation.signs 16 0x407670949074976474a290629271972172607430423071302130327660737063)) = box10541_15_gram100_run0 := by decide +kernel

private theorem box10541_15_gram100_run : box10541_15_gram98_right.bind (run row10541Orientation.signs 16 0x407670949074976474a290629271972172607430423071302130327660737063) = box10541_15_gram100_run0 :=
  box10541_15_gram100_run0_eq

def box10541_15_gram100 : Tree 12 := .close 16 0x407670949074976474a290629271972172607430423071302130327660737063
private theorem box10541_15_gram100_checked : box10541_15_gram100.checkToFrom row10541Orientation.signs (fun _ => false) box10541_15_gram98_right = true :=
  Tree.checkToFrom_close_eq box10541_15_gram100_run (by decide +kernel)

def box10541_15_gram98 : Tree 12 := .split 4 0x9764743042104031 3 6 (187221046937459) box10541_15_gram99 box10541_15_gram100
private theorem box10541_15_gram98_checked : box10541_15_gram98.checkToFrom row10541Orientation.signs (fun _ => false) box10541_15_gram96_right = true :=
  Tree.checkToFrom_split_eq box10541_15_gram98_run box10541_15_gram98_left_eq box10541_15_gram98_right_eq box10541_15_gram99_checked box10541_15_gram100_checked

def box10541_15_gram96 : Tree 12 := .split 0 0x0 3 4 (77271748053273) box10541_15_gram97 box10541_15_gram98
private theorem box10541_15_gram96_checked : box10541_15_gram96.checkToFrom row10541Orientation.signs (fun _ => false) box10541_15_gram95_left = true :=
  Tree.checkToFrom_split_eq box10541_15_gram96_run box10541_15_gram96_left_eq box10541_15_gram96_right_eq box10541_15_gram97_checked box10541_15_gram98_checked

private def box10541_15_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_15_gram95_right.bind (run row10541Orientation.signs 6 0x213032404210427672606043))).map Grid.toRows)
private def box10541_15_gram101_run0 : Option (Grid 12) := box10541_15_gram101_run0Rows.map Grid.ofRows
private theorem box10541_15_gram101_run0_eq : (box10541_15_gram95_right.bind (run row10541Orientation.signs 6 0x213032404210427672606043)) = box10541_15_gram101_run0 := by decide +kernel

private theorem box10541_15_gram101_run : box10541_15_gram95_right.bind (run row10541Orientation.signs 6 0x213032404210427672606043) = box10541_15_gram101_run0 :=
  box10541_15_gram101_run0_eq

private def box10541_15_gram101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_15_gram101_run0 0 0 3 4 (77271748053273) false).map Grid.toRows)
private def box10541_15_gram101_left : Option (Grid 12) := box10541_15_gram101_leftRows.map Grid.ofRows
private theorem box10541_15_gram101_left_eq : splitChild? row10541Orientation.signs box10541_15_gram101_run0 0 0 3 4 (77271748053273) false = box10541_15_gram101_left := by decide +kernel

private def box10541_15_gram101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_15_gram101_run0 0 0 3 4 (77271748053273) true).map Grid.toRows)
private def box10541_15_gram101_right : Option (Grid 12) := box10541_15_gram101_rightRows.map Grid.ofRows
private theorem box10541_15_gram101_right_eq : splitChild? row10541Orientation.signs box10541_15_gram101_run0 0 0 3 4 (77271748053273) true = box10541_15_gram101_right := by decide +kernel

private def box10541_15_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_15_gram101_left.bind (run row10541Orientation.signs 3 0x408340636340))).map Grid.toRows)
private def box10541_15_gram102_run0 : Option (Grid 12) := box10541_15_gram102_run0Rows.map Grid.ofRows
private theorem box10541_15_gram102_run0_eq : (box10541_15_gram101_left.bind (run row10541Orientation.signs 3 0x408340636340)) = box10541_15_gram102_run0 := by decide +kernel

private theorem box10541_15_gram102_run : box10541_15_gram101_left.bind (run row10541Orientation.signs 3 0x408340636340) = box10541_15_gram102_run0 :=
  box10541_15_gram102_run0_eq

def box10541_15_gram102 : Tree 12 := .close 3 0x408340636340
private theorem box10541_15_gram102_checked : box10541_15_gram102.checkToFrom row10541Orientation.signs (fun _ => false) box10541_15_gram101_left = true :=
  Tree.checkToFrom_close_eq box10541_15_gram102_run (by decide +kernel)

private def box10541_15_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_15_gram101_right.bind (run row10541Orientation.signs 4 0x6042423140314210))).map Grid.toRows)
private def box10541_15_gram103_run0 : Option (Grid 12) := box10541_15_gram103_run0Rows.map Grid.ofRows
private theorem box10541_15_gram103_run0_eq : (box10541_15_gram101_right.bind (run row10541Orientation.signs 4 0x6042423140314210)) = box10541_15_gram103_run0 := by decide +kernel

private theorem box10541_15_gram103_run : box10541_15_gram101_right.bind (run row10541Orientation.signs 4 0x6042423140314210) = box10541_15_gram103_run0 :=
  box10541_15_gram103_run0_eq

def box10541_15_gram103 : Tree 12 := .close 4 0x6042423140314210
private theorem box10541_15_gram103_checked : box10541_15_gram103.checkToFrom row10541Orientation.signs (fun _ => false) box10541_15_gram101_right = true :=
  Tree.checkToFrom_close_eq box10541_15_gram103_run (by decide +kernel)

def box10541_15_gram101 : Tree 12 := .split 6 0x213032404210427672606043 3 4 (77271748053273) box10541_15_gram102 box10541_15_gram103
private theorem box10541_15_gram101_checked : box10541_15_gram101.checkToFrom row10541Orientation.signs (fun _ => false) box10541_15_gram95_right = true :=
  Tree.checkToFrom_split_eq box10541_15_gram101_run box10541_15_gram101_left_eq box10541_15_gram101_right_eq box10541_15_gram102_checked box10541_15_gram103_checked

def box10541_15_gram95 : Tree 12 := .split 9 0x213032104276726074302130327660737063 4 6 (-74831993377562) box10541_15_gram96 box10541_15_gram101
private theorem box10541_15_gram95_checked : box10541_15_gram95.checkToFrom row10541Orientation.signs (fun _ => false) box10541_15_gram89_right = true :=
  Tree.checkToFrom_split_eq box10541_15_gram95_run box10541_15_gram95_left_eq box10541_15_gram95_right_eq box10541_15_gram96_checked box10541_15_gram101_checked

def box10541_15_gram89 : Tree 12 := .split 6 0x403143804031438040314380 3 6 (164743236225479) box10541_15_gram90 box10541_15_gram95
private theorem box10541_15_gram89_checked : box10541_15_gram89.checkToFrom row10541Orientation.signs (fun _ => false) box10541_15_gram88_left = true :=
  Tree.checkToFrom_split_eq box10541_15_gram89_run box10541_15_gram89_left_eq box10541_15_gram89_right_eq box10541_15_gram90_checked box10541_15_gram95_checked

private def box10541_15_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_15_gram88_right.bind (run row10541Orientation.signs 32 0x642042969271423121309764726474a232407430642072a842a36073a342823142314031324021304231324082302130431070838143804342314031324043104210403143104031431042a34031))).map Grid.toRows)
private def box10541_15_gram104_run0 : Option (Grid 12) := box10541_15_gram104_run0Rows.map Grid.ofRows
private theorem box10541_15_gram104_run0_eq : (box10541_15_gram88_right.bind (run row10541Orientation.signs 32 0x642042969271423121309764726474a232407430642072a842a36073a342823142314031324021304231324082302130431070838143804342314031324043104210403143104031431042a34031)) = box10541_15_gram104_run0 := by decide +kernel

private def box10541_15_gram104_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_15_gram104_run0.bind (run row10541Orientation.signs 7 0x6420429692714231213097647264))).map Grid.toRows)
private def box10541_15_gram104_run32 : Option (Grid 12) := box10541_15_gram104_run32Rows.map Grid.ofRows
private theorem box10541_15_gram104_run32_eq : (box10541_15_gram104_run0.bind (run row10541Orientation.signs 7 0x6420429692714231213097647264)) = box10541_15_gram104_run32 := by decide +kernel

private theorem box10541_15_gram104_run : box10541_15_gram88_right.bind (run row10541Orientation.signs 39 0x642042969271423121309764726474a232407430642072a842a36073a342823142314031324021304231324082302130431070838143804342314031324043104210403143104031431042a34031) = box10541_15_gram104_run32 :=
  run_from_eq row10541Orientation.signs 32 7 0x642042969271423121309764726474a232407430642072a842a36073a342823142314031324021304231324082302130431070838143804342314031324043104210403143104031431042a34031 box10541_15_gram104_run0_eq (box10541_15_gram104_run32_eq)

def box10541_15_gram104 : Tree 12 := .close 39 0x642042969271423121309764726474a232407430642072a842a36073a342823142314031324021304231324082302130431070838143804342314031324043104210403143104031431042a34031
private theorem box10541_15_gram104_checked : box10541_15_gram104.checkToFrom row10541Orientation.signs (fun _ => false) box10541_15_gram88_right = true :=
  Tree.checkToFrom_close_eq box10541_15_gram104_run (by decide +kernel)

def box10541_15_gram88 : Tree 12 := .split 4 0x4310403143804031 3 4 (101006883574646) box10541_15_gram89 box10541_15_gram104
private theorem box10541_15_gram88_checked : box10541_15_gram88.checkToFrom row10541Orientation.signs (fun _ => false) box10541_15_gram52_right = true :=
  Tree.checkToFrom_split_eq box10541_15_gram88_run box10541_15_gram88_left_eq box10541_15_gram88_right_eq box10541_15_gram89_checked box10541_15_gram104_checked

def box10541_15_gram52 : Tree 12 := .split 1 0x6073 4 6 (-119787614801521) box10541_15_gram53 box10541_15_gram88
theorem box10541_15_gram52_checked : box10541_15_gram52.checkToFrom row10541Orientation.signs (fun _ => false) box10541_15_gram0_right = true :=
  Tree.checkToFrom_split_eq box10541_15_gram52_run box10541_15_gram52_left_eq box10541_15_gram52_right_eq box10541_15_gram53_checked box10541_15_gram88_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
