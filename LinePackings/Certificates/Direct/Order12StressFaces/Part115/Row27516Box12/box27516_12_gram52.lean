module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27516Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27516Box12.Bounds

/-! # Gram checks for row 27516 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27516_12_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_12_gram14_right.bind (run row27516Orientation.signs 1 0x96b1))).map Grid.toRows)
private def box27516_12_gram52_run0 : Option (Grid 12) := box27516_12_gram52_run0Rows.map Grid.ofRows
private theorem box27516_12_gram52_run0_eq : (box27516_12_gram14_right.bind (run row27516Orientation.signs 1 0x96b1)) = box27516_12_gram52_run0 := by decide +kernel

private theorem box27516_12_gram52_run : box27516_12_gram14_right.bind (run row27516Orientation.signs 1 0x96b1) = box27516_12_gram52_run0 :=
  box27516_12_gram52_run0_eq

private def box27516_12_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_12_gram52_run0 0 0 5 9 (-65679242456895) false).map Grid.toRows)
private def box27516_12_gram52_left : Option (Grid 12) := box27516_12_gram52_leftRows.map Grid.ofRows
private theorem box27516_12_gram52_left_eq : splitChild? row27516Orientation.signs box27516_12_gram52_run0 0 0 5 9 (-65679242456895) false = box27516_12_gram52_left := by decide +kernel

private def box27516_12_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_12_gram52_run0 0 0 5 9 (-65679242456895) true).map Grid.toRows)
private def box27516_12_gram52_right : Option (Grid 12) := box27516_12_gram52_rightRows.map Grid.ofRows
private theorem box27516_12_gram52_right_eq : splitChild? row27516Orientation.signs box27516_12_gram52_run0 0 0 5 9 (-65679242456895) true = box27516_12_gram52_right := by decide +kernel

private def box27516_12_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_12_gram52_left.bind (run row27516Orientation.signs 11 0x6021216060944031439143819031b195619481939153))).map Grid.toRows)
private def box27516_12_gram53_run0 : Option (Grid 12) := box27516_12_gram53_run0Rows.map Grid.ofRows
private theorem box27516_12_gram53_run0_eq : (box27516_12_gram52_left.bind (run row27516Orientation.signs 11 0x6021216060944031439143819031b195619481939153)) = box27516_12_gram53_run0 := by decide +kernel

private theorem box27516_12_gram53_run : box27516_12_gram52_left.bind (run row27516Orientation.signs 11 0x6021216060944031439143819031b195619481939153) = box27516_12_gram53_run0 :=
  box27516_12_gram53_run0_eq

private def box27516_12_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_12_gram53_run0 0 0 1 9 (152064029799448) false).map Grid.toRows)
private def box27516_12_gram53_left : Option (Grid 12) := box27516_12_gram53_leftRows.map Grid.ofRows
private theorem box27516_12_gram53_left_eq : splitChild? row27516Orientation.signs box27516_12_gram53_run0 0 0 1 9 (152064029799448) false = box27516_12_gram53_left := by decide +kernel

private def box27516_12_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_12_gram53_run0 0 0 1 9 (152064029799448) true).map Grid.toRows)
private def box27516_12_gram53_right : Option (Grid 12) := box27516_12_gram53_rightRows.map Grid.ofRows
private theorem box27516_12_gram53_right_eq : splitChild? row27516Orientation.signs box27516_12_gram53_run0 0 0 1 9 (152064029799448) true = box27516_12_gram53_right := by decide +kernel

private def box27516_12_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_12_gram53_left.bind (run row27516Orientation.signs 32 0x95b2b2619261526192312130321065b33261632121606310321032b1b2616021219092b66391b2619231216061206310321060944031602121606120609443814031602121609230521032106094819343915091903160212160))).map Grid.toRows)
private def box27516_12_gram54_run0 : Option (Grid 12) := box27516_12_gram54_run0Rows.map Grid.ofRows
private theorem box27516_12_gram54_run0_eq : (box27516_12_gram53_left.bind (run row27516Orientation.signs 32 0x95b2b2619261526192312130321065b33261632121606310321032b1b2616021219092b66391b2619231216061206310321060944031602121606120609443814031602121609230521032106094819343915091903160212160)) = box27516_12_gram54_run0 := by decide +kernel

private def box27516_12_gram54_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_12_gram54_run0.bind (run row27516Orientation.signs 13 0x95b2b2619261526192312130321065b332616321216063103210))).map Grid.toRows)
private def box27516_12_gram54_run32 : Option (Grid 12) := box27516_12_gram54_run32Rows.map Grid.ofRows
private theorem box27516_12_gram54_run32_eq : (box27516_12_gram54_run0.bind (run row27516Orientation.signs 13 0x95b2b2619261526192312130321065b332616321216063103210)) = box27516_12_gram54_run32 := by decide +kernel

private theorem box27516_12_gram54_run : box27516_12_gram53_left.bind (run row27516Orientation.signs 45 0x95b2b2619261526192312130321065b33261632121606310321032b1b2616021219092b66391b2619231216061206310321060944031602121606120609443814031602121609230521032106094819343915091903160212160) = box27516_12_gram54_run32 :=
  run_from_eq row27516Orientation.signs 32 13 0x95b2b2619261526192312130321065b33261632121606310321032b1b2616021219092b66391b2619231216061206310321060944031602121606120609443814031602121609230521032106094819343915091903160212160 box27516_12_gram54_run0_eq (box27516_12_gram54_run32_eq)

def box27516_12_gram54 : Tree 12 := .close 45 0x95b2b2619261526192312130321065b33261632121606310321032b1b2616021219092b66391b2619231216061206310321060944031602121606120609443814031602121609230521032106094819343915091903160212160
private theorem box27516_12_gram54_checked : box27516_12_gram54.checkToFrom row27516Orientation.signs (fun _ => false) box27516_12_gram53_left = true :=
  Tree.checkToFrom_close_eq box27516_12_gram54_run (by decide +kernel)

private def box27516_12_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_12_gram53_right.bind (run row27516Orientation.signs 1 0x9051))).map Grid.toRows)
private def box27516_12_gram55_run0 : Option (Grid 12) := box27516_12_gram55_run0Rows.map Grid.ofRows
private theorem box27516_12_gram55_run0_eq : (box27516_12_gram53_right.bind (run row27516Orientation.signs 1 0x9051)) = box27516_12_gram55_run0 := by decide +kernel

private theorem box27516_12_gram55_run : box27516_12_gram53_right.bind (run row27516Orientation.signs 1 0x9051) = box27516_12_gram55_run0 :=
  box27516_12_gram55_run0_eq

def box27516_12_gram55 : Tree 12 := .close 1 0x9051
private theorem box27516_12_gram55_checked : box27516_12_gram55.checkToFrom row27516Orientation.signs (fun _ => false) box27516_12_gram53_right = true :=
  Tree.checkToFrom_close_eq box27516_12_gram55_run (by decide +kernel)

def box27516_12_gram53 : Tree 12 := .split 11 0x6021216060944031439143819031b195619481939153 1 9 (152064029799448) box27516_12_gram54 box27516_12_gram55
private theorem box27516_12_gram53_checked : box27516_12_gram53.checkToFrom row27516Orientation.signs (fun _ => false) box27516_12_gram52_left = true :=
  Tree.checkToFrom_split_eq box27516_12_gram53_run box27516_12_gram53_left_eq box27516_12_gram53_right_eq box27516_12_gram54_checked box27516_12_gram55_checked

private theorem box27516_12_gram56_run : box27516_12_gram52_right.bind (run row27516Orientation.signs 0 0x0) = box27516_12_gram52_right :=
  run_from_zero row27516Orientation.signs 0 box27516_12_gram52_right

private def box27516_12_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_12_gram52_right 0 0 1 9 (166572556195155) false).map Grid.toRows)
private def box27516_12_gram56_left : Option (Grid 12) := box27516_12_gram56_leftRows.map Grid.ofRows
private theorem box27516_12_gram56_left_eq : splitChild? row27516Orientation.signs box27516_12_gram52_right 0 0 1 9 (166572556195155) false = box27516_12_gram56_left := by decide +kernel

private def box27516_12_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_12_gram52_right 0 0 1 9 (166572556195155) true).map Grid.toRows)
private def box27516_12_gram56_right : Option (Grid 12) := box27516_12_gram56_rightRows.map Grid.ofRows
private theorem box27516_12_gram56_right_eq : splitChild? row27516Orientation.signs box27516_12_gram52_right 0 0 1 9 (166572556195155) true = box27516_12_gram56_right := by decide +kernel

private def box27516_12_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_12_gram56_left.bind (run row27516Orientation.signs 8 0x70627640609440314381819343919031))).map Grid.toRows)
private def box27516_12_gram57_run0 : Option (Grid 12) := box27516_12_gram57_run0Rows.map Grid.ofRows
private theorem box27516_12_gram57_run0_eq : (box27516_12_gram56_left.bind (run row27516Orientation.signs 8 0x70627640609440314381819343919031)) = box27516_12_gram57_run0 := by decide +kernel

private theorem box27516_12_gram57_run : box27516_12_gram56_left.bind (run row27516Orientation.signs 8 0x70627640609440314381819343919031) = box27516_12_gram57_run0 :=
  box27516_12_gram57_run0_eq

private def box27516_12_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_12_gram57_run0 0 0 5 9 (-46133701970677) false).map Grid.toRows)
private def box27516_12_gram57_left : Option (Grid 12) := box27516_12_gram57_leftRows.map Grid.ofRows
private theorem box27516_12_gram57_left_eq : splitChild? row27516Orientation.signs box27516_12_gram57_run0 0 0 5 9 (-46133701970677) false = box27516_12_gram57_left := by decide +kernel

private def box27516_12_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_12_gram57_run0 0 0 5 9 (-46133701970677) true).map Grid.toRows)
private def box27516_12_gram57_right : Option (Grid 12) := box27516_12_gram57_rightRows.map Grid.ofRows
private theorem box27516_12_gram57_right_eq : splitChild? row27516Orientation.signs box27516_12_gram57_run0 0 0 5 9 (-46133701970677) true = box27516_12_gram57_right := by decide +kernel

private theorem box27516_12_gram58_run : box27516_12_gram57_left.bind (run row27516Orientation.signs 0 0x0) = box27516_12_gram57_left :=
  run_from_zero row27516Orientation.signs 0 box27516_12_gram57_left

private def box27516_12_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_12_gram57_left 0 0 1 9 (148018675882285) false).map Grid.toRows)
private def box27516_12_gram58_left : Option (Grid 12) := box27516_12_gram58_leftRows.map Grid.ofRows
private theorem box27516_12_gram58_left_eq : splitChild? row27516Orientation.signs box27516_12_gram57_left 0 0 1 9 (148018675882285) false = box27516_12_gram58_left := by decide +kernel

private def box27516_12_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_12_gram57_left 0 0 1 9 (148018675882285) true).map Grid.toRows)
private def box27516_12_gram58_right : Option (Grid 12) := box27516_12_gram58_rightRows.map Grid.ofRows
private theorem box27516_12_gram58_right_eq : splitChild? row27516Orientation.signs box27516_12_gram57_left 0 0 1 9 (148018675882285) true = box27516_12_gram58_right := by decide +kernel

private def box27516_12_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_12_gram58_left.bind (run row27516Orientation.signs 25 0x6120603163213270216073406310321070626391602121607640612060947341403160217190216061206394609443919031))).map Grid.toRows)
private def box27516_12_gram59_run0 : Option (Grid 12) := box27516_12_gram59_run0Rows.map Grid.ofRows
private theorem box27516_12_gram59_run0_eq : (box27516_12_gram58_left.bind (run row27516Orientation.signs 25 0x6120603163213270216073406310321070626391602121607640612060947341403160217190216061206394609443919031)) = box27516_12_gram59_run0 := by decide +kernel

private theorem box27516_12_gram59_run : box27516_12_gram58_left.bind (run row27516Orientation.signs 25 0x6120603163213270216073406310321070626391602121607640612060947341403160217190216061206394609443919031) = box27516_12_gram59_run0 :=
  box27516_12_gram59_run0_eq

def box27516_12_gram59 : Tree 12 := .close 25 0x6120603163213270216073406310321070626391602121607640612060947341403160217190216061206394609443919031
private theorem box27516_12_gram59_checked : box27516_12_gram59.checkToFrom row27516Orientation.signs (fun _ => false) box27516_12_gram58_left = true :=
  Tree.checkToFrom_close_eq box27516_12_gram59_run (by decide +kernel)

private def box27516_12_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_12_gram58_right.bind (run row27516Orientation.signs 21 0x3061634160212130632061203210609432b14081b26180312160b1956194609484938193439180919031))).map Grid.toRows)
private def box27516_12_gram60_run0 : Option (Grid 12) := box27516_12_gram60_run0Rows.map Grid.ofRows
private theorem box27516_12_gram60_run0_eq : (box27516_12_gram58_right.bind (run row27516Orientation.signs 21 0x3061634160212130632061203210609432b14081b26180312160b1956194609484938193439180919031)) = box27516_12_gram60_run0 := by decide +kernel

private theorem box27516_12_gram60_run : box27516_12_gram58_right.bind (run row27516Orientation.signs 21 0x3061634160212130632061203210609432b14081b26180312160b1956194609484938193439180919031) = box27516_12_gram60_run0 :=
  box27516_12_gram60_run0_eq

def box27516_12_gram60 : Tree 12 := .close 21 0x3061634160212130632061203210609432b14081b26180312160b1956194609484938193439180919031
private theorem box27516_12_gram60_checked : box27516_12_gram60.checkToFrom row27516Orientation.signs (fun _ => false) box27516_12_gram58_right = true :=
  Tree.checkToFrom_close_eq box27516_12_gram60_run (by decide +kernel)

def box27516_12_gram58 : Tree 12 := .split 0 0x0 1 9 (148018675882285) box27516_12_gram59 box27516_12_gram60
private theorem box27516_12_gram58_checked : box27516_12_gram58.checkToFrom row27516Orientation.signs (fun _ => false) box27516_12_gram57_left = true :=
  Tree.checkToFrom_split_eq box27516_12_gram58_run box27516_12_gram58_left_eq box27516_12_gram58_right_eq box27516_12_gram59_checked box27516_12_gram60_checked

private theorem box27516_12_gram61_run : box27516_12_gram57_right.bind (run row27516Orientation.signs 0 0x0) = box27516_12_gram57_right :=
  run_from_zero row27516Orientation.signs 0 box27516_12_gram57_right

private def box27516_12_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_12_gram57_right 0 0 1 9 (148018675882285) false).map Grid.toRows)
private def box27516_12_gram61_left : Option (Grid 12) := box27516_12_gram61_leftRows.map Grid.ofRows
private theorem box27516_12_gram61_left_eq : splitChild? row27516Orientation.signs box27516_12_gram57_right 0 0 1 9 (148018675882285) false = box27516_12_gram61_left := by decide +kernel

private def box27516_12_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_12_gram57_right 0 0 1 9 (148018675882285) true).map Grid.toRows)
private def box27516_12_gram61_right : Option (Grid 12) := box27516_12_gram61_rightRows.map Grid.ofRows
private theorem box27516_12_gram61_right_eq : splitChild? row27516Orientation.signs box27516_12_gram57_right 0 0 1 9 (148018675882285) true = box27516_12_gram61_right := by decide +kernel

private def box27516_12_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_12_gram61_left.bind (run row27516Orientation.signs 26 0x61206031632132702160734063103210706263916021216076406120609440316021216061207395639460944391734190317190))).map Grid.toRows)
private def box27516_12_gram62_run0 : Option (Grid 12) := box27516_12_gram62_run0Rows.map Grid.ofRows
private theorem box27516_12_gram62_run0_eq : (box27516_12_gram61_left.bind (run row27516Orientation.signs 26 0x61206031632132702160734063103210706263916021216076406120609440316021216061207395639460944391734190317190)) = box27516_12_gram62_run0 := by decide +kernel

private theorem box27516_12_gram62_run : box27516_12_gram61_left.bind (run row27516Orientation.signs 26 0x61206031632132702160734063103210706263916021216076406120609440316021216061207395639460944391734190317190) = box27516_12_gram62_run0 :=
  box27516_12_gram62_run0_eq

def box27516_12_gram62 : Tree 12 := .close 26 0x61206031632132702160734063103210706263916021216076406120609440316021216061207395639460944391734190317190
private theorem box27516_12_gram62_checked : box27516_12_gram62.checkToFrom row27516Orientation.signs (fun _ => false) box27516_12_gram61_left = true :=
  Tree.checkToFrom_close_eq box27516_12_gram62_run (by decide +kernel)

private def box27516_12_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_12_gram61_right.bind (run row27516Orientation.signs 22 0x3061634160212180827087408230612032106094706263b140818031216060948493b1938193804343919031))).map Grid.toRows)
private def box27516_12_gram63_run0 : Option (Grid 12) := box27516_12_gram63_run0Rows.map Grid.ofRows
private theorem box27516_12_gram63_run0_eq : (box27516_12_gram61_right.bind (run row27516Orientation.signs 22 0x3061634160212180827087408230612032106094706263b140818031216060948493b1938193804343919031)) = box27516_12_gram63_run0 := by decide +kernel

private theorem box27516_12_gram63_run : box27516_12_gram61_right.bind (run row27516Orientation.signs 22 0x3061634160212180827087408230612032106094706263b140818031216060948493b1938193804343919031) = box27516_12_gram63_run0 :=
  box27516_12_gram63_run0_eq

def box27516_12_gram63 : Tree 12 := .close 22 0x3061634160212180827087408230612032106094706263b140818031216060948493b1938193804343919031
private theorem box27516_12_gram63_checked : box27516_12_gram63.checkToFrom row27516Orientation.signs (fun _ => false) box27516_12_gram61_right = true :=
  Tree.checkToFrom_close_eq box27516_12_gram63_run (by decide +kernel)

def box27516_12_gram61 : Tree 12 := .split 0 0x0 1 9 (148018675882285) box27516_12_gram62 box27516_12_gram63
private theorem box27516_12_gram61_checked : box27516_12_gram61.checkToFrom row27516Orientation.signs (fun _ => false) box27516_12_gram57_right = true :=
  Tree.checkToFrom_split_eq box27516_12_gram61_run box27516_12_gram61_left_eq box27516_12_gram61_right_eq box27516_12_gram62_checked box27516_12_gram63_checked

def box27516_12_gram57 : Tree 12 := .split 8 0x70627640609440314381819343919031 5 9 (-46133701970677) box27516_12_gram58 box27516_12_gram61
private theorem box27516_12_gram57_checked : box27516_12_gram57.checkToFrom row27516Orientation.signs (fun _ => false) box27516_12_gram56_left = true :=
  Tree.checkToFrom_split_eq box27516_12_gram57_run box27516_12_gram57_left_eq box27516_12_gram57_right_eq box27516_12_gram58_checked box27516_12_gram61_checked

private def box27516_12_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_12_gram56_right.bind (run row27516Orientation.signs 27 0x312021b632b1b26121606120b210b195609440819531b0318031849021605310b195609481938093804396b14391b091509195319031))).map Grid.toRows)
private def box27516_12_gram64_run0 : Option (Grid 12) := box27516_12_gram64_run0Rows.map Grid.ofRows
private theorem box27516_12_gram64_run0_eq : (box27516_12_gram56_right.bind (run row27516Orientation.signs 27 0x312021b632b1b26121606120b210b195609440819531b0318031849021605310b195609481938093804396b14391b091509195319031)) = box27516_12_gram64_run0 := by decide +kernel

private theorem box27516_12_gram64_run : box27516_12_gram56_right.bind (run row27516Orientation.signs 27 0x312021b632b1b26121606120b210b195609440819531b0318031849021605310b195609481938093804396b14391b091509195319031) = box27516_12_gram64_run0 :=
  box27516_12_gram64_run0_eq

def box27516_12_gram64 : Tree 12 := .close 27 0x312021b632b1b26121606120b210b195609440819531b0318031849021605310b195609481938093804396b14391b091509195319031
private theorem box27516_12_gram64_checked : box27516_12_gram64.checkToFrom row27516Orientation.signs (fun _ => false) box27516_12_gram56_right = true :=
  Tree.checkToFrom_close_eq box27516_12_gram64_run (by decide +kernel)

def box27516_12_gram56 : Tree 12 := .split 0 0x0 1 9 (166572556195155) box27516_12_gram57 box27516_12_gram64
private theorem box27516_12_gram56_checked : box27516_12_gram56.checkToFrom row27516Orientation.signs (fun _ => false) box27516_12_gram52_right = true :=
  Tree.checkToFrom_split_eq box27516_12_gram56_run box27516_12_gram56_left_eq box27516_12_gram56_right_eq box27516_12_gram57_checked box27516_12_gram64_checked

def box27516_12_gram52 : Tree 12 := .split 1 0x96b1 5 9 (-65679242456895) box27516_12_gram53 box27516_12_gram56
theorem box27516_12_gram52_checked : box27516_12_gram52.checkToFrom row27516Orientation.signs (fun _ => false) box27516_12_gram14_right = true :=
  Tree.checkToFrom_split_eq box27516_12_gram52_run box27516_12_gram52_left_eq box27516_12_gram52_right_eq box27516_12_gram53_checked box27516_12_gram56_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
