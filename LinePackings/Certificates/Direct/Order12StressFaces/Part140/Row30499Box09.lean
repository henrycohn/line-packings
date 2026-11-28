module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30499Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30499Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30499 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30499_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30499Pattern row30499Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
private def box30499_9_start : Option (Grid 12) := box30499_9_startRows.map Grid.ofRows
private theorem box30499_9_start_eq : (some (angleStart row30499Pattern row30499Cuts (208590549928640, 208959985835573))) = box30499_9_start := by decide +kernel

private def box30499_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30499_9_start.bind (run row30499Orientation.signs 10 0x87a270a265b742a7549770a6a08260828762a062))).map Grid.toRows)
private def box30499_9_gram0_run0 : Option (Grid 12) := box30499_9_gram0_run0Rows.map Grid.ofRows
private theorem box30499_9_gram0_run0_eq : (box30499_9_start.bind (run row30499Orientation.signs 10 0x87a270a265b742a7549770a6a08260828762a062)) = box30499_9_gram0_run0 := by decide +kernel

private theorem box30499_9_gram0_run : box30499_9_start.bind (run row30499Orientation.signs 10 0x87a270a265b742a7549770a6a08260828762a062) = box30499_9_gram0_run0 :=
  box30499_9_gram0_run0_eq

private def box30499_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30499Orientation.signs box30499_9_gram0_run0 0 0 5 10 (80526323947531) false).map Grid.toRows)
private def box30499_9_gram0_left : Option (Grid 12) := box30499_9_gram0_leftRows.map Grid.ofRows
private theorem box30499_9_gram0_left_eq : splitChild? row30499Orientation.signs box30499_9_gram0_run0 0 0 5 10 (80526323947531) false = box30499_9_gram0_left := by decide +kernel

private def box30499_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30499Orientation.signs box30499_9_gram0_run0 0 0 5 10 (80526323947531) true).map Grid.toRows)
private def box30499_9_gram0_right : Option (Grid 12) := box30499_9_gram0_rightRows.map Grid.ofRows
private theorem box30499_9_gram0_right_eq : splitChild? row30499Orientation.signs box30499_9_gram0_run0 0 0 5 10 (80526323947531) true = box30499_9_gram0_right := by decide +kernel

private def box30499_9_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30499_9_gram0_left.bind (run row30499Orientation.signs 12 0x547195b78173756231606150712065a26152215065a750a2))).map Grid.toRows)
private def box30499_9_gram1_run0 : Option (Grid 12) := box30499_9_gram1_run0Rows.map Grid.ofRows
private theorem box30499_9_gram1_run0_eq : (box30499_9_gram0_left.bind (run row30499Orientation.signs 12 0x547195b78173756231606150712065a26152215065a750a2)) = box30499_9_gram1_run0 := by decide +kernel

private theorem box30499_9_gram1_run : box30499_9_gram0_left.bind (run row30499Orientation.signs 12 0x547195b78173756231606150712065a26152215065a750a2) = box30499_9_gram1_run0 :=
  box30499_9_gram1_run0_eq

private def box30499_9_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30499Orientation.signs box30499_9_gram1_run0 0 0 5 10 (54104308024929) false).map Grid.toRows)
private def box30499_9_gram1_left : Option (Grid 12) := box30499_9_gram1_leftRows.map Grid.ofRows
private theorem box30499_9_gram1_left_eq : splitChild? row30499Orientation.signs box30499_9_gram1_run0 0 0 5 10 (54104308024929) false = box30499_9_gram1_left := by decide +kernel

private def box30499_9_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30499Orientation.signs box30499_9_gram1_run0 0 0 5 10 (54104308024929) true).map Grid.toRows)
private def box30499_9_gram1_right : Option (Grid 12) := box30499_9_gram1_rightRows.map Grid.ofRows
private theorem box30499_9_gram1_right_eq : splitChild? row30499Orientation.signs box30499_9_gram1_run0 0 0 5 10 (54104308024929) true = box30499_9_gram1_right := by decide +kernel

private def box30499_9_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30499_9_gram1_left.bind (run row30499Orientation.signs 32 0xb391b371b74171b991b7b497b7a674a5ba75b17591a4ba62b76254713160712071b954b7b497b7a674a5ba75a975b475b275b175b76591a4ba627562615254712150712095b774a521a5a185a975b275b26575a265a250a2a152))).map Grid.toRows)
private def box30499_9_gram2_run0 : Option (Grid 12) := box30499_9_gram2_run0Rows.map Grid.ofRows
private theorem box30499_9_gram2_run0_eq : (box30499_9_gram1_left.bind (run row30499Orientation.signs 32 0xb391b371b74171b991b7b497b7a674a5ba75b17591a4ba62b76254713160712071b954b7b497b7a674a5ba75a975b475b275b175b76591a4ba627562615254712150712095b774a521a5a185a975b275b26575a265a250a2a152)) = box30499_9_gram2_run0 := by decide +kernel

private def box30499_9_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30499_9_gram2_run0.bind (run row30499Orientation.signs 13 0xb391b371b74171b991b7b497b7a674a5ba75b17591a4ba62b762))).map Grid.toRows)
private def box30499_9_gram2_run32 : Option (Grid 12) := box30499_9_gram2_run32Rows.map Grid.ofRows
private theorem box30499_9_gram2_run32_eq : (box30499_9_gram2_run0.bind (run row30499Orientation.signs 13 0xb391b371b74171b991b7b497b7a674a5ba75b17591a4ba62b762)) = box30499_9_gram2_run32 := by decide +kernel

private theorem box30499_9_gram2_run : box30499_9_gram1_left.bind (run row30499Orientation.signs 45 0xb391b371b74171b991b7b497b7a674a5ba75b17591a4ba62b76254713160712071b954b7b497b7a674a5ba75a975b475b275b175b76591a4ba627562615254712150712095b774a521a5a185a975b275b26575a265a250a2a152) = box30499_9_gram2_run32 :=
  run_from_eq row30499Orientation.signs 32 13 0xb391b371b74171b991b7b497b7a674a5ba75b17591a4ba62b76254713160712071b954b7b497b7a674a5ba75a975b475b275b175b76591a4ba627562615254712150712095b774a521a5a185a975b275b26575a265a250a2a152 box30499_9_gram2_run0_eq (box30499_9_gram2_run32_eq)

def box30499_9_gram2 : Tree 12 := .close 45 0xb391b371b74171b991b7b497b7a674a5ba75b17591a4ba62b76254713160712071b954b7b497b7a674a5ba75a975b475b275b175b76591a4ba627562615254712150712095b774a521a5a185a975b275b26575a265a250a2a152
private theorem box30499_9_gram2_checked : box30499_9_gram2.checkToFrom row30499Orientation.signs (fun _ => false) box30499_9_gram1_left = true :=
  Tree.checkToFrom_close_eq box30499_9_gram2_run (by decide +kernel)

private def box30499_9_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30499_9_gram1_right.bind (run row30499Orientation.signs 9 0xa38254713260712060727562215065a250a2))).map Grid.toRows)
private def box30499_9_gram3_run0 : Option (Grid 12) := box30499_9_gram3_run0Rows.map Grid.ofRows
private theorem box30499_9_gram3_run0_eq : (box30499_9_gram1_right.bind (run row30499Orientation.signs 9 0xa38254713260712060727562215065a250a2)) = box30499_9_gram3_run0 := by decide +kernel

private theorem box30499_9_gram3_run : box30499_9_gram1_right.bind (run row30499Orientation.signs 9 0xa38254713260712060727562215065a250a2) = box30499_9_gram3_run0 :=
  box30499_9_gram3_run0_eq

private def box30499_9_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30499Orientation.signs box30499_9_gram3_run0 0 0 5 10 (67315315986230) false).map Grid.toRows)
private def box30499_9_gram3_left : Option (Grid 12) := box30499_9_gram3_leftRows.map Grid.ofRows
private theorem box30499_9_gram3_left_eq : splitChild? row30499Orientation.signs box30499_9_gram3_run0 0 0 5 10 (67315315986230) false = box30499_9_gram3_left := by decide +kernel

private def box30499_9_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30499Orientation.signs box30499_9_gram3_run0 0 0 5 10 (67315315986230) true).map Grid.toRows)
private def box30499_9_gram3_right : Option (Grid 12) := box30499_9_gram3_rightRows.map Grid.ofRows
private theorem box30499_9_gram3_right_eq : splitChild? row30499Orientation.signs box30499_9_gram3_run0 0 0 5 10 (67315315986230) true = box30499_9_gram3_right := by decide +kernel

private def box30499_9_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30499_9_gram3_left.bind (run row30499Orientation.signs 20 0x754171b954b7b49774a591a4b7627562547154b7b49774a5a975b175b765b265a15475a265a2a152))).map Grid.toRows)
private def box30499_9_gram4_run0 : Option (Grid 12) := box30499_9_gram4_run0Rows.map Grid.ofRows
private theorem box30499_9_gram4_run0_eq : (box30499_9_gram3_left.bind (run row30499Orientation.signs 20 0x754171b954b7b49774a591a4b7627562547154b7b49774a5a975b175b765b265a15475a265a2a152)) = box30499_9_gram4_run0 := by decide +kernel

private theorem box30499_9_gram4_run : box30499_9_gram3_left.bind (run row30499Orientation.signs 20 0x754171b954b7b49774a591a4b7627562547154b7b49774a5a975b175b765b265a15475a265a2a152) = box30499_9_gram4_run0 :=
  box30499_9_gram4_run0_eq

def box30499_9_gram4 : Tree 12 := .close 20 0x754171b954b7b49774a591a4b7627562547154b7b49774a5a975b175b765b265a15475a265a2a152
private theorem box30499_9_gram4_checked : box30499_9_gram4.checkToFrom row30499Orientation.signs (fun _ => false) box30499_9_gram3_left = true :=
  Tree.checkToFrom_close_eq box30499_9_gram4_run (by decide +kernel)

private def box30499_9_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30499_9_gram3_right.bind (run row30499Orientation.signs 32 0xa095a08590a450849574a954a054748384738073874384a243b1b39195715471425140515041316071b950a895b754b7b49797a574a571a540a5a975b475b175917591a461a4b194a194a9549754a05464a260a250a240a2a082547142514051a041504143b971b995b754b7b49797a574a542a571a540a5a975b475917591a4a1947194a954806350a2a0825471b3714051504195b754b763a7b49797a574a571a540a5a975b475b1759175a1b471b4a954806350a2a382a08254714051712095b754b763a732a7b497a38774a521a5b4756475b175a194806387a286a270a250a2a082ba62b7627562547154b791b763a7b497a38787a574a582a5a975b475b175b765b26575a265a2a152))).map Grid.toRows)
private def box30499_9_gram5_run0 : Option (Grid 12) := box30499_9_gram5_run0Rows.map Grid.ofRows
private theorem box30499_9_gram5_run0_eq : (box30499_9_gram3_right.bind (run row30499Orientation.signs 32 0xa095a08590a450849574a954a054748384738073874384a243b1b39195715471425140515041316071b950a895b754b7b49797a574a571a540a5a975b475b175917591a461a4b194a194a9549754a05464a260a250a240a2a082547142514051a041504143b971b995b754b7b49797a574a542a571a540a5a975b475917591a4a1947194a954806350a2a0825471b3714051504195b754b763a7b49797a574a571a540a5a975b475b1759175a1b471b4a954806350a2a382a08254714051712095b754b763a732a7b497a38774a521a5b4756475b175a194806387a286a270a250a2a082ba62b7627562547154b791b763a7b497a38787a574a582a5a975b475b175b765b26575a265a2a152)) = box30499_9_gram5_run0 := by decide +kernel

private def box30499_9_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30499_9_gram5_run0.bind (run row30499Orientation.signs 32 0xa095a08590a450849574a954a054748384738073874384a243b1b39195715471425140515041316071b950a895b754b7b49797a574a571a540a5a975b475b175917591a461a4b194a194a9549754a05464a260a250a240a2a082547142514051a041504143b971b995b754b7b49797a574a542a571a540a5a975b475917591a4a1947194a954806350a2a0825471b3714051504195b754b763a7b49797a574a571a540a5a975b475b1759175a1b471b4a954806350a2a382a08254714051712095b754b763a732a7b497a387))).map Grid.toRows)
private def box30499_9_gram5_run32 : Option (Grid 12) := box30499_9_gram5_run32Rows.map Grid.ofRows
private theorem box30499_9_gram5_run32_eq : (box30499_9_gram5_run0.bind (run row30499Orientation.signs 32 0xa095a08590a450849574a954a054748384738073874384a243b1b39195715471425140515041316071b950a895b754b7b49797a574a571a540a5a975b475b175917591a461a4b194a194a9549754a05464a260a250a240a2a082547142514051a041504143b971b995b754b7b49797a574a542a571a540a5a975b475917591a4a1947194a954806350a2a0825471b3714051504195b754b763a7b49797a574a571a540a5a975b475b1759175a1b471b4a954806350a2a382a08254714051712095b754b763a732a7b497a387)) = box30499_9_gram5_run32 := by decide +kernel

private def box30499_9_gram5_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30499_9_gram5_run32.bind (run row30499Orientation.signs 32 0xa095a08590a450849574a954a054748384738073874384a243b1b39195715471425140515041316071b950a895b754b7b49797a574a571a540a5a975b475b175917591a461a4b194a194a9549754a05464a260a250a240a2a082547142514051a041504143b971b995b754b7b49797a574a542a571a540a5a975b475917591a4a1947194a954806350a2a082))).map Grid.toRows)
private def box30499_9_gram5_run64 : Option (Grid 12) := box30499_9_gram5_run64Rows.map Grid.ofRows
private theorem box30499_9_gram5_run64_eq : (box30499_9_gram5_run32.bind (run row30499Orientation.signs 32 0xa095a08590a450849574a954a054748384738073874384a243b1b39195715471425140515041316071b950a895b754b7b49797a574a571a540a5a975b475b175917591a461a4b194a194a9549754a05464a260a250a240a2a082547142514051a041504143b971b995b754b7b49797a574a542a571a540a5a975b475917591a4a1947194a954806350a2a082)) = box30499_9_gram5_run64 := by decide +kernel

private def box30499_9_gram5_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30499_9_gram5_run64.bind (run row30499Orientation.signs 32 0xa095a08590a450849574a954a054748384738073874384a243b1b39195715471425140515041316071b950a895b754b7b49797a574a571a540a5a975b475b175917591a461a4b194a194a954))).map Grid.toRows)
private def box30499_9_gram5_run96 : Option (Grid 12) := box30499_9_gram5_run96Rows.map Grid.ofRows
private theorem box30499_9_gram5_run96_eq : (box30499_9_gram5_run64.bind (run row30499Orientation.signs 32 0xa095a08590a450849574a954a054748384738073874384a243b1b39195715471425140515041316071b950a895b754b7b49797a574a571a540a5a975b475b175917591a461a4b194a194a954)) = box30499_9_gram5_run96 := by decide +kernel

private def box30499_9_gram5_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30499_9_gram5_run96.bind (run row30499Orientation.signs 6 0xa095a08590a450849574a954))).map Grid.toRows)
private def box30499_9_gram5_run128 : Option (Grid 12) := box30499_9_gram5_run128Rows.map Grid.ofRows
private theorem box30499_9_gram5_run128_eq : (box30499_9_gram5_run96.bind (run row30499Orientation.signs 6 0xa095a08590a450849574a954)) = box30499_9_gram5_run128 := by decide +kernel

private theorem box30499_9_gram5_run : box30499_9_gram3_right.bind (run row30499Orientation.signs 134 0xa095a08590a450849574a954a054748384738073874384a243b1b39195715471425140515041316071b950a895b754b7b49797a574a571a540a5a975b475b175917591a461a4b194a194a9549754a05464a260a250a240a2a082547142514051a041504143b971b995b754b7b49797a574a542a571a540a5a975b475917591a4a1947194a954806350a2a0825471b3714051504195b754b763a7b49797a574a571a540a5a975b475b1759175a1b471b4a954806350a2a382a08254714051712095b754b763a732a7b497a38774a521a5b4756475b175a194806387a286a270a250a2a082ba62b7627562547154b791b763a7b497a38787a574a582a5a975b475b175b765b26575a265a2a152) = box30499_9_gram5_run128 :=
  run_from_eq row30499Orientation.signs 32 102 0xa095a08590a450849574a954a054748384738073874384a243b1b39195715471425140515041316071b950a895b754b7b49797a574a571a540a5a975b475b175917591a461a4b194a194a9549754a05464a260a250a240a2a082547142514051a041504143b971b995b754b7b49797a574a542a571a540a5a975b475917591a4a1947194a954806350a2a0825471b3714051504195b754b763a7b49797a574a571a540a5a975b475b1759175a1b471b4a954806350a2a382a08254714051712095b754b763a732a7b497a38774a521a5b4756475b175a194806387a286a270a250a2a082ba62b7627562547154b791b763a7b497a38787a574a582a5a975b475b175b765b26575a265a2a152 box30499_9_gram5_run0_eq (run_from_eq row30499Orientation.signs 32 70 0xa095a08590a450849574a954a054748384738073874384a243b1b39195715471425140515041316071b950a895b754b7b49797a574a571a540a5a975b475b175917591a461a4b194a194a9549754a05464a260a250a240a2a082547142514051a041504143b971b995b754b7b49797a574a542a571a540a5a975b475917591a4a1947194a954806350a2a0825471b3714051504195b754b763a7b49797a574a571a540a5a975b475b1759175a1b471b4a954806350a2a382a08254714051712095b754b763a732a7b497a387 box30499_9_gram5_run32_eq (run_from_eq row30499Orientation.signs 32 38 0xa095a08590a450849574a954a054748384738073874384a243b1b39195715471425140515041316071b950a895b754b7b49797a574a571a540a5a975b475b175917591a461a4b194a194a9549754a05464a260a250a240a2a082547142514051a041504143b971b995b754b7b49797a574a542a571a540a5a975b475917591a4a1947194a954806350a2a082 box30499_9_gram5_run64_eq (run_from_eq row30499Orientation.signs 32 6 0xa095a08590a450849574a954a054748384738073874384a243b1b39195715471425140515041316071b950a895b754b7b49797a574a571a540a5a975b475b175917591a461a4b194a194a954 box30499_9_gram5_run96_eq (box30499_9_gram5_run128_eq))))

def box30499_9_gram5 : Tree 12 := .close 134 0xa095a08590a450849574a954a054748384738073874384a243b1b39195715471425140515041316071b950a895b754b7b49797a574a571a540a5a975b475b175917591a461a4b194a194a9549754a05464a260a250a240a2a082547142514051a041504143b971b995b754b7b49797a574a542a571a540a5a975b475917591a4a1947194a954806350a2a0825471b3714051504195b754b763a7b49797a574a571a540a5a975b475b1759175a1b471b4a954806350a2a382a08254714051712095b754b763a732a7b497a38774a521a5b4756475b175a194806387a286a270a250a2a082ba62b7627562547154b791b763a7b497a38787a574a582a5a975b475b175b765b26575a265a2a152
private theorem box30499_9_gram5_checked : box30499_9_gram5.checkToFrom row30499Orientation.signs (fun _ => false) box30499_9_gram3_right = true :=
  Tree.checkToFrom_close_eq box30499_9_gram5_run (by decide +kernel)

def box30499_9_gram3 : Tree 12 := .split 9 0xa38254713260712060727562215065a250a2 5 10 (67315315986230) box30499_9_gram4 box30499_9_gram5
private theorem box30499_9_gram3_checked : box30499_9_gram3.checkToFrom row30499Orientation.signs (fun _ => false) box30499_9_gram1_right = true :=
  Tree.checkToFrom_split_eq box30499_9_gram3_run box30499_9_gram3_left_eq box30499_9_gram3_right_eq box30499_9_gram4_checked box30499_9_gram5_checked

def box30499_9_gram1 : Tree 12 := .split 12 0x547195b78173756231606150712065a26152215065a750a2 5 10 (54104308024929) box30499_9_gram2 box30499_9_gram3
private theorem box30499_9_gram1_checked : box30499_9_gram1.checkToFrom row30499Orientation.signs (fun _ => false) box30499_9_gram0_left = true :=
  Tree.checkToFrom_split_eq box30499_9_gram1_run box30499_9_gram1_left_eq box30499_9_gram1_right_eq box30499_9_gram2_checked box30499_9_gram3_checked

private theorem box30499_9_gram6_run : box30499_9_gram0_right.bind (run row30499Orientation.signs 0 0x0) = box30499_9_gram0_right :=
  run_from_zero row30499Orientation.signs 0 box30499_9_gram0_right

private def box30499_9_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30499Orientation.signs box30499_9_gram0_right 0 0 5 10 (106948339870132) false).map Grid.toRows)
private def box30499_9_gram6_left : Option (Grid 12) := box30499_9_gram6_leftRows.map Grid.ofRows
private theorem box30499_9_gram6_left_eq : splitChild? row30499Orientation.signs box30499_9_gram0_right 0 0 5 10 (106948339870132) false = box30499_9_gram6_left := by decide +kernel

private def box30499_9_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30499Orientation.signs box30499_9_gram0_right 0 0 5 10 (106948339870132) true).map Grid.toRows)
private def box30499_9_gram6_right : Option (Grid 12) := box30499_9_gram6_rightRows.map Grid.ofRows
private theorem box30499_9_gram6_right_eq : splitChild? row30499Orientation.signs box30499_9_gram0_right 0 0 5 10 (106948339870132) true = box30499_9_gram6_right := by decide +kernel

private def box30499_9_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30499_9_gram6_left.bind (run row30499Orientation.signs 8 0x42a66475547171207562215065a250a2))).map Grid.toRows)
private def box30499_9_gram7_run0 : Option (Grid 12) := box30499_9_gram7_run0Rows.map Grid.ofRows
private theorem box30499_9_gram7_run0_eq : (box30499_9_gram6_left.bind (run row30499Orientation.signs 8 0x42a66475547171207562215065a250a2)) = box30499_9_gram7_run0 := by decide +kernel

private theorem box30499_9_gram7_run : box30499_9_gram6_left.bind (run row30499Orientation.signs 8 0x42a66475547171207562215065a250a2) = box30499_9_gram7_run0 :=
  box30499_9_gram7_run0_eq

private def box30499_9_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30499Orientation.signs box30499_9_gram7_run0 0 0 5 10 (93737331908831) false).map Grid.toRows)
private def box30499_9_gram7_left : Option (Grid 12) := box30499_9_gram7_leftRows.map Grid.ofRows
private theorem box30499_9_gram7_left_eq : splitChild? row30499Orientation.signs box30499_9_gram7_run0 0 0 5 10 (93737331908831) false = box30499_9_gram7_left := by decide +kernel

private def box30499_9_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30499Orientation.signs box30499_9_gram7_run0 0 0 5 10 (93737331908831) true).map Grid.toRows)
private def box30499_9_gram7_right : Option (Grid 12) := box30499_9_gram7_rightRows.map Grid.ofRows
private theorem box30499_9_gram7_right_eq : splitChild? row30499Orientation.signs box30499_9_gram7_run0 0 0 5 10 (93737331908831) true = box30499_9_gram7_right := by decide +kernel

private def box30499_9_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30499_9_gram7_left.bind (run row30499Orientation.signs 27 0x70a2a082215063a75497a387328682b5b865806387a286a295b763a7a38782b5b86587a286a250a2a082b862b762756282a5b26565a2))).map Grid.toRows)
private def box30499_9_gram8_run0 : Option (Grid 12) := box30499_9_gram8_run0Rows.map Grid.ofRows
private theorem box30499_9_gram8_run0_eq : (box30499_9_gram7_left.bind (run row30499Orientation.signs 27 0x70a2a082215063a75497a387328682b5b865806387a286a295b763a7a38782b5b86587a286a250a2a082b862b762756282a5b26565a2)) = box30499_9_gram8_run0 := by decide +kernel

private theorem box30499_9_gram8_run : box30499_9_gram7_left.bind (run row30499Orientation.signs 27 0x70a2a082215063a75497a387328682b5b865806387a286a295b763a7a38782b5b86587a286a250a2a082b862b762756282a5b26565a2) = box30499_9_gram8_run0 :=
  box30499_9_gram8_run0_eq

private def box30499_9_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30499Orientation.signs box30499_9_gram8_run0 0 0 5 10 (87131827928181) false).map Grid.toRows)
private def box30499_9_gram8_left : Option (Grid 12) := box30499_9_gram8_leftRows.map Grid.ofRows
private theorem box30499_9_gram8_left_eq : splitChild? row30499Orientation.signs box30499_9_gram8_run0 0 0 5 10 (87131827928181) false = box30499_9_gram8_left := by decide +kernel

private def box30499_9_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30499Orientation.signs box30499_9_gram8_run0 0 0 5 10 (87131827928181) true).map Grid.toRows)
private def box30499_9_gram8_right : Option (Grid 12) := box30499_9_gram8_rightRows.map Grid.ofRows
private theorem box30499_9_gram8_right_eq : splitChild? row30499Orientation.signs box30499_9_gram8_run0 0 0 5 10 (87131827928181) true = box30499_9_gram8_right := by decide +kernel

private def box30499_9_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30499_9_gram8_left.bind (run row30499Orientation.signs 30 0x821082b581a521a5b865a1b4a1548073806387a286a2812054b763a7b497a38787a574a582a5ba75b475b175b765b265806375a265a2607254717120))).map Grid.toRows)
private def box30499_9_gram9_run0 : Option (Grid 12) := box30499_9_gram9_run0Rows.map Grid.ofRows
private theorem box30499_9_gram9_run0_eq : (box30499_9_gram8_left.bind (run row30499Orientation.signs 30 0x821082b581a521a5b865a1b4a1548073806387a286a2812054b763a7b497a38787a574a582a5ba75b475b175b765b265806375a265a2607254717120)) = box30499_9_gram9_run0 := by decide +kernel

private theorem box30499_9_gram9_run : box30499_9_gram8_left.bind (run row30499Orientation.signs 30 0x821082b581a521a5b865a1b4a1548073806387a286a2812054b763a7b497a38787a574a582a5ba75b475b175b765b265806375a265a2607254717120) = box30499_9_gram9_run0 :=
  box30499_9_gram9_run0_eq

def box30499_9_gram9 : Tree 12 := .close 30 0x821082b581a521a5b865a1b4a1548073806387a286a2812054b763a7b497a38787a574a582a5ba75b475b175b765b265806375a265a2607254717120
private theorem box30499_9_gram9_checked : box30499_9_gram9.checkToFrom row30499Orientation.signs (fun _ => false) box30499_9_gram8_left = true :=
  Tree.checkToFrom_close_eq box30499_9_gram9_run (by decide +kernel)

private def box30499_9_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30499_9_gram8_right.bind (run row30499Orientation.signs 32 0x541040ba54b7b49774a57495b475b0a450a49574a0549783985387a2a082b052984254714051504142807150923092ba53a832a7b4975497a3875386328682b574a542a571a590a540a5a975b865a1b4a194a9548073806387a286a284a270a260a250a2a382a082ba625471405153a895b754b763a7b497a387328687a574a582a542a5a975b475b1759175b765b265806375a265a250a2a382607254717120))).map Grid.toRows)
private def box30499_9_gram10_run0 : Option (Grid 12) := box30499_9_gram10_run0Rows.map Grid.ofRows
private theorem box30499_9_gram10_run0_eq : (box30499_9_gram8_right.bind (run row30499Orientation.signs 32 0x541040ba54b7b49774a57495b475b0a450a49574a0549783985387a2a082b052984254714051504142807150923092ba53a832a7b4975497a3875386328682b574a542a571a590a540a5a975b865a1b4a194a9548073806387a286a284a270a260a250a2a382a082ba625471405153a895b754b763a7b497a387328687a574a582a542a5a975b475b1759175b765b265806375a265a250a2a382607254717120)) = box30499_9_gram10_run0 := by decide +kernel

private def box30499_9_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30499_9_gram10_run0.bind (run row30499Orientation.signs 32 0x541040ba54b7b49774a57495b475b0a450a49574a0549783985387a2a082b052984254714051504142807150923092ba53a832a7b4975497a3875386328682b574a542a571a590a540a5a975b865a1b4a194a9548073806387a286a284a270a2))).map Grid.toRows)
private def box30499_9_gram10_run32 : Option (Grid 12) := box30499_9_gram10_run32Rows.map Grid.ofRows
private theorem box30499_9_gram10_run32_eq : (box30499_9_gram10_run0.bind (run row30499Orientation.signs 32 0x541040ba54b7b49774a57495b475b0a450a49574a0549783985387a2a082b052984254714051504142807150923092ba53a832a7b4975497a3875386328682b574a542a571a590a540a5a975b865a1b4a194a9548073806387a286a284a270a2)) = box30499_9_gram10_run32 := by decide +kernel

private def box30499_9_gram10_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30499_9_gram10_run32.bind (run row30499Orientation.signs 16 0x541040ba54b7b49774a57495b475b0a450a49574a0549783985387a2a082b052))).map Grid.toRows)
private def box30499_9_gram10_run64 : Option (Grid 12) := box30499_9_gram10_run64Rows.map Grid.ofRows
private theorem box30499_9_gram10_run64_eq : (box30499_9_gram10_run32.bind (run row30499Orientation.signs 16 0x541040ba54b7b49774a57495b475b0a450a49574a0549783985387a2a082b052)) = box30499_9_gram10_run64 := by decide +kernel

private theorem box30499_9_gram10_run : box30499_9_gram8_right.bind (run row30499Orientation.signs 80 0x541040ba54b7b49774a57495b475b0a450a49574a0549783985387a2a082b052984254714051504142807150923092ba53a832a7b4975497a3875386328682b574a542a571a590a540a5a975b865a1b4a194a9548073806387a286a284a270a260a250a2a382a082ba625471405153a895b754b763a7b497a387328687a574a582a542a5a975b475b1759175b765b265806375a265a250a2a382607254717120) = box30499_9_gram10_run64 :=
  run_from_eq row30499Orientation.signs 32 48 0x541040ba54b7b49774a57495b475b0a450a49574a0549783985387a2a082b052984254714051504142807150923092ba53a832a7b4975497a3875386328682b574a542a571a590a540a5a975b865a1b4a194a9548073806387a286a284a270a260a250a2a382a082ba625471405153a895b754b763a7b497a387328687a574a582a542a5a975b475b1759175b765b265806375a265a250a2a382607254717120 box30499_9_gram10_run0_eq (run_from_eq row30499Orientation.signs 32 16 0x541040ba54b7b49774a57495b475b0a450a49574a0549783985387a2a082b052984254714051504142807150923092ba53a832a7b4975497a3875386328682b574a542a571a590a540a5a975b865a1b4a194a9548073806387a286a284a270a2 box30499_9_gram10_run32_eq (box30499_9_gram10_run64_eq))

def box30499_9_gram10 : Tree 12 := .close 80 0x541040ba54b7b49774a57495b475b0a450a49574a0549783985387a2a082b052984254714051504142807150923092ba53a832a7b4975497a3875386328682b574a542a571a590a540a5a975b865a1b4a194a9548073806387a286a284a270a260a250a2a382a082ba625471405153a895b754b763a7b497a387328687a574a582a542a5a975b475b1759175b765b265806375a265a250a2a382607254717120
private theorem box30499_9_gram10_checked : box30499_9_gram10.checkToFrom row30499Orientation.signs (fun _ => false) box30499_9_gram8_right = true :=
  Tree.checkToFrom_close_eq box30499_9_gram10_run (by decide +kernel)

def box30499_9_gram8 : Tree 12 := .split 27 0x70a2a082215063a75497a387328682b5b865806387a286a295b763a7a38782b5b86587a286a250a2a082b862b762756282a5b26565a2 5 10 (87131827928181) box30499_9_gram9 box30499_9_gram10
private theorem box30499_9_gram8_checked : box30499_9_gram8.checkToFrom row30499Orientation.signs (fun _ => false) box30499_9_gram7_left = true :=
  Tree.checkToFrom_split_eq box30499_9_gram8_run box30499_9_gram8_left_eq box30499_9_gram8_right_eq box30499_9_gram9_checked box30499_9_gram10_checked

private def box30499_9_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30499_9_gram7_right.bind (run row30499Orientation.signs 18 0xa082712050a8806363a7a3756072215053a8a38787a286a270a250a2a08282a5b26565a2))).map Grid.toRows)
private def box30499_9_gram11_run0 : Option (Grid 12) := box30499_9_gram11_run0Rows.map Grid.ofRows
private theorem box30499_9_gram11_run0_eq : (box30499_9_gram7_right.bind (run row30499Orientation.signs 18 0xa082712050a8806363a7a3756072215053a8a38787a286a270a250a2a08282a5b26565a2)) = box30499_9_gram11_run0 := by decide +kernel

private theorem box30499_9_gram11_run : box30499_9_gram7_right.bind (run row30499Orientation.signs 18 0xa082712050a8806363a7a3756072215053a8a38787a286a270a250a2a08282a5b26565a2) = box30499_9_gram11_run0 :=
  box30499_9_gram11_run0_eq

private def box30499_9_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30499Orientation.signs box30499_9_gram11_run0 0 0 5 10 (100342835889481) false).map Grid.toRows)
private def box30499_9_gram11_left : Option (Grid 12) := box30499_9_gram11_leftRows.map Grid.ofRows
private theorem box30499_9_gram11_left_eq : splitChild? row30499Orientation.signs box30499_9_gram11_run0 0 0 5 10 (100342835889481) false = box30499_9_gram11_left := by decide +kernel

private def box30499_9_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30499Orientation.signs box30499_9_gram11_run0 0 0 5 10 (100342835889481) true).map Grid.toRows)
private def box30499_9_gram11_right : Option (Grid 12) := box30499_9_gram11_rightRows.map Grid.ofRows
private theorem box30499_9_gram11_right_eq : splitChild? row30499Orientation.signs box30499_9_gram11_run0 0 0 5 10 (100342835889481) true = box30499_9_gram11_right := by decide +kernel

private def box30499_9_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30499_9_gram11_left.bind (run row30499Orientation.signs 32 0x504140ba54b7b4977495b47595749783985350a2a0829842547140519230712092ba90ba95b732a7328684a574a542a5a9548063a9539753b0a270a2a382a0826072547171b02150712053a863a75497a387538632868073806387a286a2b0a270a260a250a2a082ba62215095b763a7a38787a582a5b765b26575a265a250a2))).map Grid.toRows)
private def box30499_9_gram12_run0 : Option (Grid 12) := box30499_9_gram12_run0Rows.map Grid.ofRows
private theorem box30499_9_gram12_run0_eq : (box30499_9_gram11_left.bind (run row30499Orientation.signs 32 0x504140ba54b7b4977495b47595749783985350a2a0829842547140519230712092ba90ba95b732a7328684a574a542a5a9548063a9539753b0a270a2a382a0826072547171b02150712053a863a75497a387538632868073806387a286a2b0a270a260a250a2a082ba62215095b763a7a38787a582a5b765b26575a265a250a2)) = box30499_9_gram12_run0 := by decide +kernel

private def box30499_9_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30499_9_gram12_run0.bind (run row30499Orientation.signs 32 0x504140ba54b7b4977495b47595749783985350a2a0829842547140519230712092ba90ba95b732a7328684a574a542a5a9548063a9539753b0a270a2a382a082))).map Grid.toRows)
private def box30499_9_gram12_run32 : Option (Grid 12) := box30499_9_gram12_run32Rows.map Grid.ofRows
private theorem box30499_9_gram12_run32_eq : (box30499_9_gram12_run0.bind (run row30499Orientation.signs 32 0x504140ba54b7b4977495b47595749783985350a2a0829842547140519230712092ba90ba95b732a7328684a574a542a5a9548063a9539753b0a270a2a382a082)) = box30499_9_gram12_run32 := by decide +kernel

private theorem box30499_9_gram12_run : box30499_9_gram11_left.bind (run row30499Orientation.signs 64 0x504140ba54b7b4977495b47595749783985350a2a0829842547140519230712092ba90ba95b732a7328684a574a542a5a9548063a9539753b0a270a2a382a0826072547171b02150712053a863a75497a387538632868073806387a286a2b0a270a260a250a2a082ba62215095b763a7a38787a582a5b765b26575a265a250a2) = box30499_9_gram12_run32 :=
  run_from_eq row30499Orientation.signs 32 32 0x504140ba54b7b4977495b47595749783985350a2a0829842547140519230712092ba90ba95b732a7328684a574a542a5a9548063a9539753b0a270a2a382a0826072547171b02150712053a863a75497a387538632868073806387a286a2b0a270a260a250a2a082ba62215095b763a7a38787a582a5b765b26575a265a250a2 box30499_9_gram12_run0_eq (box30499_9_gram12_run32_eq)

def box30499_9_gram12 : Tree 12 := .close 64 0x504140ba54b7b4977495b47595749783985350a2a0829842547140519230712092ba90ba95b732a7328684a574a542a5a9548063a9539753b0a270a2a382a0826072547171b02150712053a863a75497a387538632868073806387a286a2b0a270a260a250a2a082ba62215095b763a7a38787a582a5b765b26575a265a250a2
private theorem box30499_9_gram12_checked : box30499_9_gram12.checkToFrom row30499Orientation.signs (fun _ => false) box30499_9_gram11_left = true :=
  Tree.checkToFrom_close_eq box30499_9_gram12_run (by decide +kernel)

private def box30499_9_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30499_9_gram11_right.bind (run row30499Orientation.signs 32 0xa042405142ba54b7b49774a542a5b4759783985350a2a08298425471712092ba92b684a574a542a521a596759574a9548063975370a2a08260725471a1b071b02150712053a895b763a75497a387538674a521a5a3758063975387a286a2b0a270a250a2a082ba625471a1b0215053a850a895b763a7a387538687a582a5ba75a975a375b175b765b265b06575a265a2b0a250a2ba52))).map Grid.toRows)
private def box30499_9_gram13_run0 : Option (Grid 12) := box30499_9_gram13_run0Rows.map Grid.ofRows
private theorem box30499_9_gram13_run0_eq : (box30499_9_gram11_right.bind (run row30499Orientation.signs 32 0xa042405142ba54b7b49774a542a5b4759783985350a2a08298425471712092ba92b684a574a542a521a596759574a9548063975370a2a08260725471a1b071b02150712053a895b763a75497a387538674a521a5a3758063975387a286a2b0a270a250a2a082ba625471a1b0215053a850a895b763a7a387538687a582a5ba75a975a375b175b765b265b06575a265a2b0a250a2ba52)) = box30499_9_gram13_run0 := by decide +kernel

private def box30499_9_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30499_9_gram13_run0.bind (run row30499Orientation.signs 32 0xa042405142ba54b7b49774a542a5b4759783985350a2a08298425471712092ba92b684a574a542a521a596759574a9548063975370a2a08260725471a1b071b02150712053a895b763a75497a387538674a521a5a375))).map Grid.toRows)
private def box30499_9_gram13_run32 : Option (Grid 12) := box30499_9_gram13_run32Rows.map Grid.ofRows
private theorem box30499_9_gram13_run32_eq : (box30499_9_gram13_run0.bind (run row30499Orientation.signs 32 0xa042405142ba54b7b49774a542a5b4759783985350a2a08298425471712092ba92b684a574a542a521a596759574a9548063975370a2a08260725471a1b071b02150712053a895b763a75497a387538674a521a5a375)) = box30499_9_gram13_run32 := by decide +kernel

private def box30499_9_gram13_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30499_9_gram13_run32.bind (run row30499Orientation.signs 11 0xa042405142ba54b7b49774a542a5b4759783985350a2))).map Grid.toRows)
private def box30499_9_gram13_run64 : Option (Grid 12) := box30499_9_gram13_run64Rows.map Grid.ofRows
private theorem box30499_9_gram13_run64_eq : (box30499_9_gram13_run32.bind (run row30499Orientation.signs 11 0xa042405142ba54b7b49774a542a5b4759783985350a2)) = box30499_9_gram13_run64 := by decide +kernel

private theorem box30499_9_gram13_run : box30499_9_gram11_right.bind (run row30499Orientation.signs 75 0xa042405142ba54b7b49774a542a5b4759783985350a2a08298425471712092ba92b684a574a542a521a596759574a9548063975370a2a08260725471a1b071b02150712053a895b763a75497a387538674a521a5a3758063975387a286a2b0a270a250a2a082ba625471a1b0215053a850a895b763a7a387538687a582a5ba75a975a375b175b765b265b06575a265a2b0a250a2ba52) = box30499_9_gram13_run64 :=
  run_from_eq row30499Orientation.signs 32 43 0xa042405142ba54b7b49774a542a5b4759783985350a2a08298425471712092ba92b684a574a542a521a596759574a9548063975370a2a08260725471a1b071b02150712053a895b763a75497a387538674a521a5a3758063975387a286a2b0a270a250a2a082ba625471a1b0215053a850a895b763a7a387538687a582a5ba75a975a375b175b765b265b06575a265a2b0a250a2ba52 box30499_9_gram13_run0_eq (run_from_eq row30499Orientation.signs 32 11 0xa042405142ba54b7b49774a542a5b4759783985350a2a08298425471712092ba92b684a574a542a521a596759574a9548063975370a2a08260725471a1b071b02150712053a895b763a75497a387538674a521a5a375 box30499_9_gram13_run32_eq (box30499_9_gram13_run64_eq))

def box30499_9_gram13 : Tree 12 := .close 75 0xa042405142ba54b7b49774a542a5b4759783985350a2a08298425471712092ba92b684a574a542a521a596759574a9548063975370a2a08260725471a1b071b02150712053a895b763a75497a387538674a521a5a3758063975387a286a2b0a270a250a2a082ba625471a1b0215053a850a895b763a7a387538687a582a5ba75a975a375b175b765b265b06575a265a2b0a250a2ba52
private theorem box30499_9_gram13_checked : box30499_9_gram13.checkToFrom row30499Orientation.signs (fun _ => false) box30499_9_gram11_right = true :=
  Tree.checkToFrom_close_eq box30499_9_gram13_run (by decide +kernel)

def box30499_9_gram11 : Tree 12 := .split 18 0xa082712050a8806363a7a3756072215053a8a38787a286a270a250a2a08282a5b26565a2 5 10 (100342835889481) box30499_9_gram12 box30499_9_gram13
private theorem box30499_9_gram11_checked : box30499_9_gram11.checkToFrom row30499Orientation.signs (fun _ => false) box30499_9_gram7_right = true :=
  Tree.checkToFrom_split_eq box30499_9_gram11_run box30499_9_gram11_left_eq box30499_9_gram11_right_eq box30499_9_gram12_checked box30499_9_gram13_checked

def box30499_9_gram7 : Tree 12 := .split 8 0x42a66475547171207562215065a250a2 5 10 (93737331908831) box30499_9_gram8 box30499_9_gram11
private theorem box30499_9_gram7_checked : box30499_9_gram7.checkToFrom row30499Orientation.signs (fun _ => false) box30499_9_gram6_left = true :=
  Tree.checkToFrom_split_eq box30499_9_gram7_run box30499_9_gram7_left_eq box30499_9_gram7_right_eq box30499_9_gram8_checked box30499_9_gram11_checked

private def box30499_9_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30499_9_gram6_right.bind (run row30499Orientation.signs 13 0x42a6a97564757562547171b0b0a2ba62b7a5b2a565a254a2ba52))).map Grid.toRows)
private def box30499_9_gram14_run0 : Option (Grid 12) := box30499_9_gram14_run0Rows.map Grid.ofRows
private theorem box30499_9_gram14_run0_eq : (box30499_9_gram6_right.bind (run row30499Orientation.signs 13 0x42a6a97564757562547171b0b0a2ba62b7a5b2a565a254a2ba52)) = box30499_9_gram14_run0 := by decide +kernel

private theorem box30499_9_gram14_run : box30499_9_gram6_right.bind (run row30499Orientation.signs 13 0x42a6a97564757562547171b0b0a2ba62b7a5b2a565a254a2ba52) = box30499_9_gram14_run0 :=
  box30499_9_gram14_run0_eq

private def box30499_9_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30499Orientation.signs box30499_9_gram14_run0 0 0 5 10 (119090114372132) false).map Grid.toRows)
private def box30499_9_gram14_left : Option (Grid 12) := box30499_9_gram14_leftRows.map Grid.ofRows
private theorem box30499_9_gram14_left_eq : splitChild? row30499Orientation.signs box30499_9_gram14_run0 0 0 5 10 (119090114372132) false = box30499_9_gram14_left := by decide +kernel

private def box30499_9_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30499Orientation.signs box30499_9_gram14_run0 0 0 5 10 (119090114372132) true).map Grid.toRows)
private def box30499_9_gram14_right : Option (Grid 12) := box30499_9_gram14_rightRows.map Grid.ofRows
private theorem box30499_9_gram14_right_eq : splitChild? row30499Orientation.signs box30499_9_gram14_run0 0 0 5 10 (119090114372132) true = box30499_9_gram14_right := by decide +kernel

private def box30499_9_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30499_9_gram14_left.bind (run row30499Orientation.signs 32 0x92baa94292baa94292ba42a5806384a264a2a9425471a1b071b092ba53a863a7a38742a5a375b17587a286a26072a942547171b092ba53a8a38782b542a5b175b86587a286a2b0a270a2a082547171b082b5b175b86586a2b0a270a2a08271b0b8a582a5ba75b17575a265a2b8a0))).map Grid.toRows)
private def box30499_9_gram15_run0 : Option (Grid 12) := box30499_9_gram15_run0Rows.map Grid.ofRows
private theorem box30499_9_gram15_run0_eq : (box30499_9_gram14_left.bind (run row30499Orientation.signs 32 0x92baa94292baa94292ba42a5806384a264a2a9425471a1b071b092ba53a863a7a38742a5a375b17587a286a26072a942547171b092ba53a8a38782b542a5b175b86587a286a2b0a270a2a082547171b082b5b175b86586a2b0a270a2a08271b0b8a582a5ba75b17575a265a2b8a0)) = box30499_9_gram15_run0 := by decide +kernel

private def box30499_9_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30499_9_gram15_run0.bind (run row30499Orientation.signs 23 0x92baa94292baa94292ba42a5806384a264a2a9425471a1b071b092ba53a863a7a38742a5a375b17587a286a26072))).map Grid.toRows)
private def box30499_9_gram15_run32 : Option (Grid 12) := box30499_9_gram15_run32Rows.map Grid.ofRows
private theorem box30499_9_gram15_run32_eq : (box30499_9_gram15_run0.bind (run row30499Orientation.signs 23 0x92baa94292baa94292ba42a5806384a264a2a9425471a1b071b092ba53a863a7a38742a5a375b17587a286a26072)) = box30499_9_gram15_run32 := by decide +kernel

private theorem box30499_9_gram15_run : box30499_9_gram14_left.bind (run row30499Orientation.signs 55 0x92baa94292baa94292ba42a5806384a264a2a9425471a1b071b092ba53a863a7a38742a5a375b17587a286a26072a942547171b092ba53a8a38782b542a5b175b86587a286a2b0a270a2a082547171b082b5b175b86586a2b0a270a2a08271b0b8a582a5ba75b17575a265a2b8a0) = box30499_9_gram15_run32 :=
  run_from_eq row30499Orientation.signs 32 23 0x92baa94292baa94292ba42a5806384a264a2a9425471a1b071b092ba53a863a7a38742a5a375b17587a286a26072a942547171b092ba53a8a38782b542a5b175b86587a286a2b0a270a2a082547171b082b5b175b86586a2b0a270a2a08271b0b8a582a5ba75b17575a265a2b8a0 box30499_9_gram15_run0_eq (box30499_9_gram15_run32_eq)

private def box30499_9_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30499Orientation.signs box30499_9_gram15_run32 0 0 5 10 (113019227121132) false).map Grid.toRows)
private def box30499_9_gram15_left : Option (Grid 12) := box30499_9_gram15_leftRows.map Grid.ofRows
private theorem box30499_9_gram15_left_eq : splitChild? row30499Orientation.signs box30499_9_gram15_run32 0 0 5 10 (113019227121132) false = box30499_9_gram15_left := by decide +kernel

private def box30499_9_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30499Orientation.signs box30499_9_gram15_run32 0 0 5 10 (113019227121132) true).map Grid.toRows)
private def box30499_9_gram15_right : Option (Grid 12) := box30499_9_gram15_rightRows.map Grid.ofRows
private theorem box30499_9_gram15_right_eq : splitChild? row30499Orientation.signs box30499_9_gram15_run32 0 0 5 10 (113019227121132) true = box30499_9_gram15_right := by decide +kernel

private def box30499_9_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30499_9_gram15_left.bind (run row30499Orientation.signs 32 0xb0a4a0824051b04140ba54b7b49774a5b475b1759783806387a286a2b0a250a2a08240829842547171b092ba63a784a574a582a542a5ba75a375b175b765b26575a265a2a942))).map Grid.toRows)
private def box30499_9_gram16_run0 : Option (Grid 12) := box30499_9_gram16_run0Rows.map Grid.ofRows
private theorem box30499_9_gram16_run0_eq : (box30499_9_gram15_left.bind (run row30499Orientation.signs 32 0xb0a4a0824051b04140ba54b7b49774a5b475b1759783806387a286a2b0a250a2a08240829842547171b092ba63a784a574a582a542a5ba75a375b175b765b26575a265a2a942)) = box30499_9_gram16_run0 := by decide +kernel

private def box30499_9_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30499_9_gram16_run0.bind (run row30499Orientation.signs 3 0xb0a4a0824051))).map Grid.toRows)
private def box30499_9_gram16_run32 : Option (Grid 12) := box30499_9_gram16_run32Rows.map Grid.ofRows
private theorem box30499_9_gram16_run32_eq : (box30499_9_gram16_run0.bind (run row30499Orientation.signs 3 0xb0a4a0824051)) = box30499_9_gram16_run32 := by decide +kernel

private theorem box30499_9_gram16_run : box30499_9_gram15_left.bind (run row30499Orientation.signs 35 0xb0a4a0824051b04140ba54b7b49774a5b475b1759783806387a286a2b0a250a2a08240829842547171b092ba63a784a574a582a542a5ba75a375b175b765b26575a265a2a942) = box30499_9_gram16_run32 :=
  run_from_eq row30499Orientation.signs 32 3 0xb0a4a0824051b04140ba54b7b49774a5b475b1759783806387a286a2b0a250a2a08240829842547171b092ba63a784a574a582a542a5ba75a375b175b765b26575a265a2a942 box30499_9_gram16_run0_eq (box30499_9_gram16_run32_eq)

def box30499_9_gram16 : Tree 12 := .close 35 0xb0a4a0824051b04140ba54b7b49774a5b475b1759783806387a286a2b0a250a2a08240829842547171b092ba63a784a574a582a542a5ba75a375b175b765b26575a265a2a942
private theorem box30499_9_gram16_checked : box30499_9_gram16.checkToFrom row30499Orientation.signs (fun _ => false) box30499_9_gram15_left = true :=
  Tree.checkToFrom_close_eq box30499_9_gram16_run (by decide +kernel)

private def box30499_9_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30499_9_gram15_right.bind (run row30499Orientation.signs 32 0xb19797b571a5b795a185b175917595749174715497838173715387a274a2984254714251543121803160712092ba43b953a895b7b3a7318682b5b8a584a5b2a581a521a5ba75b475a37543756175b7657165216561a421a4a15475a265a254a2))).map Grid.toRows)
private def box30499_9_gram17_run0 : Option (Grid 12) := box30499_9_gram17_run0Rows.map Grid.ofRows
private theorem box30499_9_gram17_run0_eq : (box30499_9_gram15_right.bind (run row30499Orientation.signs 32 0xb19797b571a5b795a185b175917595749174715497838173715387a274a2984254714251543121803160712092ba43b953a895b7b3a7318682b5b8a584a5b2a581a521a5ba75b475a37543756175b7657165216561a421a4a15475a265a254a2)) = box30499_9_gram17_run0 := by decide +kernel

private def box30499_9_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30499_9_gram17_run0.bind (run row30499Orientation.signs 16 0xb19797b571a5b795a185b175917595749174715497838173715387a274a29842))).map Grid.toRows)
private def box30499_9_gram17_run32 : Option (Grid 12) := box30499_9_gram17_run32Rows.map Grid.ofRows
private theorem box30499_9_gram17_run32_eq : (box30499_9_gram17_run0.bind (run row30499Orientation.signs 16 0xb19797b571a5b795a185b175917595749174715497838173715387a274a29842)) = box30499_9_gram17_run32 := by decide +kernel

private theorem box30499_9_gram17_run : box30499_9_gram15_right.bind (run row30499Orientation.signs 48 0xb19797b571a5b795a185b175917595749174715497838173715387a274a2984254714251543121803160712092ba43b953a895b7b3a7318682b5b8a584a5b2a581a521a5ba75b475a37543756175b7657165216561a421a4a15475a265a254a2) = box30499_9_gram17_run32 :=
  run_from_eq row30499Orientation.signs 32 16 0xb19797b571a5b795a185b175917595749174715497838173715387a274a2984254714251543121803160712092ba43b953a895b7b3a7318682b5b8a584a5b2a581a521a5ba75b475a37543756175b7657165216561a421a4a15475a265a254a2 box30499_9_gram17_run0_eq (box30499_9_gram17_run32_eq)

def box30499_9_gram17 : Tree 12 := .close 48 0xb19797b571a5b795a185b175917595749174715497838173715387a274a2984254714251543121803160712092ba43b953a895b7b3a7318682b5b8a584a5b2a581a521a5ba75b475a37543756175b7657165216561a421a4a15475a265a254a2
private theorem box30499_9_gram17_checked : box30499_9_gram17.checkToFrom row30499Orientation.signs (fun _ => false) box30499_9_gram15_right = true :=
  Tree.checkToFrom_close_eq box30499_9_gram17_run (by decide +kernel)

def box30499_9_gram15 : Tree 12 := .split 55 0x92baa94292baa94292ba42a5806384a264a2a9425471a1b071b092ba53a863a7a38742a5a375b17587a286a26072a942547171b092ba53a8a38782b542a5b175b86587a286a2b0a270a2a082547171b082b5b175b86586a2b0a270a2a08271b0b8a582a5ba75b17575a265a2b8a0 5 10 (113019227121132) box30499_9_gram16 box30499_9_gram17
private theorem box30499_9_gram15_checked : box30499_9_gram15.checkToFrom row30499Orientation.signs (fun _ => false) box30499_9_gram14_left = true :=
  Tree.checkToFrom_split_eq box30499_9_gram15_run box30499_9_gram15_left_eq box30499_9_gram15_right_eq box30499_9_gram16_checked box30499_9_gram17_checked

private def box30499_9_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30499_9_gram14_right.bind (run row30499Orientation.signs 1 0xb2a5))).map Grid.toRows)
private def box30499_9_gram18_run0 : Option (Grid 12) := box30499_9_gram18_run0Rows.map Grid.ofRows
private theorem box30499_9_gram18_run0_eq : (box30499_9_gram14_right.bind (run row30499Orientation.signs 1 0xb2a5)) = box30499_9_gram18_run0 := by decide +kernel

private theorem box30499_9_gram18_run : box30499_9_gram14_right.bind (run row30499Orientation.signs 1 0xb2a5) = box30499_9_gram18_run0 :=
  box30499_9_gram18_run0_eq

def box30499_9_gram18 : Tree 12 := .close 1 0xb2a5
private theorem box30499_9_gram18_checked : box30499_9_gram18.checkToFrom row30499Orientation.signs (fun _ => false) box30499_9_gram14_right = true :=
  Tree.checkToFrom_close_eq box30499_9_gram18_run (by decide +kernel)

def box30499_9_gram14 : Tree 12 := .split 13 0x42a6a97564757562547171b0b0a2ba62b7a5b2a565a254a2ba52 5 10 (119090114372132) box30499_9_gram15 box30499_9_gram18
private theorem box30499_9_gram14_checked : box30499_9_gram14.checkToFrom row30499Orientation.signs (fun _ => false) box30499_9_gram6_right = true :=
  Tree.checkToFrom_split_eq box30499_9_gram14_run box30499_9_gram14_left_eq box30499_9_gram14_right_eq box30499_9_gram15_checked box30499_9_gram18_checked

def box30499_9_gram6 : Tree 12 := .split 0 0x0 5 10 (106948339870132) box30499_9_gram7 box30499_9_gram14
private theorem box30499_9_gram6_checked : box30499_9_gram6.checkToFrom row30499Orientation.signs (fun _ => false) box30499_9_gram0_right = true :=
  Tree.checkToFrom_split_eq box30499_9_gram6_run box30499_9_gram6_left_eq box30499_9_gram6_right_eq box30499_9_gram7_checked box30499_9_gram14_checked

def box30499_9_gram0 : Tree 12 := .split 10 0x87a270a265b742a7549770a6a08260828762a062 5 10 (80526323947531) box30499_9_gram1 box30499_9_gram6
private theorem box30499_9_gram0_checked : box30499_9_gram0.checkToFrom row30499Orientation.signs (fun _ => false) box30499_9_start = true :=
  Tree.checkToFrom_split_eq box30499_9_gram0_run box30499_9_gram0_left_eq box30499_9_gram0_right_eq box30499_9_gram1_checked box30499_9_gram6_checked

def box30499_9 : CoherenceTree 12 := .box box30499_9_gram0

theorem box30499_9_checked : box30499_9.withAngles row30499Pattern row30499Orientation.signs row30499Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30499Pattern) (s := row30499Orientation.signs) (cuts := row30499Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box30499_9_gram0)
    box30499_9_start_eq box30499_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
