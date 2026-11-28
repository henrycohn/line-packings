module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box07.Bounds

/-! # Gram checks for row 30498 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30498_7_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_7_gram3_right.bind (run row30498Orientation.signs 21 0xa27676a2a082a27676a2a27676a2a27676a22150a27676a270a6a27676a250a2a0828762a27676a2a062))).map Grid.toRows)
private def box30498_7_gram51_run0 : Option (Grid 12) := box30498_7_gram51_run0Rows.map Grid.ofRows
private theorem box30498_7_gram51_run0_eq : (box30498_7_gram3_right.bind (run row30498Orientation.signs 21 0xa27676a2a082a27676a2a27676a2a27676a22150a27676a270a6a27676a250a2a0828762a27676a2a062)) = box30498_7_gram51_run0 := by decide +kernel

private theorem box30498_7_gram51_run : box30498_7_gram3_right.bind (run row30498Orientation.signs 21 0xa27676a2a082a27676a2a27676a2a27676a22150a27676a270a6a27676a250a2a0828762a27676a2a062) = box30498_7_gram51_run0 :=
  box30498_7_gram51_run0_eq

private def box30498_7_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_7_gram51_run0 0 0 5 10 (60549685251279) false).map Grid.toRows)
private def box30498_7_gram51_left : Option (Grid 12) := box30498_7_gram51_leftRows.map Grid.ofRows
private theorem box30498_7_gram51_left_eq : splitChild? row30498Orientation.signs box30498_7_gram51_run0 0 0 5 10 (60549685251279) false = box30498_7_gram51_left := by decide +kernel

private def box30498_7_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_7_gram51_run0 0 0 5 10 (60549685251279) true).map Grid.toRows)
private def box30498_7_gram51_right : Option (Grid 12) := box30498_7_gram51_rightRows.map Grid.ofRows
private theorem box30498_7_gram51_right_eq : splitChild? row30498Orientation.signs box30498_7_gram51_run0 0 0 5 10 (60549685251279) true = box30498_7_gram51_right := by decide +kernel

private def box30498_7_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_7_gram51_left.bind (run row30498Orientation.signs 32 0x807387638063706386a263b1b391b3716371b7613160712071b963a7a38721a5b1759175b76591a4a194a38260727562a1526152326021507120a975917587a276a265a270a250a22150712095b763a7b7a6a276b76576a265a270a250a2a382a0826072ba62b7627562215032a7a387a276b26587a276a265a270a250a265a0))).map Grid.toRows)
private def box30498_7_gram52_run0 : Option (Grid 12) := box30498_7_gram52_run0Rows.map Grid.ofRows
private theorem box30498_7_gram52_run0_eq : (box30498_7_gram51_left.bind (run row30498Orientation.signs 32 0x807387638063706386a263b1b391b3716371b7613160712071b963a7a38721a5b1759175b76591a4a194a38260727562a1526152326021507120a975917587a276a265a270a250a22150712095b763a7b7a6a276b76576a265a270a250a2a382a0826072ba62b7627562215032a7a387a276b26587a276a265a270a250a265a0)) = box30498_7_gram52_run0 := by decide +kernel

private def box30498_7_gram52_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_7_gram52_run0.bind (run row30498Orientation.signs 32 0x807387638063706386a263b1b391b3716371b7613160712071b963a7a38721a5b1759175b76591a4a194a38260727562a1526152326021507120a975917587a2))).map Grid.toRows)
private def box30498_7_gram52_run32 : Option (Grid 12) := box30498_7_gram52_run32Rows.map Grid.ofRows
private theorem box30498_7_gram52_run32_eq : (box30498_7_gram52_run0.bind (run row30498Orientation.signs 32 0x807387638063706386a263b1b391b3716371b7613160712071b963a7a38721a5b1759175b76591a4a194a38260727562a1526152326021507120a975917587a2)) = box30498_7_gram52_run32 := by decide +kernel

private theorem box30498_7_gram52_run : box30498_7_gram51_left.bind (run row30498Orientation.signs 64 0x807387638063706386a263b1b391b3716371b7613160712071b963a7a38721a5b1759175b76591a4a194a38260727562a1526152326021507120a975917587a276a265a270a250a22150712095b763a7b7a6a276b76576a265a270a250a2a382a0826072ba62b7627562215032a7a387a276b26587a276a265a270a250a265a0) = box30498_7_gram52_run32 :=
  run_from_eq row30498Orientation.signs 32 32 0x807387638063706386a263b1b391b3716371b7613160712071b963a7a38721a5b1759175b76591a4a194a38260727562a1526152326021507120a975917587a276a265a270a250a22150712095b763a7b7a6a276b76576a265a270a250a2a382a0826072ba62b7627562215032a7a387a276b26587a276a265a270a250a265a0 box30498_7_gram52_run0_eq (box30498_7_gram52_run32_eq)

def box30498_7_gram52 : Tree 12 := .close 64 0x807387638063706386a263b1b391b3716371b7613160712071b963a7a38721a5b1759175b76591a4a194a38260727562a1526152326021507120a975917587a276a265a270a250a22150712095b763a7b7a6a276b76576a265a270a250a2a382a0826072ba62b7627562215032a7a387a276b26587a276a265a270a250a265a0
private theorem box30498_7_gram52_checked : box30498_7_gram52.checkToFrom row30498Orientation.signs (fun _ => false) box30498_7_gram51_left = true :=
  Tree.checkToFrom_close_eq box30498_7_gram52_run (by decide +kernel)

private def box30498_7_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_7_gram51_right.bind (run row30498Orientation.signs 20 0xa1527120a27676a270a22150a276807387a276a250a2a082b76265a7a27682a5b26576a265a2a120))).map Grid.toRows)
private def box30498_7_gram53_run0 : Option (Grid 12) := box30498_7_gram53_run0Rows.map Grid.ofRows
private theorem box30498_7_gram53_run0_eq : (box30498_7_gram51_right.bind (run row30498Orientation.signs 20 0xa1527120a27676a270a22150a276807387a276a250a2a082b76265a7a27682a5b26576a265a2a120)) = box30498_7_gram53_run0 := by decide +kernel

private theorem box30498_7_gram53_run : box30498_7_gram51_right.bind (run row30498Orientation.signs 20 0xa1527120a27676a270a22150a276807387a276a250a2a082b76265a7a27682a5b26576a265a2a120) = box30498_7_gram53_run0 :=
  box30498_7_gram53_run0_eq

private def box30498_7_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_7_gram53_run0 0 0 5 10 (80251227140529) false).map Grid.toRows)
private def box30498_7_gram53_left : Option (Grid 12) := box30498_7_gram53_leftRows.map Grid.ofRows
private theorem box30498_7_gram53_left_eq : splitChild? row30498Orientation.signs box30498_7_gram53_run0 0 0 5 10 (80251227140529) false = box30498_7_gram53_left := by decide +kernel

private def box30498_7_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_7_gram53_run0 0 0 5 10 (80251227140529) true).map Grid.toRows)
private def box30498_7_gram53_right : Option (Grid 12) := box30498_7_gram53_rightRows.map Grid.ofRows
private theorem box30498_7_gram53_right_eq : splitChild? row30498Orientation.signs box30498_7_gram53_run0 0 0 5 10 (80251227140529) true = box30498_7_gram53_right := by decide +kernel

private def box30498_7_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_7_gram53_left.bind (run row30498Orientation.signs 18 0x21b521a5b1a4a154ba62a152b4715471215054b7b497b175b765b26575a265a250a254a1))).map Grid.toRows)
private def box30498_7_gram54_run0 : Option (Grid 12) := box30498_7_gram54_run0Rows.map Grid.ofRows
private theorem box30498_7_gram54_run0_eq : (box30498_7_gram53_left.bind (run row30498Orientation.signs 18 0x21b521a5b1a4a154ba62a152b4715471215054b7b497b175b765b26575a265a250a254a1)) = box30498_7_gram54_run0 := by decide +kernel

private theorem box30498_7_gram54_run : box30498_7_gram53_left.bind (run row30498Orientation.signs 18 0x21b521a5b1a4a154ba62a152b4715471215054b7b497b175b765b26575a265a250a254a1) = box30498_7_gram54_run0 :=
  box30498_7_gram54_run0_eq

def box30498_7_gram54 : Tree 12 := .close 18 0x21b521a5b1a4a154ba62a152b4715471215054b7b497b175b765b26575a265a250a254a1
private theorem box30498_7_gram54_checked : box30498_7_gram54.checkToFrom row30498Orientation.signs (fun _ => false) box30498_7_gram53_left = true :=
  Tree.checkToFrom_close_eq box30498_7_gram54_run (by decide +kernel)

private def box30498_7_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_7_gram53_right.bind (run row30498Orientation.signs 29 0x60b5b0a450a4a08240515041b497549740a5b475807387a2b0a270a250a2a082ba62b7627562b052547195b754b7b49782a5b765b26575a265a2))).map Grid.toRows)
private def box30498_7_gram55_run0 : Option (Grid 12) := box30498_7_gram55_run0Rows.map Grid.ofRows
private theorem box30498_7_gram55_run0_eq : (box30498_7_gram53_right.bind (run row30498Orientation.signs 29 0x60b5b0a450a4a08240515041b497549740a5b475807387a2b0a270a250a2a082ba62b7627562b052547195b754b7b49782a5b765b26575a265a2)) = box30498_7_gram55_run0 := by decide +kernel

private theorem box30498_7_gram55_run : box30498_7_gram53_right.bind (run row30498Orientation.signs 29 0x60b5b0a450a4a08240515041b497549740a5b475807387a2b0a270a250a2a082ba62b7627562b052547195b754b7b49782a5b765b26575a265a2) = box30498_7_gram55_run0 :=
  box30498_7_gram55_run0_eq

def box30498_7_gram55 : Tree 12 := .close 29 0x60b5b0a450a4a08240515041b497549740a5b475807387a2b0a270a250a2a082ba62b7627562b052547195b754b7b49782a5b765b26575a265a2
private theorem box30498_7_gram55_checked : box30498_7_gram55.checkToFrom row30498Orientation.signs (fun _ => false) box30498_7_gram53_right = true :=
  Tree.checkToFrom_close_eq box30498_7_gram55_run (by decide +kernel)

def box30498_7_gram53 : Tree 12 := .split 20 0xa1527120a27676a270a22150a276807387a276a250a2a082b76265a7a27682a5b26576a265a2a120 5 10 (80251227140529) box30498_7_gram54 box30498_7_gram55
private theorem box30498_7_gram53_checked : box30498_7_gram53.checkToFrom row30498Orientation.signs (fun _ => false) box30498_7_gram51_right = true :=
  Tree.checkToFrom_split_eq box30498_7_gram53_run box30498_7_gram53_left_eq box30498_7_gram53_right_eq box30498_7_gram54_checked box30498_7_gram55_checked

def box30498_7_gram51 : Tree 12 := .split 21 0xa27676a2a082a27676a2a27676a2a27676a22150a27676a270a6a27676a250a2a0828762a27676a2a062 5 10 (60549685251279) box30498_7_gram52 box30498_7_gram53
theorem box30498_7_gram51_checked : box30498_7_gram51.checkToFrom row30498Orientation.signs (fun _ => false) box30498_7_gram3_right = true :=
  Tree.checkToFrom_split_eq box30498_7_gram51_run box30498_7_gram51_left_eq box30498_7_gram51_right_eq box30498_7_gram52_checked box30498_7_gram53_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
