module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8434Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8434Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 8434 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box8434_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row8434Pattern row8434Cuts (204526754952379, 204896190859312)))).map Grid.toRows)
private def box8434_2_start : Option (Grid 12) := box8434_2_startRows.map Grid.ofRows
private theorem box8434_2_start_eq : (some (angleStart row8434Pattern row8434Cuts (204526754952379, 204896190859312))) = box8434_2_start := by decide +kernel

private def box8434_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_2_start.bind (run row8434Orientation.signs 20 0x3210213032102130321021303210403154b976a864a887a6ba95b49575b498748174807471434371))).map Grid.toRows)
private def box8434_2_gram0_run0 : Option (Grid 12) := box8434_2_gram0_run0Rows.map Grid.ofRows
private theorem box8434_2_gram0_run0_eq : (box8434_2_start.bind (run row8434Orientation.signs 20 0x3210213032102130321021303210403154b976a864a887a6ba95b49575b498748174807471434371)) = box8434_2_gram0_run0 := by decide +kernel

private theorem box8434_2_gram0_run : box8434_2_start.bind (run row8434Orientation.signs 20 0x3210213032102130321021303210403154b976a864a887a6ba95b49575b498748174807471434371) = box8434_2_gram0_run0 :=
  box8434_2_gram0_run0_eq

private def box8434_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_2_gram0_run0 0 0 1 8 (124331652198411) false).map Grid.toRows)
private def box8434_2_gram0_left : Option (Grid 12) := box8434_2_gram0_leftRows.map Grid.ofRows
private theorem box8434_2_gram0_left_eq : splitChild? row8434Orientation.signs box8434_2_gram0_run0 0 0 1 8 (124331652198411) false = box8434_2_gram0_left := by decide +kernel

private def box8434_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_2_gram0_run0 0 0 1 8 (124331652198411) true).map Grid.toRows)
private def box8434_2_gram0_right : Option (Grid 12) := box8434_2_gram0_rightRows.map Grid.ofRows
private theorem box8434_2_gram0_right_eq : splitChild? row8434Orientation.signs box8434_2_gram0_run0 0 0 1 8 (124331652198411) true = box8434_2_gram0_right := by decide +kernel

private def box8434_2_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_2_gram0_left.bind (run row8434Orientation.signs 2 0xa1846184))).map Grid.toRows)
private def box8434_2_gram1_run0 : Option (Grid 12) := box8434_2_gram1_run0Rows.map Grid.ofRows
private theorem box8434_2_gram1_run0_eq : (box8434_2_gram0_left.bind (run row8434Orientation.signs 2 0xa1846184)) = box8434_2_gram1_run0 := by decide +kernel

private theorem box8434_2_gram1_run : box8434_2_gram0_left.bind (run row8434Orientation.signs 2 0xa1846184) = box8434_2_gram1_run0 :=
  box8434_2_gram1_run0_eq

private def box8434_2_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_2_gram1_run0 0 0 1 7 (66725396710347) false).map Grid.toRows)
private def box8434_2_gram1_left : Option (Grid 12) := box8434_2_gram1_leftRows.map Grid.ofRows
private theorem box8434_2_gram1_left_eq : splitChild? row8434Orientation.signs box8434_2_gram1_run0 0 0 1 7 (66725396710347) false = box8434_2_gram1_left := by decide +kernel

private def box8434_2_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_2_gram1_run0 0 0 1 7 (66725396710347) true).map Grid.toRows)
private def box8434_2_gram1_right : Option (Grid 12) := box8434_2_gram1_rightRows.map Grid.ofRows
private theorem box8434_2_gram1_right_eq : splitChild? row8434Orientation.signs box8434_2_gram1_run0 0 0 1 7 (66725396710347) true = box8434_2_gram1_right := by decide +kernel

private def box8434_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_2_gram1_left.bind (run row8434Orientation.signs 12 0x90744071804190a4a074a04191a4a1747043437140717031))).map Grid.toRows)
private def box8434_2_gram2_run0 : Option (Grid 12) := box8434_2_gram2_run0Rows.map Grid.ofRows
private theorem box8434_2_gram2_run0_eq : (box8434_2_gram1_left.bind (run row8434Orientation.signs 12 0x90744071804190a4a074a04191a4a1747043437140717031)) = box8434_2_gram2_run0 := by decide +kernel

private theorem box8434_2_gram2_run : box8434_2_gram1_left.bind (run row8434Orientation.signs 12 0x90744071804190a4a074a04191a4a1747043437140717031) = box8434_2_gram2_run0 :=
  box8434_2_gram2_run0_eq

private def box8434_2_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_2_gram2_run0 0 0 1 8 (84049382867961) false).map Grid.toRows)
private def box8434_2_gram2_left : Option (Grid 12) := box8434_2_gram2_leftRows.map Grid.ofRows
private theorem box8434_2_gram2_left_eq : splitChild? row8434Orientation.signs box8434_2_gram2_run0 0 0 1 8 (84049382867961) false = box8434_2_gram2_left := by decide +kernel

private def box8434_2_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_2_gram2_run0 0 0 1 8 (84049382867961) true).map Grid.toRows)
private def box8434_2_gram2_right : Option (Grid 12) := box8434_2_gram2_rightRows.map Grid.ofRows
private theorem box8434_2_gram2_right_eq : splitChild? row8434Orientation.signs box8434_2_gram2_run0 0 0 1 8 (84049382867961) true = box8434_2_gram2_right := by decide +kernel

private def box8434_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_2_gram2_left.bind (run row8434Orientation.signs 17 0x80966071612060a86074729676947691649176a864a872a861a8a894807198418741))).map Grid.toRows)
private def box8434_2_gram3_run0 : Option (Grid 12) := box8434_2_gram3_run0Rows.map Grid.ofRows
private theorem box8434_2_gram3_run0_eq : (box8434_2_gram2_left.bind (run row8434Orientation.signs 17 0x80966071612060a86074729676947691649176a864a872a861a8a894807198418741)) = box8434_2_gram3_run0 := by decide +kernel

private theorem box8434_2_gram3_run : box8434_2_gram2_left.bind (run row8434Orientation.signs 17 0x80966071612060a86074729676947691649176a864a872a861a8a894807198418741) = box8434_2_gram3_run0 :=
  box8434_2_gram3_run0_eq

private def box8434_2_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_2_gram3_run0 0 0 1 7 (41239463317116) false).map Grid.toRows)
private def box8434_2_gram3_left : Option (Grid 12) := box8434_2_gram3_leftRows.map Grid.ofRows
private theorem box8434_2_gram3_left_eq : splitChild? row8434Orientation.signs box8434_2_gram3_run0 0 0 1 7 (41239463317116) false = box8434_2_gram3_left := by decide +kernel

private def box8434_2_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_2_gram3_run0 0 0 1 7 (41239463317116) true).map Grid.toRows)
private def box8434_2_gram3_right : Option (Grid 12) := box8434_2_gram3_rightRows.map Grid.ofRows
private theorem box8434_2_gram3_right_eq : splitChild? row8434Orientation.signs box8434_2_gram3_run0 0 0 1 7 (41239463317116) true = box8434_2_gram3_right := by decide +kernel

private def box8434_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_2_gram3_left.bind (run row8434Orientation.signs 28 0x91529281986192612180817021306120321060a8219882968096928691a451a49874a174a074907470434371827180716071407187417031))).map Grid.toRows)
private def box8434_2_gram4_run0 : Option (Grid 12) := box8434_2_gram4_run0Rows.map Grid.ofRows
private theorem box8434_2_gram4_run0_eq : (box8434_2_gram3_left.bind (run row8434Orientation.signs 28 0x91529281986192612180817021306120321060a8219882968096928691a451a49874a174a074907470434371827180716071407187417031)) = box8434_2_gram4_run0 := by decide +kernel

private theorem box8434_2_gram4_run : box8434_2_gram3_left.bind (run row8434Orientation.signs 28 0x91529281986192612180817021306120321060a8219882968096928691a451a49874a174a074907470434371827180716071407187417031) = box8434_2_gram4_run0 :=
  box8434_2_gram4_run0_eq

def box8434_2_gram4 : Tree 12 := .close 28 0x91529281986192612180817021306120321060a8219882968096928691a451a49874a174a074907470434371827180716071407187417031
private theorem box8434_2_gram4_checked : box8434_2_gram4.checkToFrom row8434Orientation.signs (fun _ => false) box8434_2_gram3_left = true :=
  Tree.checkToFrom_close_eq box8434_2_gram4_run (by decide +kernel)

private def box8434_2_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_2_gram3_right.bind (run row8434Orientation.signs 3 0x107370818741))).map Grid.toRows)
private def box8434_2_gram5_run0 : Option (Grid 12) := box8434_2_gram5_run0Rows.map Grid.ofRows
private theorem box8434_2_gram5_run0_eq : (box8434_2_gram3_right.bind (run row8434Orientation.signs 3 0x107370818741)) = box8434_2_gram5_run0 := by decide +kernel

private theorem box8434_2_gram5_run : box8434_2_gram3_right.bind (run row8434Orientation.signs 3 0x107370818741) = box8434_2_gram5_run0 :=
  box8434_2_gram5_run0_eq

def box8434_2_gram5 : Tree 12 := .close 3 0x107370818741
private theorem box8434_2_gram5_checked : box8434_2_gram5.checkToFrom row8434Orientation.signs (fun _ => false) box8434_2_gram3_right = true :=
  Tree.checkToFrom_close_eq box8434_2_gram5_run (by decide +kernel)

def box8434_2_gram3 : Tree 12 := .split 17 0x80966071612060a86074729676947691649176a864a872a861a8a894807198418741 1 7 (41239463317116) box8434_2_gram4 box8434_2_gram5
private theorem box8434_2_gram3_checked : box8434_2_gram3.checkToFrom row8434Orientation.signs (fun _ => false) box8434_2_gram2_left = true :=
  Tree.checkToFrom_split_eq box8434_2_gram3_run box8434_2_gram3_left_eq box8434_2_gram3_right_eq box8434_2_gram4_checked box8434_2_gram5_checked

private def box8434_2_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_2_gram2_right.bind (run row8434Orientation.signs 1 0x61a8))).map Grid.toRows)
private def box8434_2_gram6_run0 : Option (Grid 12) := box8434_2_gram6_run0Rows.map Grid.ofRows
private theorem box8434_2_gram6_run0_eq : (box8434_2_gram2_right.bind (run row8434Orientation.signs 1 0x61a8)) = box8434_2_gram6_run0 := by decide +kernel

private theorem box8434_2_gram6_run : box8434_2_gram2_right.bind (run row8434Orientation.signs 1 0x61a8) = box8434_2_gram6_run0 :=
  box8434_2_gram6_run0_eq

private def box8434_2_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_2_gram6_run0 0 0 1 7 (41239463317116) false).map Grid.toRows)
private def box8434_2_gram6_left : Option (Grid 12) := box8434_2_gram6_leftRows.map Grid.ofRows
private theorem box8434_2_gram6_left_eq : splitChild? row8434Orientation.signs box8434_2_gram6_run0 0 0 1 7 (41239463317116) false = box8434_2_gram6_left := by decide +kernel

private def box8434_2_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_2_gram6_run0 0 0 1 7 (41239463317116) true).map Grid.toRows)
private def box8434_2_gram6_right : Option (Grid 12) := box8434_2_gram6_rightRows.map Grid.ofRows
private theorem box8434_2_gram6_right_eq : splitChild? row8434Orientation.signs box8434_2_gram6_run0 0 0 1 7 (41239463317116) true = box8434_2_gram6_right := by decide +kernel

private def box8434_2_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_2_gram6_left.bind (run row8434Orientation.signs 32 0x30b770b5b095b074907450747054b07350626591407154a051a061707540b340b0a5a0747054506254a17691759165916071617051a476916071407161a8b487a17491746074b0737043769143718741))).map Grid.toRows)
private def box8434_2_gram7_run0 : Option (Grid 12) := box8434_2_gram7_run0Rows.map Grid.ofRows
private theorem box8434_2_gram7_run0_eq : (box8434_2_gram6_left.bind (run row8434Orientation.signs 32 0x30b770b5b095b074907450747054b07350626591407154a051a061707540b340b0a5a0747054506254a17691759165916071617051a476916071407161a8b487a17491746074b0737043769143718741)) = box8434_2_gram7_run0 := by decide +kernel

private def box8434_2_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_2_gram7_run0.bind (run row8434Orientation.signs 8 0x30b770b5b095b074907450747054b073))).map Grid.toRows)
private def box8434_2_gram7_run32 : Option (Grid 12) := box8434_2_gram7_run32Rows.map Grid.ofRows
private theorem box8434_2_gram7_run32_eq : (box8434_2_gram7_run0.bind (run row8434Orientation.signs 8 0x30b770b5b095b074907450747054b073)) = box8434_2_gram7_run32 := by decide +kernel

private theorem box8434_2_gram7_run : box8434_2_gram6_left.bind (run row8434Orientation.signs 40 0x30b770b5b095b074907450747054b07350626591407154a051a061707540b340b0a5a0747054506254a17691759165916071617051a476916071407161a8b487a17491746074b0737043769143718741) = box8434_2_gram7_run32 :=
  run_from_eq row8434Orientation.signs 32 8 0x30b770b5b095b074907450747054b07350626591407154a051a061707540b340b0a5a0747054506254a17691759165916071617051a476916071407161a8b487a17491746074b0737043769143718741 box8434_2_gram7_run0_eq (box8434_2_gram7_run32_eq)

def box8434_2_gram7 : Tree 12 := .close 40 0x30b770b5b095b074907450747054b07350626591407154a051a061707540b340b0a5a0747054506254a17691759165916071617051a476916071407161a8b487a17491746074b0737043769143718741
private theorem box8434_2_gram7_checked : box8434_2_gram7.checkToFrom row8434Orientation.signs (fun _ => false) box8434_2_gram6_left = true :=
  Tree.checkToFrom_close_eq box8434_2_gram7_run (by decide +kernel)

private def box8434_2_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_2_gram6_right.bind (run row8434Orientation.signs 18 0x90869074605250a165919841617060a891a451a4a174a074769180716071407187417031))).map Grid.toRows)
private def box8434_2_gram8_run0 : Option (Grid 12) := box8434_2_gram8_run0Rows.map Grid.ofRows
private theorem box8434_2_gram8_run0_eq : (box8434_2_gram6_right.bind (run row8434Orientation.signs 18 0x90869074605250a165919841617060a891a451a4a174a074769180716071407187417031)) = box8434_2_gram8_run0 := by decide +kernel

private theorem box8434_2_gram8_run : box8434_2_gram6_right.bind (run row8434Orientation.signs 18 0x90869074605250a165919841617060a891a451a4a174a074769180716071407187417031) = box8434_2_gram8_run0 :=
  box8434_2_gram8_run0_eq

def box8434_2_gram8 : Tree 12 := .close 18 0x90869074605250a165919841617060a891a451a4a174a074769180716071407187417031
private theorem box8434_2_gram8_checked : box8434_2_gram8.checkToFrom row8434Orientation.signs (fun _ => false) box8434_2_gram6_right = true :=
  Tree.checkToFrom_close_eq box8434_2_gram8_run (by decide +kernel)

def box8434_2_gram6 : Tree 12 := .split 1 0x61a8 1 7 (41239463317116) box8434_2_gram7 box8434_2_gram8
private theorem box8434_2_gram6_checked : box8434_2_gram6.checkToFrom row8434Orientation.signs (fun _ => false) box8434_2_gram2_right = true :=
  Tree.checkToFrom_split_eq box8434_2_gram6_run box8434_2_gram6_left_eq box8434_2_gram6_right_eq box8434_2_gram7_checked box8434_2_gram8_checked

def box8434_2_gram2 : Tree 12 := .split 12 0x90744071804190a4a074a04191a4a1747043437140717031 1 8 (84049382867961) box8434_2_gram3 box8434_2_gram6
private theorem box8434_2_gram2_checked : box8434_2_gram2.checkToFrom row8434Orientation.signs (fun _ => false) box8434_2_gram1_left = true :=
  Tree.checkToFrom_split_eq box8434_2_gram2_run box8434_2_gram2_left_eq box8434_2_gram2_right_eq box8434_2_gram3_checked box8434_2_gram6_checked

private def box8434_2_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_2_gram1_right.bind (run row8434Orientation.signs 32 0x6071703161a8a397b48783a68296a8947694987493749074807450747143769164919071407187417031403164a8437176a861a8a397639791a4a894987493748374a174714398a143718741904193a491a4a174817471434371))).map Grid.toRows)
private def box8434_2_gram9_run0 : Option (Grid 12) := box8434_2_gram9_run0Rows.map Grid.ofRows
private theorem box8434_2_gram9_run0_eq : (box8434_2_gram1_right.bind (run row8434Orientation.signs 32 0x6071703161a8a397b48783a68296a8947694987493749074807450747143769164919071407187417031403164a8437176a861a8a397639791a4a894987493748374a174714398a143718741904193a491a4a174817471434371)) = box8434_2_gram9_run0 := by decide +kernel

private def box8434_2_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_2_gram9_run0.bind (run row8434Orientation.signs 13 0x6071703161a8a397b48783a68296a89476949874937490748074))).map Grid.toRows)
private def box8434_2_gram9_run32 : Option (Grid 12) := box8434_2_gram9_run32Rows.map Grid.ofRows
private theorem box8434_2_gram9_run32_eq : (box8434_2_gram9_run0.bind (run row8434Orientation.signs 13 0x6071703161a8a397b48783a68296a89476949874937490748074)) = box8434_2_gram9_run32 := by decide +kernel

private theorem box8434_2_gram9_run : box8434_2_gram1_right.bind (run row8434Orientation.signs 45 0x6071703161a8a397b48783a68296a8947694987493749074807450747143769164919071407187417031403164a8437176a861a8a397639791a4a894987493748374a174714398a143718741904193a491a4a174817471434371) = box8434_2_gram9_run32 :=
  run_from_eq row8434Orientation.signs 32 13 0x6071703161a8a397b48783a68296a8947694987493749074807450747143769164919071407187417031403164a8437176a861a8a397639791a4a894987493748374a174714398a143718741904193a491a4a174817471434371 box8434_2_gram9_run0_eq (box8434_2_gram9_run32_eq)

private def box8434_2_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_2_gram9_run32 0 0 1 8 (98878147880691) false).map Grid.toRows)
private def box8434_2_gram9_left : Option (Grid 12) := box8434_2_gram9_leftRows.map Grid.ofRows
private theorem box8434_2_gram9_left_eq : splitChild? row8434Orientation.signs box8434_2_gram9_run32 0 0 1 8 (98878147880691) false = box8434_2_gram9_left := by decide +kernel

private def box8434_2_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_2_gram9_run32 0 0 1 8 (98878147880691) true).map Grid.toRows)
private def box8434_2_gram9_right : Option (Grid 12) := box8434_2_gram9_rightRows.map Grid.ofRows
private theorem box8434_2_gram9_right_eq : splitChild? row8434Orientation.signs box8434_2_gram9_run32 0 0 1 8 (98878147880691) true = box8434_2_gram9_right := by decide +kernel

private def box8434_2_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_2_gram9_left.bind (run row8434Orientation.signs 24 0x928182719261925151a07290219051b961a8a09782969286908691a451a4a894b18471849874a1838371807187418031))).map Grid.toRows)
private def box8434_2_gram10_run0 : Option (Grid 12) := box8434_2_gram10_run0Rows.map Grid.ofRows
private theorem box8434_2_gram10_run0_eq : (box8434_2_gram9_left.bind (run row8434Orientation.signs 24 0x928182719261925151a07290219051b961a8a09782969286908691a451a4a894b18471849874a1838371807187418031)) = box8434_2_gram10_run0 := by decide +kernel

private theorem box8434_2_gram10_run : box8434_2_gram9_left.bind (run row8434Orientation.signs 24 0x928182719261925151a07290219051b961a8a09782969286908691a451a4a894b18471849874a1838371807187418031) = box8434_2_gram10_run0 :=
  box8434_2_gram10_run0_eq

def box8434_2_gram10 : Tree 12 := .close 24 0x928182719261925151a07290219051b961a8a09782969286908691a451a4a894b18471849874a1838371807187418031
private theorem box8434_2_gram10_checked : box8434_2_gram10.checkToFrom row8434Orientation.signs (fun _ => false) box8434_2_gram9_left = true :=
  Tree.checkToFrom_close_eq box8434_2_gram10_run (by decide +kernel)

private theorem box8434_2_gram11_run : box8434_2_gram9_right.bind (run row8434Orientation.signs 0 0x0) = box8434_2_gram9_right :=
  run_from_zero row8434Orientation.signs 0 box8434_2_gram9_right

private def box8434_2_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_2_gram9_right 0 0 1 7 (86715940831935) false).map Grid.toRows)
private def box8434_2_gram11_left : Option (Grid 12) := box8434_2_gram11_leftRows.map Grid.ofRows
private theorem box8434_2_gram11_left_eq : splitChild? row8434Orientation.signs box8434_2_gram9_right 0 0 1 7 (86715940831935) false = box8434_2_gram11_left := by decide +kernel

private def box8434_2_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_2_gram9_right 0 0 1 7 (86715940831935) true).map Grid.toRows)
private def box8434_2_gram11_right : Option (Grid 12) := box8434_2_gram11_rightRows.map Grid.ofRows
private theorem box8434_2_gram11_right_eq : splitChild? row8434Orientation.signs box8434_2_gram9_right 0 0 1 7 (86715940831935) true = box8434_2_gram11_right := by decide +kernel

private def box8434_2_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_2_gram11_left.bind (run row8434Orientation.signs 22 0x9261925151a02190926061a860a8a0978096908691a451a4a8949874a1749074506280716071407187417031))).map Grid.toRows)
private def box8434_2_gram12_run0 : Option (Grid 12) := box8434_2_gram12_run0Rows.map Grid.ofRows
private theorem box8434_2_gram12_run0_eq : (box8434_2_gram11_left.bind (run row8434Orientation.signs 22 0x9261925151a02190926061a860a8a0978096908691a451a4a8949874a1749074506280716071407187417031)) = box8434_2_gram12_run0 := by decide +kernel

private theorem box8434_2_gram12_run : box8434_2_gram11_left.bind (run row8434Orientation.signs 22 0x9261925151a02190926061a860a8a0978096908691a451a4a8949874a1749074506280716071407187417031) = box8434_2_gram12_run0 :=
  box8434_2_gram12_run0_eq

def box8434_2_gram12 : Tree 12 := .close 22 0x9261925151a02190926061a860a8a0978096908691a451a4a8949874a1749074506280716071407187417031
private theorem box8434_2_gram12_checked : box8434_2_gram12.checkToFrom row8434Orientation.signs (fun _ => false) box8434_2_gram11_left = true :=
  Tree.checkToFrom_close_eq box8434_2_gram12_run (by decide +kernel)

private def box8434_2_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_2_gram11_right.bind (run row8434Orientation.signs 23 0x92819261925151a0219061a8a09782969286908691a451a49874a174907480747143437180716071407187417031))).map Grid.toRows)
private def box8434_2_gram13_run0 : Option (Grid 12) := box8434_2_gram13_run0Rows.map Grid.ofRows
private theorem box8434_2_gram13_run0_eq : (box8434_2_gram11_right.bind (run row8434Orientation.signs 23 0x92819261925151a0219061a8a09782969286908691a451a49874a174907480747143437180716071407187417031)) = box8434_2_gram13_run0 := by decide +kernel

private theorem box8434_2_gram13_run : box8434_2_gram11_right.bind (run row8434Orientation.signs 23 0x92819261925151a0219061a8a09782969286908691a451a49874a174907480747143437180716071407187417031) = box8434_2_gram13_run0 :=
  box8434_2_gram13_run0_eq

def box8434_2_gram13 : Tree 12 := .close 23 0x92819261925151a0219061a8a09782969286908691a451a49874a174907480747143437180716071407187417031
private theorem box8434_2_gram13_checked : box8434_2_gram13.checkToFrom row8434Orientation.signs (fun _ => false) box8434_2_gram11_right = true :=
  Tree.checkToFrom_close_eq box8434_2_gram13_run (by decide +kernel)

def box8434_2_gram11 : Tree 12 := .split 0 0x0 1 7 (86715940831935) box8434_2_gram12 box8434_2_gram13
private theorem box8434_2_gram11_checked : box8434_2_gram11.checkToFrom row8434Orientation.signs (fun _ => false) box8434_2_gram9_right = true :=
  Tree.checkToFrom_split_eq box8434_2_gram11_run box8434_2_gram11_left_eq box8434_2_gram11_right_eq box8434_2_gram12_checked box8434_2_gram13_checked

def box8434_2_gram9 : Tree 12 := .split 45 0x6071703161a8a397b48783a68296a8947694987493749074807450747143769164919071407187417031403164a8437176a861a8a397639791a4a894987493748374a174714398a143718741904193a491a4a174817471434371 1 8 (98878147880691) box8434_2_gram10 box8434_2_gram11
private theorem box8434_2_gram9_checked : box8434_2_gram9.checkToFrom row8434Orientation.signs (fun _ => false) box8434_2_gram1_right = true :=
  Tree.checkToFrom_split_eq box8434_2_gram9_run box8434_2_gram9_left_eq box8434_2_gram9_right_eq box8434_2_gram10_checked box8434_2_gram11_checked

def box8434_2_gram1 : Tree 12 := .split 2 0xa1846184 1 7 (66725396710347) box8434_2_gram2 box8434_2_gram9
private theorem box8434_2_gram1_checked : box8434_2_gram1.checkToFrom row8434Orientation.signs (fun _ => false) box8434_2_gram0_left = true :=
  Tree.checkToFrom_split_eq box8434_2_gram1_run box8434_2_gram1_left_eq box8434_2_gram1_right_eq box8434_2_gram2_checked box8434_2_gram9_checked

private def box8434_2_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_2_gram0_right.bind (run row8434Orientation.signs 1 0xb184))).map Grid.toRows)
private def box8434_2_gram14_run0 : Option (Grid 12) := box8434_2_gram14_run0Rows.map Grid.ofRows
private theorem box8434_2_gram14_run0_eq : (box8434_2_gram0_right.bind (run row8434Orientation.signs 1 0xb184)) = box8434_2_gram14_run0 := by decide +kernel

private theorem box8434_2_gram14_run : box8434_2_gram0_right.bind (run row8434Orientation.signs 1 0xb184) = box8434_2_gram14_run0 :=
  box8434_2_gram14_run0_eq

private def box8434_2_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_2_gram14_run0 0 0 1 7 (66725396710347) false).map Grid.toRows)
private def box8434_2_gram14_left : Option (Grid 12) := box8434_2_gram14_leftRows.map Grid.ofRows
private theorem box8434_2_gram14_left_eq : splitChild? row8434Orientation.signs box8434_2_gram14_run0 0 0 1 7 (66725396710347) false = box8434_2_gram14_left := by decide +kernel

private def box8434_2_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_2_gram14_run0 0 0 1 7 (66725396710347) true).map Grid.toRows)
private def box8434_2_gram14_right : Option (Grid 12) := box8434_2_gram14_rightRows.map Grid.ofRows
private theorem box8434_2_gram14_right_eq : splitChild? row8434Orientation.signs box8434_2_gram14_run0 0 0 1 7 (66725396710347) true = box8434_2_gram14_right := by decide +kernel

private def box8434_2_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_2_gram14_left.bind (run row8434Orientation.signs 6 0xa04161a991a451a4a174a197))).map Grid.toRows)
private def box8434_2_gram15_run0 : Option (Grid 12) := box8434_2_gram15_run0Rows.map Grid.ofRows
private theorem box8434_2_gram15_run0_eq : (box8434_2_gram14_left.bind (run row8434Orientation.signs 6 0xa04161a991a451a4a174a197)) = box8434_2_gram15_run0 := by decide +kernel

private theorem box8434_2_gram15_run : box8434_2_gram14_left.bind (run row8434Orientation.signs 6 0xa04161a991a451a4a174a197) = box8434_2_gram15_run0 :=
  box8434_2_gram15_run0_eq

private def box8434_2_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_2_gram15_run0 0 0 1 8 (164613921528861) false).map Grid.toRows)
private def box8434_2_gram15_left : Option (Grid 12) := box8434_2_gram15_leftRows.map Grid.ofRows
private theorem box8434_2_gram15_left_eq : splitChild? row8434Orientation.signs box8434_2_gram15_run0 0 0 1 8 (164613921528861) false = box8434_2_gram15_left := by decide +kernel

private def box8434_2_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_2_gram15_run0 0 0 1 8 (164613921528861) true).map Grid.toRows)
private def box8434_2_gram15_right : Option (Grid 12) := box8434_2_gram15_rightRows.map Grid.ofRows
private theorem box8434_2_gram15_right_eq : splitChild? row8434Orientation.signs box8434_2_gram15_run0 0 0 1 8 (164613921528861) true = box8434_2_gram15_right := by decide +kernel

private def box8434_2_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_2_gram15_left.bind (run row8434Orientation.signs 1 0x61a8))).map Grid.toRows)
private def box8434_2_gram16_run0 : Option (Grid 12) := box8434_2_gram16_run0Rows.map Grid.ofRows
private theorem box8434_2_gram16_run0_eq : (box8434_2_gram15_left.bind (run row8434Orientation.signs 1 0x61a8)) = box8434_2_gram16_run0 := by decide +kernel

private theorem box8434_2_gram16_run : box8434_2_gram15_left.bind (run row8434Orientation.signs 1 0x61a8) = box8434_2_gram16_run0 :=
  box8434_2_gram16_run0_eq

private def box8434_2_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_2_gram16_run0 0 0 1 7 (41239463317116) false).map Grid.toRows)
private def box8434_2_gram16_left : Option (Grid 12) := box8434_2_gram16_leftRows.map Grid.ofRows
private theorem box8434_2_gram16_left_eq : splitChild? row8434Orientation.signs box8434_2_gram16_run0 0 0 1 7 (41239463317116) false = box8434_2_gram16_left := by decide +kernel

private def box8434_2_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_2_gram16_run0 0 0 1 7 (41239463317116) true).map Grid.toRows)
private def box8434_2_gram16_right : Option (Grid 12) := box8434_2_gram16_rightRows.map Grid.ofRows
private theorem box8434_2_gram16_right_eq : splitChild? row8434Orientation.signs box8434_2_gram16_run0 0 0 1 7 (41239463317116) true = box8434_2_gram16_right := by decide +kernel

private def box8434_2_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_2_gram16_left.bind (run row8434Orientation.signs 6 0x74b8b471b187b174b4878741))).map Grid.toRows)
private def box8434_2_gram17_run0 : Option (Grid 12) := box8434_2_gram17_run0Rows.map Grid.ofRows
private theorem box8434_2_gram17_run0_eq : (box8434_2_gram16_left.bind (run row8434Orientation.signs 6 0x74b8b471b187b174b4878741)) = box8434_2_gram17_run0 := by decide +kernel

private theorem box8434_2_gram17_run : box8434_2_gram16_left.bind (run row8434Orientation.signs 6 0x74b8b471b187b174b4878741) = box8434_2_gram17_run0 :=
  box8434_2_gram17_run0_eq

def box8434_2_gram17 : Tree 12 := .close 6 0x74b8b471b187b174b4878741
private theorem box8434_2_gram17_checked : box8434_2_gram17.checkToFrom row8434Orientation.signs (fun _ => false) box8434_2_gram16_left = true :=
  Tree.checkToFrom_close_eq box8434_2_gram17_run (by decide +kernel)

private def box8434_2_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_2_gram16_right.bind (run row8434Orientation.signs 19 0x605265915091607151a0506250a1769165916071617061a8a1749174a0749074769140717031))).map Grid.toRows)
private def box8434_2_gram18_run0 : Option (Grid 12) := box8434_2_gram18_run0Rows.map Grid.ofRows
private theorem box8434_2_gram18_run0_eq : (box8434_2_gram16_right.bind (run row8434Orientation.signs 19 0x605265915091607151a0506250a1769165916071617061a8a1749174a0749074769140717031)) = box8434_2_gram18_run0 := by decide +kernel

private theorem box8434_2_gram18_run : box8434_2_gram16_right.bind (run row8434Orientation.signs 19 0x605265915091607151a0506250a1769165916071617061a8a1749174a0749074769140717031) = box8434_2_gram18_run0 :=
  box8434_2_gram18_run0_eq

def box8434_2_gram18 : Tree 12 := .close 19 0x605265915091607151a0506250a1769165916071617061a8a1749174a0749074769140717031
private theorem box8434_2_gram18_checked : box8434_2_gram18.checkToFrom row8434Orientation.signs (fun _ => false) box8434_2_gram16_right = true :=
  Tree.checkToFrom_close_eq box8434_2_gram18_run (by decide +kernel)

def box8434_2_gram16 : Tree 12 := .split 1 0x61a8 1 7 (41239463317116) box8434_2_gram17 box8434_2_gram18
private theorem box8434_2_gram16_checked : box8434_2_gram16.checkToFrom row8434Orientation.signs (fun _ => false) box8434_2_gram15_left = true :=
  Tree.checkToFrom_split_eq box8434_2_gram16_run box8434_2_gram16_left_eq box8434_2_gram16_right_eq box8434_2_gram17_checked box8434_2_gram18_checked

private def box8434_2_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_2_gram15_right.bind (run row8434Orientation.signs 6 0x6591617464717691759161a8))).map Grid.toRows)
private def box8434_2_gram19_run0 : Option (Grid 12) := box8434_2_gram19_run0Rows.map Grid.ofRows
private theorem box8434_2_gram19_run0_eq : (box8434_2_gram15_right.bind (run row8434Orientation.signs 6 0x6591617464717691759161a8)) = box8434_2_gram19_run0 := by decide +kernel

private theorem box8434_2_gram19_run : box8434_2_gram15_right.bind (run row8434Orientation.signs 6 0x6591617464717691759161a8) = box8434_2_gram19_run0 :=
  box8434_2_gram19_run0_eq

private def box8434_2_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_2_gram19_run0 0 0 1 7 (41239463317116) false).map Grid.toRows)
private def box8434_2_gram19_left : Option (Grid 12) := box8434_2_gram19_leftRows.map Grid.ofRows
private theorem box8434_2_gram19_left_eq : splitChild? row8434Orientation.signs box8434_2_gram19_run0 0 0 1 7 (41239463317116) false = box8434_2_gram19_left := by decide +kernel

private def box8434_2_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_2_gram19_run0 0 0 1 7 (41239463317116) true).map Grid.toRows)
private def box8434_2_gram19_right : Option (Grid 12) := box8434_2_gram19_rightRows.map Grid.ofRows
private theorem box8434_2_gram19_right_eq : splitChild? row8434Orientation.signs box8434_2_gram19_run0 0 0 1 7 (41239463317116) true = box8434_2_gram19_right := by decide +kernel

private def box8434_2_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_2_gram19_left.bind (run row8434Orientation.signs 2 0x74b88741))).map Grid.toRows)
private def box8434_2_gram20_run0 : Option (Grid 12) := box8434_2_gram20_run0Rows.map Grid.ofRows
private theorem box8434_2_gram20_run0_eq : (box8434_2_gram19_left.bind (run row8434Orientation.signs 2 0x74b88741)) = box8434_2_gram20_run0 := by decide +kernel

private theorem box8434_2_gram20_run : box8434_2_gram19_left.bind (run row8434Orientation.signs 2 0x74b88741) = box8434_2_gram20_run0 :=
  box8434_2_gram20_run0_eq

def box8434_2_gram20 : Tree 12 := .close 2 0x74b88741
private theorem box8434_2_gram20_checked : box8434_2_gram20.checkToFrom row8434Orientation.signs (fun _ => false) box8434_2_gram19_left = true :=
  Tree.checkToFrom_close_eq box8434_2_gram20_run (by decide +kernel)

private def box8434_2_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_2_gram19_right.bind (run row8434Orientation.signs 14 0x60526591509151a091a4a174a0749074607450745062607140717031))).map Grid.toRows)
private def box8434_2_gram21_run0 : Option (Grid 12) := box8434_2_gram21_run0Rows.map Grid.ofRows
private theorem box8434_2_gram21_run0_eq : (box8434_2_gram19_right.bind (run row8434Orientation.signs 14 0x60526591509151a091a4a174a0749074607450745062607140717031)) = box8434_2_gram21_run0 := by decide +kernel

private theorem box8434_2_gram21_run : box8434_2_gram19_right.bind (run row8434Orientation.signs 14 0x60526591509151a091a4a174a0749074607450745062607140717031) = box8434_2_gram21_run0 :=
  box8434_2_gram21_run0_eq

def box8434_2_gram21 : Tree 12 := .close 14 0x60526591509151a091a4a174a0749074607450745062607140717031
private theorem box8434_2_gram21_checked : box8434_2_gram21.checkToFrom row8434Orientation.signs (fun _ => false) box8434_2_gram19_right = true :=
  Tree.checkToFrom_close_eq box8434_2_gram21_run (by decide +kernel)

def box8434_2_gram19 : Tree 12 := .split 6 0x6591617464717691759161a8 1 7 (41239463317116) box8434_2_gram20 box8434_2_gram21
private theorem box8434_2_gram19_checked : box8434_2_gram19.checkToFrom row8434Orientation.signs (fun _ => false) box8434_2_gram15_right = true :=
  Tree.checkToFrom_split_eq box8434_2_gram19_run box8434_2_gram19_left_eq box8434_2_gram19_right_eq box8434_2_gram20_checked box8434_2_gram21_checked

def box8434_2_gram15 : Tree 12 := .split 6 0xa04161a991a451a4a174a197 1 8 (164613921528861) box8434_2_gram16 box8434_2_gram19
private theorem box8434_2_gram15_checked : box8434_2_gram15.checkToFrom row8434Orientation.signs (fun _ => false) box8434_2_gram14_left = true :=
  Tree.checkToFrom_split_eq box8434_2_gram15_run box8434_2_gram15_left_eq box8434_2_gram15_right_eq box8434_2_gram16_checked box8434_2_gram19_checked

private def box8434_2_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_2_gram14_right.bind (run row8434Orientation.signs 32 0x53a9a09791a451a4a174a0749074507471434371407170314031a397a0979374714343717143437171434371714343719071904170314031a19793a4917471434371))).map Grid.toRows)
private def box8434_2_gram22_run0 : Option (Grid 12) := box8434_2_gram22_run0Rows.map Grid.ofRows
private theorem box8434_2_gram22_run0_eq : (box8434_2_gram14_right.bind (run row8434Orientation.signs 32 0x53a9a09791a451a4a174a0749074507471434371407170314031a397a0979374714343717143437171434371714343719071904170314031a19793a4917471434371)) = box8434_2_gram22_run0 := by decide +kernel

private def box8434_2_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_2_gram22_run0.bind (run row8434Orientation.signs 1 0x53a9))).map Grid.toRows)
private def box8434_2_gram22_run32 : Option (Grid 12) := box8434_2_gram22_run32Rows.map Grid.ofRows
private theorem box8434_2_gram22_run32_eq : (box8434_2_gram22_run0.bind (run row8434Orientation.signs 1 0x53a9)) = box8434_2_gram22_run32 := by decide +kernel

private theorem box8434_2_gram22_run : box8434_2_gram14_right.bind (run row8434Orientation.signs 33 0x53a9a09791a451a4a174a0749074507471434371407170314031a397a0979374714343717143437171434371714343719071904170314031a19793a4917471434371) = box8434_2_gram22_run32 :=
  run_from_eq row8434Orientation.signs 32 1 0x53a9a09791a451a4a174a0749074507471434371407170314031a397a0979374714343717143437171434371714343719071904170314031a19793a4917471434371 box8434_2_gram22_run0_eq (box8434_2_gram22_run32_eq)

private def box8434_2_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_2_gram22_run32 0 0 1 8 (164613921528861) false).map Grid.toRows)
private def box8434_2_gram22_left : Option (Grid 12) := box8434_2_gram22_leftRows.map Grid.ofRows
private theorem box8434_2_gram22_left_eq : splitChild? row8434Orientation.signs box8434_2_gram22_run32 0 0 1 8 (164613921528861) false = box8434_2_gram22_left := by decide +kernel

private def box8434_2_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_2_gram22_run32 0 0 1 8 (164613921528861) true).map Grid.toRows)
private def box8434_2_gram22_right : Option (Grid 12) := box8434_2_gram22_rightRows.map Grid.ofRows
private theorem box8434_2_gram22_right_eq : splitChild? row8434Orientation.signs box8434_2_gram22_run32 0 0 1 8 (164613921528861) true = box8434_2_gram22_right := by decide +kernel

private def box8434_2_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_2_gram22_left.bind (run row8434Orientation.signs 3 0x769161a86184))).map Grid.toRows)
private def box8434_2_gram23_run0 : Option (Grid 12) := box8434_2_gram23_run0Rows.map Grid.ofRows
private theorem box8434_2_gram23_run0_eq : (box8434_2_gram22_left.bind (run row8434Orientation.signs 3 0x769161a86184)) = box8434_2_gram23_run0 := by decide +kernel

private theorem box8434_2_gram23_run : box8434_2_gram22_left.bind (run row8434Orientation.signs 3 0x769161a86184) = box8434_2_gram23_run0 :=
  box8434_2_gram23_run0_eq

private def box8434_2_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_2_gram23_run0 0 0 1 8 (144472786863636) false).map Grid.toRows)
private def box8434_2_gram23_left : Option (Grid 12) := box8434_2_gram23_leftRows.map Grid.ofRows
private theorem box8434_2_gram23_left_eq : splitChild? row8434Orientation.signs box8434_2_gram23_run0 0 0 1 8 (144472786863636) false = box8434_2_gram23_left := by decide +kernel

private def box8434_2_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_2_gram23_run0 0 0 1 8 (144472786863636) true).map Grid.toRows)
private def box8434_2_gram23_right : Option (Grid 12) := box8434_2_gram23_rightRows.map Grid.ofRows
private theorem box8434_2_gram23_right_eq : splitChild? row8434Orientation.signs box8434_2_gram23_run0 0 0 1 8 (144472786863636) true = box8434_2_gram23_right := by decide +kernel

private def box8434_2_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_2_gram23_left.bind (run row8434Orientation.signs 16 0x745054a74075507454a350626591607151a075405320506276916591607161a8))).map Grid.toRows)
private def box8434_2_gram24_run0 : Option (Grid 12) := box8434_2_gram24_run0Rows.map Grid.ofRows
private theorem box8434_2_gram24_run0_eq : (box8434_2_gram23_left.bind (run row8434Orientation.signs 16 0x745054a74075507454a350626591607151a075405320506276916591607161a8)) = box8434_2_gram24_run0 := by decide +kernel

private theorem box8434_2_gram24_run : box8434_2_gram23_left.bind (run row8434Orientation.signs 16 0x745054a74075507454a350626591607151a075405320506276916591607161a8) = box8434_2_gram24_run0 :=
  box8434_2_gram24_run0_eq

def box8434_2_gram24 : Tree 12 := .close 16 0x745054a74075507454a350626591607151a075405320506276916591607161a8
private theorem box8434_2_gram24_checked : box8434_2_gram24.checkToFrom row8434Orientation.signs (fun _ => false) box8434_2_gram23_left = true :=
  Tree.checkToFrom_close_eq box8434_2_gram24_run (by decide +kernel)

private def box8434_2_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_2_gram23_right.bind (run row8434Orientation.signs 15 0x54707540407554a350626591607151a05320506276916591607161a8a841))).map Grid.toRows)
private def box8434_2_gram25_run0 : Option (Grid 12) := box8434_2_gram25_run0Rows.map Grid.ofRows
private theorem box8434_2_gram25_run0_eq : (box8434_2_gram23_right.bind (run row8434Orientation.signs 15 0x54707540407554a350626591607151a05320506276916591607161a8a841)) = box8434_2_gram25_run0 := by decide +kernel

private theorem box8434_2_gram25_run : box8434_2_gram23_right.bind (run row8434Orientation.signs 15 0x54707540407554a350626591607151a05320506276916591607161a8a841) = box8434_2_gram25_run0 :=
  box8434_2_gram25_run0_eq

def box8434_2_gram25 : Tree 12 := .close 15 0x54707540407554a350626591607151a05320506276916591607161a8a841
private theorem box8434_2_gram25_checked : box8434_2_gram25.checkToFrom row8434Orientation.signs (fun _ => false) box8434_2_gram23_right = true :=
  Tree.checkToFrom_close_eq box8434_2_gram25_run (by decide +kernel)

def box8434_2_gram23 : Tree 12 := .split 3 0x769161a86184 1 8 (144472786863636) box8434_2_gram24 box8434_2_gram25
private theorem box8434_2_gram23_checked : box8434_2_gram23.checkToFrom row8434Orientation.signs (fun _ => false) box8434_2_gram22_left = true :=
  Tree.checkToFrom_split_eq box8434_2_gram23_run box8434_2_gram23_left_eq box8434_2_gram23_right_eq box8434_2_gram24_checked box8434_2_gram25_checked

private def box8434_2_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_2_gram22_right.bind (run row8434Orientation.signs 5 0x769151b961a8b1846184))).map Grid.toRows)
private def box8434_2_gram26_run0 : Option (Grid 12) := box8434_2_gram26_run0Rows.map Grid.ofRows
private theorem box8434_2_gram26_run0_eq : (box8434_2_gram22_right.bind (run row8434Orientation.signs 5 0x769151b961a8b1846184)) = box8434_2_gram26_run0 := by decide +kernel

private theorem box8434_2_gram26_run : box8434_2_gram22_right.bind (run row8434Orientation.signs 5 0x769151b961a8b1846184) = box8434_2_gram26_run0 :=
  box8434_2_gram26_run0_eq

private def box8434_2_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_2_gram26_run0 0 0 1 8 (184755056194086) false).map Grid.toRows)
private def box8434_2_gram26_left : Option (Grid 12) := box8434_2_gram26_leftRows.map Grid.ofRows
private theorem box8434_2_gram26_left_eq : splitChild? row8434Orientation.signs box8434_2_gram26_run0 0 0 1 8 (184755056194086) false = box8434_2_gram26_left := by decide +kernel

private def box8434_2_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_2_gram26_run0 0 0 1 8 (184755056194086) true).map Grid.toRows)
private def box8434_2_gram26_right : Option (Grid 12) := box8434_2_gram26_rightRows.map Grid.ofRows
private theorem box8434_2_gram26_right_eq : splitChild? row8434Orientation.signs box8434_2_gram26_run0 0 0 1 8 (184755056194086) true = box8434_2_gram26_right := by decide +kernel

private def box8434_2_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_2_gram26_left.bind (run row8434Orientation.signs 22 0x705454a35062659151a0754053405310507454a350626591607151a075405320506276916591607161a8a841))).map Grid.toRows)
private def box8434_2_gram27_run0 : Option (Grid 12) := box8434_2_gram27_run0Rows.map Grid.ofRows
private theorem box8434_2_gram27_run0_eq : (box8434_2_gram26_left.bind (run row8434Orientation.signs 22 0x705454a35062659151a0754053405310507454a350626591607151a075405320506276916591607161a8a841)) = box8434_2_gram27_run0 := by decide +kernel

private theorem box8434_2_gram27_run : box8434_2_gram26_left.bind (run row8434Orientation.signs 22 0x705454a35062659151a0754053405310507454a350626591607151a075405320506276916591607161a8a841) = box8434_2_gram27_run0 :=
  box8434_2_gram27_run0_eq

def box8434_2_gram27 : Tree 12 := .close 22 0x705454a35062659151a0754053405310507454a350626591607151a075405320506276916591607161a8a841
private theorem box8434_2_gram27_checked : box8434_2_gram27.checkToFrom row8434Orientation.signs (fun _ => false) box8434_2_gram26_left = true :=
  Tree.checkToFrom_close_eq box8434_2_gram27_run (by decide +kernel)

private def box8434_2_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_2_gram26_right.bind (run row8434Orientation.signs 1 0x61a8))).map Grid.toRows)
private def box8434_2_gram28_run0 : Option (Grid 12) := box8434_2_gram28_run0Rows.map Grid.ofRows
private theorem box8434_2_gram28_run0_eq : (box8434_2_gram26_right.bind (run row8434Orientation.signs 1 0x61a8)) = box8434_2_gram28_run0 := by decide +kernel

private theorem box8434_2_gram28_run : box8434_2_gram26_right.bind (run row8434Orientation.signs 1 0x61a8) = box8434_2_gram28_run0 :=
  box8434_2_gram28_run0_eq

private def box8434_2_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_2_gram28_run0 0 0 1 7 (86715940831935) false).map Grid.toRows)
private def box8434_2_gram28_left : Option (Grid 12) := box8434_2_gram28_leftRows.map Grid.ofRows
private theorem box8434_2_gram28_left_eq : splitChild? row8434Orientation.signs box8434_2_gram28_run0 0 0 1 7 (86715940831935) false = box8434_2_gram28_left := by decide +kernel

private def box8434_2_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_2_gram28_run0 0 0 1 7 (86715940831935) true).map Grid.toRows)
private def box8434_2_gram28_right : Option (Grid 12) := box8434_2_gram28_rightRows.map Grid.ofRows
private theorem box8434_2_gram28_right_eq : splitChild? row8434Orientation.signs box8434_2_gram28_run0 0 0 1 7 (86715940831935) true = box8434_2_gram28_right := by decide +kernel

private def box8434_2_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_2_gram28_left.bind (run row8434Orientation.signs 15 0x60526591509151a091a451a4a1746174a074907460745074769140717031))).map Grid.toRows)
private def box8434_2_gram29_run0 : Option (Grid 12) := box8434_2_gram29_run0Rows.map Grid.ofRows
private theorem box8434_2_gram29_run0_eq : (box8434_2_gram28_left.bind (run row8434Orientation.signs 15 0x60526591509151a091a451a4a1746174a074907460745074769140717031)) = box8434_2_gram29_run0 := by decide +kernel

private theorem box8434_2_gram29_run : box8434_2_gram28_left.bind (run row8434Orientation.signs 15 0x60526591509151a091a451a4a1746174a074907460745074769140717031) = box8434_2_gram29_run0 :=
  box8434_2_gram29_run0_eq

def box8434_2_gram29 : Tree 12 := .close 15 0x60526591509151a091a451a4a1746174a074907460745074769140717031
private theorem box8434_2_gram29_checked : box8434_2_gram29.checkToFrom row8434Orientation.signs (fun _ => false) box8434_2_gram28_left = true :=
  Tree.checkToFrom_close_eq box8434_2_gram29_run (by decide +kernel)

private def box8434_2_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_2_gram28_right.bind (run row8434Orientation.signs 18 0x60526591609150919071703151a061a8a09791a451a4a174907471434371907140717031))).map Grid.toRows)
private def box8434_2_gram30_run0 : Option (Grid 12) := box8434_2_gram30_run0Rows.map Grid.ofRows
private theorem box8434_2_gram30_run0_eq : (box8434_2_gram28_right.bind (run row8434Orientation.signs 18 0x60526591609150919071703151a061a8a09791a451a4a174907471434371907140717031)) = box8434_2_gram30_run0 := by decide +kernel

private theorem box8434_2_gram30_run : box8434_2_gram28_right.bind (run row8434Orientation.signs 18 0x60526591609150919071703151a061a8a09791a451a4a174907471434371907140717031) = box8434_2_gram30_run0 :=
  box8434_2_gram30_run0_eq

def box8434_2_gram30 : Tree 12 := .close 18 0x60526591609150919071703151a061a8a09791a451a4a174907471434371907140717031
private theorem box8434_2_gram30_checked : box8434_2_gram30.checkToFrom row8434Orientation.signs (fun _ => false) box8434_2_gram28_right = true :=
  Tree.checkToFrom_close_eq box8434_2_gram30_run (by decide +kernel)

def box8434_2_gram28 : Tree 12 := .split 1 0x61a8 1 7 (86715940831935) box8434_2_gram29 box8434_2_gram30
private theorem box8434_2_gram28_checked : box8434_2_gram28.checkToFrom row8434Orientation.signs (fun _ => false) box8434_2_gram26_right = true :=
  Tree.checkToFrom_split_eq box8434_2_gram28_run box8434_2_gram28_left_eq box8434_2_gram28_right_eq box8434_2_gram29_checked box8434_2_gram30_checked

def box8434_2_gram26 : Tree 12 := .split 5 0x769151b961a8b1846184 1 8 (184755056194086) box8434_2_gram27 box8434_2_gram28
private theorem box8434_2_gram26_checked : box8434_2_gram26.checkToFrom row8434Orientation.signs (fun _ => false) box8434_2_gram22_right = true :=
  Tree.checkToFrom_split_eq box8434_2_gram26_run box8434_2_gram26_left_eq box8434_2_gram26_right_eq box8434_2_gram27_checked box8434_2_gram28_checked

def box8434_2_gram22 : Tree 12 := .split 33 0x53a9a09791a451a4a174a0749074507471434371407170314031a397a0979374714343717143437171434371714343719071904170314031a19793a4917471434371 1 8 (164613921528861) box8434_2_gram23 box8434_2_gram26
private theorem box8434_2_gram22_checked : box8434_2_gram22.checkToFrom row8434Orientation.signs (fun _ => false) box8434_2_gram14_right = true :=
  Tree.checkToFrom_split_eq box8434_2_gram22_run box8434_2_gram22_left_eq box8434_2_gram22_right_eq box8434_2_gram23_checked box8434_2_gram26_checked

def box8434_2_gram14 : Tree 12 := .split 1 0xb184 1 7 (66725396710347) box8434_2_gram15 box8434_2_gram22
private theorem box8434_2_gram14_checked : box8434_2_gram14.checkToFrom row8434Orientation.signs (fun _ => false) box8434_2_gram0_right = true :=
  Tree.checkToFrom_split_eq box8434_2_gram14_run box8434_2_gram14_left_eq box8434_2_gram14_right_eq box8434_2_gram15_checked box8434_2_gram22_checked

def box8434_2_gram0 : Tree 12 := .split 20 0x3210213032102130321021303210403154b976a864a887a6ba95b49575b498748174807471434371 1 8 (124331652198411) box8434_2_gram1 box8434_2_gram14
private theorem box8434_2_gram0_checked : box8434_2_gram0.checkToFrom row8434Orientation.signs (fun _ => false) box8434_2_start = true :=
  Tree.checkToFrom_split_eq box8434_2_gram0_run box8434_2_gram0_left_eq box8434_2_gram0_right_eq box8434_2_gram1_checked box8434_2_gram14_checked

def box8434_2 : CoherenceTree 12 := .box box8434_2_gram0

theorem box8434_2_checked : box8434_2.withAngles row8434Pattern row8434Orientation.signs row8434Cuts
    (fun _ _ => false) (204526754952379, 204896190859312) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row8434Pattern) (s := row8434Orientation.signs) (cuts := row8434Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 204896190859312)) (t := box8434_2_gram0)
    box8434_2_start_eq box8434_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
