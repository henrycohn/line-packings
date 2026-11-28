module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part64.Row18788Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part64.Row18788Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 18788 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box18788_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row18788Pattern row18788Cuts (205265626766245, 205635062673177)))).map Grid.toRows)
private def box18788_4_start : Option (Grid 12) := box18788_4_startRows.map Grid.ofRows
private theorem box18788_4_start_eq : (some (angleStart row18788Pattern row18788Cuts (205265626766245, 205635062673177))) = box18788_4_start := by decide +kernel

private def box18788_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18788_4_start.bind (run row18788Orientation.signs 11 0x61526532213032102153213032106153215321303210))).map Grid.toRows)
private def box18788_4_gram0_run0 : Option (Grid 12) := box18788_4_gram0_run0Rows.map Grid.ofRows
private theorem box18788_4_gram0_run0_eq : (box18788_4_start.bind (run row18788Orientation.signs 11 0x61526532213032102153213032106153215321303210)) = box18788_4_gram0_run0 := by decide +kernel

private theorem box18788_4_gram0_run : box18788_4_start.bind (run row18788Orientation.signs 11 0x61526532213032102153213032106153215321303210) = box18788_4_gram0_run0 :=
  box18788_4_gram0_run0_eq

private def box18788_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18788Orientation.signs box18788_4_gram0_run0 0 0 4 5 (114066519206825) false).map Grid.toRows)
private def box18788_4_gram0_left : Option (Grid 12) := box18788_4_gram0_leftRows.map Grid.ofRows
private theorem box18788_4_gram0_left_eq : splitChild? row18788Orientation.signs box18788_4_gram0_run0 0 0 4 5 (114066519206825) false = box18788_4_gram0_left := by decide +kernel

private def box18788_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18788Orientation.signs box18788_4_gram0_run0 0 0 4 5 (114066519206825) true).map Grid.toRows)
private def box18788_4_gram0_right : Option (Grid 12) := box18788_4_gram0_rightRows.map Grid.ofRows
private theorem box18788_4_gram0_right_eq : splitChild? row18788Orientation.signs box18788_4_gram0_run0 0 0 4 5 (114066519206825) true = box18788_4_gram0_right := by decide +kernel

private def box18788_4_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18788_4_gram0_left.bind (run row18788Orientation.signs 29 0x436581636532613290516431932150212130321061848163215361329341213032104365215365322130321098a42153a9213210819491546453))).map Grid.toRows)
private def box18788_4_gram1_run0 : Option (Grid 12) := box18788_4_gram1_run0Rows.map Grid.ofRows
private theorem box18788_4_gram1_run0_eq : (box18788_4_gram0_left.bind (run row18788Orientation.signs 29 0x436581636532613290516431932150212130321061848163215361329341213032104365215365322130321098a42153a9213210819491546453)) = box18788_4_gram1_run0 := by decide +kernel

private theorem box18788_4_gram1_run : box18788_4_gram0_left.bind (run row18788Orientation.signs 29 0x436581636532613290516431932150212130321061848163215361329341213032104365215365322130321098a42153a9213210819491546453) = box18788_4_gram1_run0 :=
  box18788_4_gram1_run0_eq

private def box18788_4_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18788Orientation.signs box18788_4_gram1_run0 0 0 3 4 (147682425885786) false).map Grid.toRows)
private def box18788_4_gram1_left : Option (Grid 12) := box18788_4_gram1_leftRows.map Grid.ofRows
private theorem box18788_4_gram1_left_eq : splitChild? row18788Orientation.signs box18788_4_gram1_run0 0 0 3 4 (147682425885786) false = box18788_4_gram1_left := by decide +kernel

private def box18788_4_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18788Orientation.signs box18788_4_gram1_run0 0 0 3 4 (147682425885786) true).map Grid.toRows)
private def box18788_4_gram1_right : Option (Grid 12) := box18788_4_gram1_rightRows.map Grid.ofRows
private theorem box18788_4_gram1_right_eq : splitChild? row18788Orientation.signs box18788_4_gram1_run0 0 0 3 4 (147682425885786) true = box18788_4_gram1_right := by decide +kernel

private def box18788_4_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18788_4_gram1_left.bind (run row18788Orientation.signs 31 0x6432324142316321432142602130321043656184608442632163645365326032403132104286436582656184635485935463645321538143653293415341))).map Grid.toRows)
private def box18788_4_gram2_run0 : Option (Grid 12) := box18788_4_gram2_run0Rows.map Grid.ofRows
private theorem box18788_4_gram2_run0_eq : (box18788_4_gram1_left.bind (run row18788Orientation.signs 31 0x6432324142316321432142602130321043656184608442632163645365326032403132104286436582656184635485935463645321538143653293415341)) = box18788_4_gram2_run0 := by decide +kernel

private theorem box18788_4_gram2_run : box18788_4_gram1_left.bind (run row18788Orientation.signs 31 0x6432324142316321432142602130321043656184608442632163645365326032403132104286436582656184635485935463645321538143653293415341) = box18788_4_gram2_run0 :=
  box18788_4_gram2_run0_eq

def box18788_4_gram2 : Tree 12 := .close 31 0x6432324142316321432142602130321043656184608442632163645365326032403132104286436582656184635485935463645321538143653293415341
private theorem box18788_4_gram2_checked : box18788_4_gram2.checkToFrom row18788Orientation.signs (fun _ => false) box18788_4_gram1_left = true :=
  Tree.checkToFrom_close_eq box18788_4_gram2_run (by decide +kernel)

private def box18788_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18788_4_gram1_right.bind (run row18788Orientation.signs 3 0x984081434031))).map Grid.toRows)
private def box18788_4_gram3_run0 : Option (Grid 12) := box18788_4_gram3_run0Rows.map Grid.ofRows
private theorem box18788_4_gram3_run0_eq : (box18788_4_gram1_right.bind (run row18788Orientation.signs 3 0x984081434031)) = box18788_4_gram3_run0 := by decide +kernel

private theorem box18788_4_gram3_run : box18788_4_gram1_right.bind (run row18788Orientation.signs 3 0x984081434031) = box18788_4_gram3_run0 :=
  box18788_4_gram3_run0_eq

private def box18788_4_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18788Orientation.signs box18788_4_gram3_run0 0 0 4 5 (68282247473649) false).map Grid.toRows)
private def box18788_4_gram3_left : Option (Grid 12) := box18788_4_gram3_leftRows.map Grid.ofRows
private theorem box18788_4_gram3_left_eq : splitChild? row18788Orientation.signs box18788_4_gram3_run0 0 0 4 5 (68282247473649) false = box18788_4_gram3_left := by decide +kernel

private def box18788_4_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18788Orientation.signs box18788_4_gram3_run0 0 0 4 5 (68282247473649) true).map Grid.toRows)
private def box18788_4_gram3_right : Option (Grid 12) := box18788_4_gram3_rightRows.map Grid.ofRows
private theorem box18788_4_gram3_right_eq : splitChild? row18788Orientation.signs box18788_4_gram3_run0 0 0 4 5 (68282247473649) true = box18788_4_gram3_right := by decide +kernel

private def box18788_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18788_4_gram3_left.bind (run row18788Orientation.signs 30 0x503232919341534192413241504142314031432150213290213032104286218681946184915482939253549190519341984081949154905464535041))).map Grid.toRows)
private def box18788_4_gram4_run0 : Option (Grid 12) := box18788_4_gram4_run0Rows.map Grid.ofRows
private theorem box18788_4_gram4_run0_eq : (box18788_4_gram3_left.bind (run row18788Orientation.signs 30 0x503232919341534192413241504142314031432150213290213032104286218681946184915482939253549190519341984081949154905464535041)) = box18788_4_gram4_run0 := by decide +kernel

private theorem box18788_4_gram4_run : box18788_4_gram3_left.bind (run row18788Orientation.signs 30 0x503232919341534192413241504142314031432150213290213032104286218681946184915482939253549190519341984081949154905464535041) = box18788_4_gram4_run0 :=
  box18788_4_gram4_run0_eq

def box18788_4_gram4 : Tree 12 := .close 30 0x503232919341534192413241504142314031432150213290213032104286218681946184915482939253549190519341984081949154905464535041
private theorem box18788_4_gram4_checked : box18788_4_gram4.checkToFrom row18788Orientation.signs (fun _ => false) box18788_4_gram3_left = true :=
  Tree.checkToFrom_close_eq box18788_4_gram4_run (by decide +kernel)

private def box18788_4_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18788_4_gram3_right.bind (run row18788Orientation.signs 32 0x20515041403143212130321042868293216392539342643142319321984021303210428661848293816321536132905193419321502198402130321091542153905153415041))).map Grid.toRows)
private def box18788_4_gram5_run0 : Option (Grid 12) := box18788_4_gram5_run0Rows.map Grid.ofRows
private theorem box18788_4_gram5_run0_eq : (box18788_4_gram3_right.bind (run row18788Orientation.signs 32 0x20515041403143212130321042868293216392539342643142319321984021303210428661848293816321536132905193419321502198402130321091542153905153415041)) = box18788_4_gram5_run0 := by decide +kernel

private def box18788_4_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18788_4_gram5_run0.bind (run row18788Orientation.signs 3 0x205150414031))).map Grid.toRows)
private def box18788_4_gram5_run32 : Option (Grid 12) := box18788_4_gram5_run32Rows.map Grid.ofRows
private theorem box18788_4_gram5_run32_eq : (box18788_4_gram5_run0.bind (run row18788Orientation.signs 3 0x205150414031)) = box18788_4_gram5_run32 := by decide +kernel

private theorem box18788_4_gram5_run : box18788_4_gram3_right.bind (run row18788Orientation.signs 35 0x20515041403143212130321042868293216392539342643142319321984021303210428661848293816321536132905193419321502198402130321091542153905153415041) = box18788_4_gram5_run32 :=
  run_from_eq row18788Orientation.signs 32 3 0x20515041403143212130321042868293216392539342643142319321984021303210428661848293816321536132905193419321502198402130321091542153905153415041 box18788_4_gram5_run0_eq (box18788_4_gram5_run32_eq)

def box18788_4_gram5 : Tree 12 := .close 35 0x20515041403143212130321042868293216392539342643142319321984021303210428661848293816321536132905193419321502198402130321091542153905153415041
private theorem box18788_4_gram5_checked : box18788_4_gram5.checkToFrom row18788Orientation.signs (fun _ => false) box18788_4_gram3_right = true :=
  Tree.checkToFrom_close_eq box18788_4_gram5_run (by decide +kernel)

def box18788_4_gram3 : Tree 12 := .split 3 0x984081434031 4 5 (68282247473649) box18788_4_gram4 box18788_4_gram5
private theorem box18788_4_gram3_checked : box18788_4_gram3.checkToFrom row18788Orientation.signs (fun _ => false) box18788_4_gram1_right = true :=
  Tree.checkToFrom_split_eq box18788_4_gram3_run box18788_4_gram3_left_eq box18788_4_gram3_right_eq box18788_4_gram4_checked box18788_4_gram5_checked

def box18788_4_gram1 : Tree 12 := .split 29 0x436581636532613290516431932150212130321061848163215361329341213032104365215365322130321098a42153a9213210819491546453 3 4 (147682425885786) box18788_4_gram2 box18788_4_gram3
private theorem box18788_4_gram1_checked : box18788_4_gram1.checkToFrom row18788Orientation.signs (fun _ => false) box18788_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box18788_4_gram1_run box18788_4_gram1_left_eq box18788_4_gram1_right_eq box18788_4_gram2_checked box18788_4_gram3_checked

private def box18788_4_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18788_4_gram0_right.bind (run row18788Orientation.signs 24 0xa052502121303210a254215342a121303210a25442532153613260324231213032102153915221303210438521534251))).map Grid.toRows)
private def box18788_4_gram6_run0 : Option (Grid 12) := box18788_4_gram6_run0Rows.map Grid.ofRows
private theorem box18788_4_gram6_run0_eq : (box18788_4_gram0_right.bind (run row18788Orientation.signs 24 0xa052502121303210a254215342a121303210a25442532153613260324231213032102153915221303210438521534251)) = box18788_4_gram6_run0 := by decide +kernel

private theorem box18788_4_gram6_run : box18788_4_gram0_right.bind (run row18788Orientation.signs 24 0xa052502121303210a254215342a121303210a25442532153613260324231213032102153915221303210438521534251) = box18788_4_gram6_run0 :=
  box18788_4_gram6_run0_eq

private def box18788_4_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18788Orientation.signs box18788_4_gram6_run0 0 0 3 4 (135905652598457) false).map Grid.toRows)
private def box18788_4_gram6_left : Option (Grid 12) := box18788_4_gram6_leftRows.map Grid.ofRows
private theorem box18788_4_gram6_left_eq : splitChild? row18788Orientation.signs box18788_4_gram6_run0 0 0 3 4 (135905652598457) false = box18788_4_gram6_left := by decide +kernel

private def box18788_4_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18788Orientation.signs box18788_4_gram6_run0 0 0 3 4 (135905652598457) true).map Grid.toRows)
private def box18788_4_gram6_right : Option (Grid 12) := box18788_4_gram6_rightRows.map Grid.ofRows
private theorem box18788_4_gram6_right_eq : splitChild? row18788Orientation.signs box18788_4_gram6_run0 0 0 3 4 (135905652598457) true = box18788_4_gram6_right := by decide +kernel

private def box18788_4_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18788_4_gram6_left.bind (run row18788Orientation.signs 3 0x985381439341))).map Grid.toRows)
private def box18788_4_gram7_run0 : Option (Grid 12) := box18788_4_gram7_run0Rows.map Grid.ofRows
private theorem box18788_4_gram7_run0_eq : (box18788_4_gram6_left.bind (run row18788Orientation.signs 3 0x985381439341)) = box18788_4_gram7_run0 := by decide +kernel

private theorem box18788_4_gram7_run : box18788_4_gram6_left.bind (run row18788Orientation.signs 3 0x985381439341) = box18788_4_gram7_run0 :=
  box18788_4_gram7_run0_eq

private def box18788_4_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18788Orientation.signs box18788_4_gram7_run0 0 0 4 5 (155125421192489) false).map Grid.toRows)
private def box18788_4_gram7_left : Option (Grid 12) := box18788_4_gram7_leftRows.map Grid.ofRows
private theorem box18788_4_gram7_left_eq : splitChild? row18788Orientation.signs box18788_4_gram7_run0 0 0 4 5 (155125421192489) false = box18788_4_gram7_left := by decide +kernel

private def box18788_4_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18788Orientation.signs box18788_4_gram7_run0 0 0 4 5 (155125421192489) true).map Grid.toRows)
private def box18788_4_gram7_right : Option (Grid 12) := box18788_4_gram7_rightRows.map Grid.ofRows
private theorem box18788_4_gram7_right_eq : splitChild? row18788Orientation.signs box18788_4_gram7_run0 0 0 4 5 (155125421192489) true = box18788_4_gram7_right := by decide +kernel

private def box18788_4_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18788_4_gram7_left.bind (run row18788Orientation.signs 10 0x9840908590549051854061849154645342534051))).map Grid.toRows)
private def box18788_4_gram8_run0 : Option (Grid 12) := box18788_4_gram8_run0Rows.map Grid.ofRows
private theorem box18788_4_gram8_run0_eq : (box18788_4_gram7_left.bind (run row18788Orientation.signs 10 0x9840908590549051854061849154645342534051)) = box18788_4_gram8_run0 := by decide +kernel

private theorem box18788_4_gram8_run : box18788_4_gram7_left.bind (run row18788Orientation.signs 10 0x9840908590549051854061849154645342534051) = box18788_4_gram8_run0 :=
  box18788_4_gram8_run0_eq

private def box18788_4_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18788Orientation.signs box18788_4_gram8_run0 0 0 3 4 (101040947561097) false).map Grid.toRows)
private def box18788_4_gram8_left : Option (Grid 12) := box18788_4_gram8_leftRows.map Grid.ofRows
private theorem box18788_4_gram8_left_eq : splitChild? row18788Orientation.signs box18788_4_gram8_run0 0 0 3 4 (101040947561097) false = box18788_4_gram8_left := by decide +kernel

private def box18788_4_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18788Orientation.signs box18788_4_gram8_run0 0 0 3 4 (101040947561097) true).map Grid.toRows)
private def box18788_4_gram8_right : Option (Grid 12) := box18788_4_gram8_rightRows.map Grid.ofRows
private theorem box18788_4_gram8_right_eq : splitChild? row18788Orientation.signs box18788_4_gram8_run0 0 0 3 4 (101040947561097) true = box18788_4_gram8_right := by decide +kernel

private def box18788_4_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18788_4_gram8_left.bind (run row18788Orientation.signs 32 0x6021216021306120321021a461846084a18342636453a2438143a3426532603242a1534180314031a24032402130632032108195438521a491846084426364538543a2438143a0436532a34153414031a340))).map Grid.toRows)
private def box18788_4_gram9_run0 : Option (Grid 12) := box18788_4_gram9_run0Rows.map Grid.ofRows
private theorem box18788_4_gram9_run0_eq : (box18788_4_gram8_left.bind (run row18788Orientation.signs 32 0x6021216021306120321021a461846084a18342636453a2438143a3426532603242a1534180314031a24032402130632032108195438521a491846084426364538543a2438143a0436532a34153414031a340)) = box18788_4_gram9_run0 := by decide +kernel

private def box18788_4_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18788_4_gram9_run0.bind (run row18788Orientation.signs 9 0x6021216021306120321021a461846084a183))).map Grid.toRows)
private def box18788_4_gram9_run32 : Option (Grid 12) := box18788_4_gram9_run32Rows.map Grid.ofRows
private theorem box18788_4_gram9_run32_eq : (box18788_4_gram9_run0.bind (run row18788Orientation.signs 9 0x6021216021306120321021a461846084a183)) = box18788_4_gram9_run32 := by decide +kernel

private theorem box18788_4_gram9_run : box18788_4_gram8_left.bind (run row18788Orientation.signs 41 0x6021216021306120321021a461846084a18342636453a2438143a3426532603242a1534180314031a24032402130632032108195438521a491846084426364538543a2438143a0436532a34153414031a340) = box18788_4_gram9_run32 :=
  run_from_eq row18788Orientation.signs 32 9 0x6021216021306120321021a461846084a18342636453a2438143a3426532603242a1534180314031a24032402130632032108195438521a491846084426364538543a2438143a0436532a34153414031a340 box18788_4_gram9_run0_eq (box18788_4_gram9_run32_eq)

def box18788_4_gram9 : Tree 12 := .close 41 0x6021216021306120321021a461846084a18342636453a2438143a3426532603242a1534180314031a24032402130632032108195438521a491846084426364538543a2438143a0436532a34153414031a340
private theorem box18788_4_gram9_checked : box18788_4_gram9.checkToFrom row18788Orientation.signs (fun _ => false) box18788_4_gram8_left = true :=
  Tree.checkToFrom_close_eq box18788_4_gram9_run (by decide +kernel)

private def box18788_4_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18788_4_gram8_right.bind (run row18788Orientation.signs 15 0x643242316321432142602130321061846084426321538143534164314031))).map Grid.toRows)
private def box18788_4_gram10_run0 : Option (Grid 12) := box18788_4_gram10_run0Rows.map Grid.ofRows
private theorem box18788_4_gram10_run0_eq : (box18788_4_gram8_right.bind (run row18788Orientation.signs 15 0x643242316321432142602130321061846084426321538143534164314031)) = box18788_4_gram10_run0 := by decide +kernel

private theorem box18788_4_gram10_run : box18788_4_gram8_right.bind (run row18788Orientation.signs 15 0x643242316321432142602130321061846084426321538143534164314031) = box18788_4_gram10_run0 :=
  box18788_4_gram10_run0_eq

def box18788_4_gram10 : Tree 12 := .close 15 0x643242316321432142602130321061846084426321538143534164314031
private theorem box18788_4_gram10_checked : box18788_4_gram10.checkToFrom row18788Orientation.signs (fun _ => false) box18788_4_gram8_right = true :=
  Tree.checkToFrom_close_eq box18788_4_gram10_run (by decide +kernel)

def box18788_4_gram8 : Tree 12 := .split 10 0x9840908590549051854061849154645342534051 3 4 (101040947561097) box18788_4_gram9 box18788_4_gram10
private theorem box18788_4_gram8_checked : box18788_4_gram8.checkToFrom row18788Orientation.signs (fun _ => false) box18788_4_gram7_left = true :=
  Tree.checkToFrom_split_eq box18788_4_gram8_run box18788_4_gram8_left_eq box18788_4_gram8_right_eq box18788_4_gram9_checked box18788_4_gram10_checked

private def box18788_4_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18788_4_gram7_right.bind (run row18788Orientation.signs 10 0x543232515341423121303210438521a4a2544253))).map Grid.toRows)
private def box18788_4_gram11_run0 : Option (Grid 12) := box18788_4_gram11_run0Rows.map Grid.ofRows
private theorem box18788_4_gram11_run0_eq : (box18788_4_gram7_right.bind (run row18788Orientation.signs 10 0x543232515341423121303210438521a4a2544253)) = box18788_4_gram11_run0 := by decide +kernel

private theorem box18788_4_gram11_run : box18788_4_gram7_right.bind (run row18788Orientation.signs 10 0x543232515341423121303210438521a4a2544253) = box18788_4_gram11_run0 :=
  box18788_4_gram11_run0_eq

def box18788_4_gram11 : Tree 12 := .close 10 0x543232515341423121303210438521a4a2544253
private theorem box18788_4_gram11_checked : box18788_4_gram11.checkToFrom row18788Orientation.signs (fun _ => false) box18788_4_gram7_right = true :=
  Tree.checkToFrom_close_eq box18788_4_gram11_run (by decide +kernel)

def box18788_4_gram7 : Tree 12 := .split 3 0x985381439341 4 5 (155125421192489) box18788_4_gram8 box18788_4_gram11
private theorem box18788_4_gram7_checked : box18788_4_gram7.checkToFrom row18788Orientation.signs (fun _ => false) box18788_4_gram6_left = true :=
  Tree.checkToFrom_split_eq box18788_4_gram7_run box18788_4_gram7_left_eq box18788_4_gram7_right_eq box18788_4_gram8_checked box18788_4_gram11_checked

private def box18788_4_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18788_4_gram6_right.bind (run row18788Orientation.signs 24 0x426064204286608482546432603240516431423150315021213043103210425321535432405153414253543242314031))).map Grid.toRows)
private def box18788_4_gram12_run0 : Option (Grid 12) := box18788_4_gram12_run0Rows.map Grid.ofRows
private theorem box18788_4_gram12_run0_eq : (box18788_4_gram6_right.bind (run row18788Orientation.signs 24 0x426064204286608482546432603240516431423150315021213043103210425321535432405153414253543242314031)) = box18788_4_gram12_run0 := by decide +kernel

private theorem box18788_4_gram12_run : box18788_4_gram6_right.bind (run row18788Orientation.signs 24 0x426064204286608482546432603240516431423150315021213043103210425321535432405153414253543242314031) = box18788_4_gram12_run0 :=
  box18788_4_gram12_run0_eq

def box18788_4_gram12 : Tree 12 := .close 24 0x426064204286608482546432603240516431423150315021213043103210425321535432405153414253543242314031
private theorem box18788_4_gram12_checked : box18788_4_gram12.checkToFrom row18788Orientation.signs (fun _ => false) box18788_4_gram6_right = true :=
  Tree.checkToFrom_close_eq box18788_4_gram12_run (by decide +kernel)

def box18788_4_gram6 : Tree 12 := .split 24 0xa052502121303210a254215342a121303210a25442532153613260324231213032102153915221303210438521534251 3 4 (135905652598457) box18788_4_gram7 box18788_4_gram12
private theorem box18788_4_gram6_checked : box18788_4_gram6.checkToFrom row18788Orientation.signs (fun _ => false) box18788_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box18788_4_gram6_run box18788_4_gram6_left_eq box18788_4_gram6_right_eq box18788_4_gram7_checked box18788_4_gram12_checked

def box18788_4_gram0 : Tree 12 := .split 11 0x61526532213032102153213032106153215321303210 4 5 (114066519206825) box18788_4_gram1 box18788_4_gram6
private theorem box18788_4_gram0_checked : box18788_4_gram0.checkToFrom row18788Orientation.signs (fun _ => false) box18788_4_start = true :=
  Tree.checkToFrom_split_eq box18788_4_gram0_run box18788_4_gram0_left_eq box18788_4_gram0_right_eq box18788_4_gram1_checked box18788_4_gram6_checked

def box18788_4 : CoherenceTree 12 := .box box18788_4_gram0

theorem box18788_4_checked : box18788_4.withAngles row18788Pattern row18788Orientation.signs row18788Cuts
    (fun _ _ => false) (205265626766245, 205635062673177) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row18788Pattern) (s := row18788Orientation.signs) (cuts := row18788Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 205635062673177)) (t := box18788_4_gram0)
    box18788_4_start_eq box18788_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
