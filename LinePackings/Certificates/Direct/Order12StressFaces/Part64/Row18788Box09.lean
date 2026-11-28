module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part64.Row18788Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part64.Row18788Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 18788 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box18788_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row18788Pattern row18788Cuts (207112806300908, 207482242207841)))).map Grid.toRows)
private def box18788_9_start : Option (Grid 12) := box18788_9_startRows.map Grid.ofRows
private theorem box18788_9_start_eq : (some (angleStart row18788Pattern row18788Cuts (207112806300908, 207482242207841))) = box18788_9_start := by decide +kernel

private def box18788_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18788_9_start.bind (run row18788Orientation.signs 5 0x21533210215321303210))).map Grid.toRows)
private def box18788_9_gram0_run0 : Option (Grid 12) := box18788_9_gram0_run0Rows.map Grid.ofRows
private theorem box18788_9_gram0_run0_eq : (box18788_9_start.bind (run row18788Orientation.signs 5 0x21533210215321303210)) = box18788_9_gram0_run0 := by decide +kernel

private theorem box18788_9_gram0_run : box18788_9_start.bind (run row18788Orientation.signs 5 0x21533210215321303210) = box18788_9_gram0_run0 :=
  box18788_9_gram0_run0_eq

private def box18788_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18788Orientation.signs box18788_9_gram0_run0 0 0 4 5 (117001101917044) false).map Grid.toRows)
private def box18788_9_gram0_left : Option (Grid 12) := box18788_9_gram0_leftRows.map Grid.ofRows
private theorem box18788_9_gram0_left_eq : splitChild? row18788Orientation.signs box18788_9_gram0_run0 0 0 4 5 (117001101917044) false = box18788_9_gram0_left := by decide +kernel

private def box18788_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18788Orientation.signs box18788_9_gram0_run0 0 0 4 5 (117001101917044) true).map Grid.toRows)
private def box18788_9_gram0_right : Option (Grid 12) := box18788_9_gram0_rightRows.map Grid.ofRows
private theorem box18788_9_gram0_right_eq : splitChild? row18788Orientation.signs box18788_9_gram0_run0 0 0 4 5 (117001101917044) true = box18788_9_gram0_right := by decide +kernel

private def box18788_9_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18788_9_gram0_left.bind (run row18788Orientation.signs 25 0x6532905193215021213032102153603221303210215321303210985321539341213032108194915421534351213042103210))).map Grid.toRows)
private def box18788_9_gram1_run0 : Option (Grid 12) := box18788_9_gram1_run0Rows.map Grid.ofRows
private theorem box18788_9_gram1_run0_eq : (box18788_9_gram0_left.bind (run row18788Orientation.signs 25 0x6532905193215021213032102153603221303210215321303210985321539341213032108194915421534351213042103210)) = box18788_9_gram1_run0 := by decide +kernel

private theorem box18788_9_gram1_run : box18788_9_gram0_left.bind (run row18788Orientation.signs 25 0x6532905193215021213032102153603221303210215321303210985321539341213032108194915421534351213042103210) = box18788_9_gram1_run0 :=
  box18788_9_gram1_run0_eq

private def box18788_9_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18788Orientation.signs box18788_9_gram1_run0 0 0 3 4 (142935186060677) false).map Grid.toRows)
private def box18788_9_gram1_left : Option (Grid 12) := box18788_9_gram1_leftRows.map Grid.ofRows
private theorem box18788_9_gram1_left_eq : splitChild? row18788Orientation.signs box18788_9_gram1_run0 0 0 3 4 (142935186060677) false = box18788_9_gram1_left := by decide +kernel

private def box18788_9_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18788Orientation.signs box18788_9_gram1_run0 0 0 3 4 (142935186060677) true).map Grid.toRows)
private def box18788_9_gram1_right : Option (Grid 12) := box18788_9_gram1_rightRows.map Grid.ofRows
private theorem box18788_9_gram1_right_eq : splitChild? row18788Orientation.signs box18788_9_gram1_run0 0 0 3 4 (142935186060677) true = box18788_9_gram1_right := by decide +kernel

private def box18788_9_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18788_9_gram1_left.bind (run row18788Orientation.signs 31 0x5364645365323261632121303210436561846354216364536532613221303210618421636132612032108194618460849154645321538143653253415431))).map Grid.toRows)
private def box18788_9_gram2_run0 : Option (Grid 12) := box18788_9_gram2_run0Rows.map Grid.ofRows
private theorem box18788_9_gram2_run0_eq : (box18788_9_gram1_left.bind (run row18788Orientation.signs 31 0x5364645365323261632121303210436561846354216364536532613221303210618421636132612032108194618460849154645321538143653253415431)) = box18788_9_gram2_run0 := by decide +kernel

private theorem box18788_9_gram2_run : box18788_9_gram1_left.bind (run row18788Orientation.signs 31 0x5364645365323261632121303210436561846354216364536532613221303210618421636132612032108194618460849154645321538143653253415431) = box18788_9_gram2_run0 :=
  box18788_9_gram2_run0_eq

def box18788_9_gram2 : Tree 12 := .close 31 0x5364645365323261632121303210436561846354216364536532613221303210618421636132612032108194618460849154645321538143653253415431
private theorem box18788_9_gram2_checked : box18788_9_gram2.checkToFrom row18788Orientation.signs (fun _ => false) box18788_9_gram1_left = true :=
  Tree.checkToFrom_close_eq box18788_9_gram2_run (by decide +kernel)

private def box18788_9_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18788_9_gram1_right.bind (run row18788Orientation.signs 3 0x984081404031))).map Grid.toRows)
private def box18788_9_gram3_run0 : Option (Grid 12) := box18788_9_gram3_run0Rows.map Grid.ofRows
private theorem box18788_9_gram3_run0_eq : (box18788_9_gram1_right.bind (run row18788Orientation.signs 3 0x984081404031)) = box18788_9_gram3_run0 := by decide +kernel

private theorem box18788_9_gram3_run : box18788_9_gram1_right.bind (run row18788Orientation.signs 3 0x984081404031) = box18788_9_gram3_run0 :=
  box18788_9_gram3_run0_eq

private def box18788_9_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18788Orientation.signs box18788_9_gram3_run0 0 0 4 5 (72287998934570) false).map Grid.toRows)
private def box18788_9_gram3_left : Option (Grid 12) := box18788_9_gram3_leftRows.map Grid.ofRows
private theorem box18788_9_gram3_left_eq : splitChild? row18788Orientation.signs box18788_9_gram3_run0 0 0 4 5 (72287998934570) false = box18788_9_gram3_left := by decide +kernel

private def box18788_9_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18788Orientation.signs box18788_9_gram3_run0 0 0 4 5 (72287998934570) true).map Grid.toRows)
private def box18788_9_gram3_right : Option (Grid 12) := box18788_9_gram3_rightRows.map Grid.ofRows
private theorem box18788_9_gram3_right_eq : splitChild? row18788Orientation.signs box18788_9_gram3_run0 0 0 4 5 (72287998934570) true = box18788_9_gram3_right := by decide +kernel

private def box18788_9_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18788_9_gram3_left.bind (run row18788Orientation.signs 32 0x32919341324143212130321042862194915482939253549193416431423132909840428661849154829380939253613254919051934198406120819460849154905464535041))).map Grid.toRows)
private def box18788_9_gram4_run0 : Option (Grid 12) := box18788_9_gram4_run0Rows.map Grid.ofRows
private theorem box18788_9_gram4_run0_eq : (box18788_9_gram3_left.bind (run row18788Orientation.signs 32 0x32919341324143212130321042862194915482939253549193416431423132909840428661849154829380939253613254919051934198406120819460849154905464535041)) = box18788_9_gram4_run0 := by decide +kernel

private def box18788_9_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18788_9_gram4_run0.bind (run row18788Orientation.signs 3 0x329193413241))).map Grid.toRows)
private def box18788_9_gram4_run32 : Option (Grid 12) := box18788_9_gram4_run32Rows.map Grid.ofRows
private theorem box18788_9_gram4_run32_eq : (box18788_9_gram4_run0.bind (run row18788Orientation.signs 3 0x329193413241)) = box18788_9_gram4_run32 := by decide +kernel

private theorem box18788_9_gram4_run : box18788_9_gram3_left.bind (run row18788Orientation.signs 35 0x32919341324143212130321042862194915482939253549193416431423132909840428661849154829380939253613254919051934198406120819460849154905464535041) = box18788_9_gram4_run32 :=
  run_from_eq row18788Orientation.signs 32 3 0x32919341324143212130321042862194915482939253549193416431423132909840428661849154829380939253613254919051934198406120819460849154905464535041 box18788_9_gram4_run0_eq (box18788_9_gram4_run32_eq)

def box18788_9_gram4 : Tree 12 := .close 35 0x32919341324143212130321042862194915482939253549193416431423132909840428661849154829380939253613254919051934198406120819460849154905464535041
private theorem box18788_9_gram4_checked : box18788_9_gram4.checkToFrom row18788Orientation.signs (fun _ => false) box18788_9_gram3_left = true :=
  Tree.checkToFrom_close_eq box18788_9_gram4_run (by decide +kernel)

private def box18788_9_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18788_9_gram3_right.bind (run row18788Orientation.signs 21 0x618421536132905164315021213032102153613221306120321081946184608491546453425321535341))).map Grid.toRows)
private def box18788_9_gram5_run0 : Option (Grid 12) := box18788_9_gram5_run0Rows.map Grid.ofRows
private theorem box18788_9_gram5_run0_eq : (box18788_9_gram3_right.bind (run row18788Orientation.signs 21 0x618421536132905164315021213032102153613221306120321081946184608491546453425321535341)) = box18788_9_gram5_run0 := by decide +kernel

private theorem box18788_9_gram5_run : box18788_9_gram3_right.bind (run row18788Orientation.signs 21 0x618421536132905164315021213032102153613221306120321081946184608491546453425321535341) = box18788_9_gram5_run0 :=
  box18788_9_gram5_run0_eq

private def box18788_9_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18788Orientation.signs box18788_9_gram5_run0 0 0 3 4 (175208714134259) false).map Grid.toRows)
private def box18788_9_gram5_left : Option (Grid 12) := box18788_9_gram5_leftRows.map Grid.ofRows
private theorem box18788_9_gram5_left_eq : splitChild? row18788Orientation.signs box18788_9_gram5_run0 0 0 3 4 (175208714134259) false = box18788_9_gram5_left := by decide +kernel

private def box18788_9_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18788Orientation.signs box18788_9_gram5_run0 0 0 3 4 (175208714134259) true).map Grid.toRows)
private def box18788_9_gram5_right : Option (Grid 12) := box18788_9_gram5_rightRows.map Grid.ofRows
private theorem box18788_9_gram5_right_eq : splitChild? row18788Orientation.signs box18788_9_gram5_run0 0 0 3 4 (175208714134259) true = box18788_9_gram5_right := by decide +kernel

private def box18788_9_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18788_9_gram5_left.bind (run row18788Orientation.signs 30 0x428682939253934264314231984021306320321042866184608482939253215381439342904261329051934153415041643142314031984021303210))).map Grid.toRows)
private def box18788_9_gram6_run0 : Option (Grid 12) := box18788_9_gram6_run0Rows.map Grid.ofRows
private theorem box18788_9_gram6_run0_eq : (box18788_9_gram5_left.bind (run row18788Orientation.signs 30 0x428682939253934264314231984021306320321042866184608482939253215381439342904261329051934153415041643142314031984021303210)) = box18788_9_gram6_run0 := by decide +kernel

private theorem box18788_9_gram6_run : box18788_9_gram5_left.bind (run row18788Orientation.signs 30 0x428682939253934264314231984021306320321042866184608482939253215381439342904261329051934153415041643142314031984021303210) = box18788_9_gram6_run0 :=
  box18788_9_gram6_run0_eq

def box18788_9_gram6 : Tree 12 := .close 30 0x428682939253934264314231984021306320321042866184608482939253215381439342904261329051934153415041643142314031984021303210
private theorem box18788_9_gram6_checked : box18788_9_gram6.checkToFrom row18788Orientation.signs (fun _ => false) box18788_9_gram5_left = true :=
  Tree.checkToFrom_close_eq box18788_9_gram6_run (by decide +kernel)

private def box18788_9_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18788_9_gram5_right.bind (run row18788Orientation.signs 21 0x428682939253934264314231932182902150984021303210618421538143904290515341504142314031))).map Grid.toRows)
private def box18788_9_gram7_run0 : Option (Grid 12) := box18788_9_gram7_run0Rows.map Grid.ofRows
private theorem box18788_9_gram7_run0_eq : (box18788_9_gram5_right.bind (run row18788Orientation.signs 21 0x428682939253934264314231932182902150984021303210618421538143904290515341504142314031)) = box18788_9_gram7_run0 := by decide +kernel

private theorem box18788_9_gram7_run : box18788_9_gram5_right.bind (run row18788Orientation.signs 21 0x428682939253934264314231932182902150984021303210618421538143904290515341504142314031) = box18788_9_gram7_run0 :=
  box18788_9_gram7_run0_eq

def box18788_9_gram7 : Tree 12 := .close 21 0x428682939253934264314231932182902150984021303210618421538143904290515341504142314031
private theorem box18788_9_gram7_checked : box18788_9_gram7.checkToFrom row18788Orientation.signs (fun _ => false) box18788_9_gram5_right = true :=
  Tree.checkToFrom_close_eq box18788_9_gram7_run (by decide +kernel)

def box18788_9_gram5 : Tree 12 := .split 21 0x618421536132905164315021213032102153613221306120321081946184608491546453425321535341 3 4 (175208714134259) box18788_9_gram6 box18788_9_gram7
private theorem box18788_9_gram5_checked : box18788_9_gram5.checkToFrom row18788Orientation.signs (fun _ => false) box18788_9_gram3_right = true :=
  Tree.checkToFrom_split_eq box18788_9_gram5_run box18788_9_gram5_left_eq box18788_9_gram5_right_eq box18788_9_gram6_checked box18788_9_gram7_checked

def box18788_9_gram3 : Tree 12 := .split 3 0x984081404031 4 5 (72287998934570) box18788_9_gram4 box18788_9_gram5
private theorem box18788_9_gram3_checked : box18788_9_gram3.checkToFrom row18788Orientation.signs (fun _ => false) box18788_9_gram1_right = true :=
  Tree.checkToFrom_split_eq box18788_9_gram3_run box18788_9_gram3_left_eq box18788_9_gram3_right_eq box18788_9_gram4_checked box18788_9_gram5_checked

def box18788_9_gram1 : Tree 12 := .split 25 0x6532905193215021213032102153603221303210215321303210985321539341213032108194915421534351213042103210 3 4 (142935186060677) box18788_9_gram2 box18788_9_gram3
private theorem box18788_9_gram1_checked : box18788_9_gram1.checkToFrom row18788Orientation.signs (fun _ => false) box18788_9_gram0_left = true :=
  Tree.checkToFrom_split_eq box18788_9_gram1_run box18788_9_gram1_left_eq box18788_9_gram1_right_eq box18788_9_gram2_checked box18788_9_gram3_checked

private def box18788_9_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18788_9_gram0_right.bind (run row18788Orientation.signs 16 0x4253915221303210215321303210215350212130321043852153425121303210))).map Grid.toRows)
private def box18788_9_gram8_run0 : Option (Grid 12) := box18788_9_gram8_run0Rows.map Grid.ofRows
private theorem box18788_9_gram8_run0_eq : (box18788_9_gram0_right.bind (run row18788Orientation.signs 16 0x4253915221303210215321303210215350212130321043852153425121303210)) = box18788_9_gram8_run0 := by decide +kernel

private theorem box18788_9_gram8_run : box18788_9_gram0_right.bind (run row18788Orientation.signs 16 0x4253915221303210215321303210215350212130321043852153425121303210) = box18788_9_gram8_run0 :=
  box18788_9_gram8_run0_eq

private def box18788_9_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18788Orientation.signs box18788_9_gram8_run0 0 0 3 4 (145010028753523) false).map Grid.toRows)
private def box18788_9_gram8_left : Option (Grid 12) := box18788_9_gram8_leftRows.map Grid.ofRows
private theorem box18788_9_gram8_left_eq : splitChild? row18788Orientation.signs box18788_9_gram8_run0 0 0 3 4 (145010028753523) false = box18788_9_gram8_left := by decide +kernel

private def box18788_9_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18788Orientation.signs box18788_9_gram8_run0 0 0 3 4 (145010028753523) true).map Grid.toRows)
private def box18788_9_gram8_right : Option (Grid 12) := box18788_9_gram8_rightRows.map Grid.ofRows
private theorem box18788_9_gram8_right_eq : splitChild? row18788Orientation.signs box18788_9_gram8_run0 0 0 3 4 (145010028753523) true = box18788_9_gram8_right := by decide +kernel

private def box18788_9_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18788_9_gram8_left.bind (run row18788Orientation.signs 3 0x985381439341))).map Grid.toRows)
private def box18788_9_gram9_run0 : Option (Grid 12) := box18788_9_gram9_run0Rows.map Grid.ofRows
private theorem box18788_9_gram9_run0_eq : (box18788_9_gram8_left.bind (run row18788Orientation.signs 3 0x985381439341)) = box18788_9_gram9_run0 := by decide +kernel

private theorem box18788_9_gram9_run : box18788_9_gram8_left.bind (run row18788Orientation.signs 3 0x985381439341) = box18788_9_gram9_run0 :=
  box18788_9_gram9_run0_eq

private def box18788_9_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18788Orientation.signs box18788_9_gram9_run0 0 0 4 5 (153875398321045) false).map Grid.toRows)
private def box18788_9_gram9_left : Option (Grid 12) := box18788_9_gram9_leftRows.map Grid.ofRows
private theorem box18788_9_gram9_left_eq : splitChild? row18788Orientation.signs box18788_9_gram9_run0 0 0 4 5 (153875398321045) false = box18788_9_gram9_left := by decide +kernel

private def box18788_9_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18788Orientation.signs box18788_9_gram9_run0 0 0 4 5 (153875398321045) true).map Grid.toRows)
private def box18788_9_gram9_right : Option (Grid 12) := box18788_9_gram9_rightRows.map Grid.ofRows
private theorem box18788_9_gram9_right_eq : splitChild? row18788Orientation.signs box18788_9_gram9_run0 0 0 4 5 (153875398321045) true = box18788_9_gram9_right := by decide +kernel

private def box18788_9_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18788_9_gram9_left.bind (run row18788Orientation.signs 20 0x90856184215361329051405150218540213061203210608491548154645321536532603240515341))).map Grid.toRows)
private def box18788_9_gram10_run0 : Option (Grid 12) := box18788_9_gram10_run0Rows.map Grid.ofRows
private theorem box18788_9_gram10_run0_eq : (box18788_9_gram9_left.bind (run row18788Orientation.signs 20 0x90856184215361329051405150218540213061203210608491548154645321536532603240515341)) = box18788_9_gram10_run0 := by decide +kernel

private theorem box18788_9_gram10_run : box18788_9_gram9_left.bind (run row18788Orientation.signs 20 0x90856184215361329051405150218540213061203210608491548154645321536532603240515341) = box18788_9_gram10_run0 :=
  box18788_9_gram10_run0_eq

private def box18788_9_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18788Orientation.signs box18788_9_gram10_run0 0 0 3 4 (113773922026364) false).map Grid.toRows)
private def box18788_9_gram10_left : Option (Grid 12) := box18788_9_gram10_leftRows.map Grid.ofRows
private theorem box18788_9_gram10_left_eq : splitChild? row18788Orientation.signs box18788_9_gram10_run0 0 0 3 4 (113773922026364) false = box18788_9_gram10_left := by decide +kernel

private def box18788_9_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18788Orientation.signs box18788_9_gram10_run0 0 0 3 4 (113773922026364) true).map Grid.toRows)
private def box18788_9_gram10_right : Option (Grid 12) := box18788_9_gram10_rightRows.map Grid.ofRows
private theorem box18788_9_gram10_right_eq : splitChild? row18788Orientation.signs box18788_9_gram10_run0 0 0 3 4 (113773922026364) true = box18788_9_gram10_right := by decide +kernel

private def box18788_9_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18788_9_gram10_left.bind (run row18788Orientation.signs 32 0xa6212160a640a240213061203210a1956184608442632163a04264326032a67142318031a921426032402130819563859185918461846084426364538143a043a042653261326032854153414231803140319840324021303210a3768195438590859184a25490544263645342532153a64385438143a3415341423140315021984021303210))).map Grid.toRows)
private def box18788_9_gram11_run0 : Option (Grid 12) := box18788_9_gram11_run0Rows.map Grid.ofRows
private theorem box18788_9_gram11_run0_eq : (box18788_9_gram10_left.bind (run row18788Orientation.signs 32 0xa6212160a640a240213061203210a1956184608442632163a04264326032a67142318031a921426032402130819563859185918461846084426364538143a043a042653261326032854153414231803140319840324021303210a3768195438590859184a25490544263645342532153a64385438143a3415341423140315021984021303210)) = box18788_9_gram11_run0 := by decide +kernel

private def box18788_9_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18788_9_gram11_run0.bind (run row18788Orientation.signs 32 0xa6212160a640a240213061203210a1956184608442632163a04264326032a67142318031a921426032402130819563859185918461846084426364538143a043a04265326132))).map Grid.toRows)
private def box18788_9_gram11_run32 : Option (Grid 12) := box18788_9_gram11_run32Rows.map Grid.ofRows
private theorem box18788_9_gram11_run32_eq : (box18788_9_gram11_run0.bind (run row18788Orientation.signs 32 0xa6212160a640a240213061203210a1956184608442632163a04264326032a67142318031a921426032402130819563859185918461846084426364538143a043a04265326132)) = box18788_9_gram11_run32 := by decide +kernel

private def box18788_9_gram11_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18788_9_gram11_run32.bind (run row18788Orientation.signs 3 0xa6212160a640))).map Grid.toRows)
private def box18788_9_gram11_run64 : Option (Grid 12) := box18788_9_gram11_run64Rows.map Grid.ofRows
private theorem box18788_9_gram11_run64_eq : (box18788_9_gram11_run32.bind (run row18788Orientation.signs 3 0xa6212160a640)) = box18788_9_gram11_run64 := by decide +kernel

private theorem box18788_9_gram11_run : box18788_9_gram10_left.bind (run row18788Orientation.signs 67 0xa6212160a640a240213061203210a1956184608442632163a04264326032a67142318031a921426032402130819563859185918461846084426364538143a043a042653261326032854153414231803140319840324021303210a3768195438590859184a25490544263645342532153a64385438143a3415341423140315021984021303210) = box18788_9_gram11_run64 :=
  run_from_eq row18788Orientation.signs 32 35 0xa6212160a640a240213061203210a1956184608442632163a04264326032a67142318031a921426032402130819563859185918461846084426364538143a043a042653261326032854153414231803140319840324021303210a3768195438590859184a25490544263645342532153a64385438143a3415341423140315021984021303210 box18788_9_gram11_run0_eq (run_from_eq row18788Orientation.signs 32 3 0xa6212160a640a240213061203210a1956184608442632163a04264326032a67142318031a921426032402130819563859185918461846084426364538143a043a04265326132 box18788_9_gram11_run32_eq (box18788_9_gram11_run64_eq))

def box18788_9_gram11 : Tree 12 := .close 67 0xa6212160a640a240213061203210a1956184608442632163a04264326032a67142318031a921426032402130819563859185918461846084426364538143a043a042653261326032854153414231803140319840324021303210a3768195438590859184a25490544263645342532153a64385438143a3415341423140315021984021303210
private theorem box18788_9_gram11_checked : box18788_9_gram11.checkToFrom row18788Orientation.signs (fun _ => false) box18788_9_gram10_left = true :=
  Tree.checkToFrom_close_eq box18788_9_gram11_run (by decide +kernel)

private def box18788_9_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18788_9_gram10_right.bind (run row18788Orientation.signs 18 0x643232614231632121306120321061846084426342532153814332515341643121303210))).map Grid.toRows)
private def box18788_9_gram12_run0 : Option (Grid 12) := box18788_9_gram12_run0Rows.map Grid.ofRows
private theorem box18788_9_gram12_run0_eq : (box18788_9_gram10_right.bind (run row18788Orientation.signs 18 0x643232614231632121306120321061846084426342532153814332515341643121303210)) = box18788_9_gram12_run0 := by decide +kernel

private theorem box18788_9_gram12_run : box18788_9_gram10_right.bind (run row18788Orientation.signs 18 0x643232614231632121306120321061846084426342532153814332515341643121303210) = box18788_9_gram12_run0 :=
  box18788_9_gram12_run0_eq

def box18788_9_gram12 : Tree 12 := .close 18 0x643232614231632121306120321061846084426342532153814332515341643121303210
private theorem box18788_9_gram12_checked : box18788_9_gram12.checkToFrom row18788Orientation.signs (fun _ => false) box18788_9_gram10_right = true :=
  Tree.checkToFrom_close_eq box18788_9_gram12_run (by decide +kernel)

def box18788_9_gram10 : Tree 12 := .split 20 0x90856184215361329051405150218540213061203210608491548154645321536532603240515341 3 4 (113773922026364) box18788_9_gram11 box18788_9_gram12
private theorem box18788_9_gram10_checked : box18788_9_gram10.checkToFrom row18788Orientation.signs (fun _ => false) box18788_9_gram9_left = true :=
  Tree.checkToFrom_split_eq box18788_9_gram10_run box18788_9_gram10_left_eq box18788_9_gram10_right_eq box18788_9_gram11_checked box18788_9_gram12_checked

private def box18788_9_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18788_9_gram9_right.bind (run row18788Orientation.signs 8 0x43212130321042a54385548321535341))).map Grid.toRows)
private def box18788_9_gram13_run0 : Option (Grid 12) := box18788_9_gram13_run0Rows.map Grid.ofRows
private theorem box18788_9_gram13_run0_eq : (box18788_9_gram9_right.bind (run row18788Orientation.signs 8 0x43212130321042a54385548321535341)) = box18788_9_gram13_run0 := by decide +kernel

private theorem box18788_9_gram13_run : box18788_9_gram9_right.bind (run row18788Orientation.signs 8 0x43212130321042a54385548321535341) = box18788_9_gram13_run0 :=
  box18788_9_gram13_run0_eq

def box18788_9_gram13 : Tree 12 := .close 8 0x43212130321042a54385548321535341
private theorem box18788_9_gram13_checked : box18788_9_gram13.checkToFrom row18788Orientation.signs (fun _ => false) box18788_9_gram9_right = true :=
  Tree.checkToFrom_close_eq box18788_9_gram13_run (by decide +kernel)

def box18788_9_gram9 : Tree 12 := .split 3 0x985381439341 4 5 (153875398321045) box18788_9_gram10 box18788_9_gram13
private theorem box18788_9_gram9_checked : box18788_9_gram9.checkToFrom row18788Orientation.signs (fun _ => false) box18788_9_gram8_left = true :=
  Tree.checkToFrom_split_eq box18788_9_gram9_run box18788_9_gram9_left_eq box18788_9_gram9_right_eq box18788_9_gram10_checked box18788_9_gram13_checked

private def box18788_9_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18788_9_gram8_right.bind (run row18788Orientation.signs 21 0x504150315021213032102153534254325341423121304310321021535432405153414253543242314031))).map Grid.toRows)
private def box18788_9_gram14_run0 : Option (Grid 12) := box18788_9_gram14_run0Rows.map Grid.ofRows
private theorem box18788_9_gram14_run0_eq : (box18788_9_gram8_right.bind (run row18788Orientation.signs 21 0x504150315021213032102153534254325341423121304310321021535432405153414253543242314031)) = box18788_9_gram14_run0 := by decide +kernel

private theorem box18788_9_gram14_run : box18788_9_gram8_right.bind (run row18788Orientation.signs 21 0x504150315021213032102153534254325341423121304310321021535432405153414253543242314031) = box18788_9_gram14_run0 :=
  box18788_9_gram14_run0_eq

def box18788_9_gram14 : Tree 12 := .close 21 0x504150315021213032102153534254325341423121304310321021535432405153414253543242314031
private theorem box18788_9_gram14_checked : box18788_9_gram14.checkToFrom row18788Orientation.signs (fun _ => false) box18788_9_gram8_right = true :=
  Tree.checkToFrom_close_eq box18788_9_gram14_run (by decide +kernel)

def box18788_9_gram8 : Tree 12 := .split 16 0x4253915221303210215321303210215350212130321043852153425121303210 3 4 (145010028753523) box18788_9_gram9 box18788_9_gram14
private theorem box18788_9_gram8_checked : box18788_9_gram8.checkToFrom row18788Orientation.signs (fun _ => false) box18788_9_gram0_right = true :=
  Tree.checkToFrom_split_eq box18788_9_gram8_run box18788_9_gram8_left_eq box18788_9_gram8_right_eq box18788_9_gram9_checked box18788_9_gram14_checked

def box18788_9_gram0 : Tree 12 := .split 5 0x21533210215321303210 4 5 (117001101917044) box18788_9_gram1 box18788_9_gram8
private theorem box18788_9_gram0_checked : box18788_9_gram0.checkToFrom row18788Orientation.signs (fun _ => false) box18788_9_start = true :=
  Tree.checkToFrom_split_eq box18788_9_gram0_run box18788_9_gram0_left_eq box18788_9_gram0_right_eq box18788_9_gram1_checked box18788_9_gram8_checked

def box18788_9 : CoherenceTree 12 := .box box18788_9_gram0

theorem box18788_9_checked : box18788_9.withAngles row18788Pattern row18788Orientation.signs row18788Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row18788Pattern) (s := row18788Orientation.signs) (cuts := row18788Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box18788_9_gram0)
    box18788_9_start_eq box18788_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
