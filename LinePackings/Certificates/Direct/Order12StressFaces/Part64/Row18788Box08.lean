module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part64.Row18788Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part64.Row18788Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 18788 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box18788_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row18788Pattern row18788Cuts (206743370393976, 207112806300908)))).map Grid.toRows)
private def box18788_8_start : Option (Grid 12) := box18788_8_startRows.map Grid.ofRows
private theorem box18788_8_start_eq : (some (angleStart row18788Pattern row18788Cuts (206743370393976, 207112806300908))) = box18788_8_start := by decide +kernel

private def box18788_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18788_8_start.bind (run row18788Orientation.signs 6 0x215321303210215321303210))).map Grid.toRows)
private def box18788_8_gram0_run0 : Option (Grid 12) := box18788_8_gram0_run0Rows.map Grid.ofRows
private theorem box18788_8_gram0_run0_eq : (box18788_8_start.bind (run row18788Orientation.signs 6 0x215321303210215321303210)) = box18788_8_gram0_run0 := by decide +kernel

private theorem box18788_8_gram0_run : box18788_8_start.bind (run row18788Orientation.signs 6 0x215321303210215321303210) = box18788_8_gram0_run0 :=
  box18788_8_gram0_run0_eq

private def box18788_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18788Orientation.signs box18788_8_gram0_run0 0 0 4 5 (116833522949415) false).map Grid.toRows)
private def box18788_8_gram0_left : Option (Grid 12) := box18788_8_gram0_leftRows.map Grid.ofRows
private theorem box18788_8_gram0_left_eq : splitChild? row18788Orientation.signs box18788_8_gram0_run0 0 0 4 5 (116833522949415) false = box18788_8_gram0_left := by decide +kernel

private def box18788_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18788Orientation.signs box18788_8_gram0_run0 0 0 4 5 (116833522949415) true).map Grid.toRows)
private def box18788_8_gram0_right : Option (Grid 12) := box18788_8_gram0_rightRows.map Grid.ofRows
private theorem box18788_8_gram0_right_eq : splitChild? row18788Orientation.signs box18788_8_gram0_run0 0 0 4 5 (116833522949415) true = box18788_8_gram0_right := by decide +kernel

private def box18788_8_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18788_8_gram0_left.bind (run row18788Orientation.signs 21 0x653290519321502121303210215360322130321021532130321098532153934121303210819491544351))).map Grid.toRows)
private def box18788_8_gram1_run0 : Option (Grid 12) := box18788_8_gram1_run0Rows.map Grid.ofRows
private theorem box18788_8_gram1_run0_eq : (box18788_8_gram0_left.bind (run row18788Orientation.signs 21 0x653290519321502121303210215360322130321021532130321098532153934121303210819491544351)) = box18788_8_gram1_run0 := by decide +kernel

private theorem box18788_8_gram1_run : box18788_8_gram0_left.bind (run row18788Orientation.signs 21 0x653290519321502121303210215360322130321021532130321098532153934121303210819491544351) = box18788_8_gram1_run0 :=
  box18788_8_gram1_run0_eq

private def box18788_8_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18788Orientation.signs box18788_8_gram1_run0 0 0 3 4 (142153186318984) false).map Grid.toRows)
private def box18788_8_gram1_left : Option (Grid 12) := box18788_8_gram1_leftRows.map Grid.ofRows
private theorem box18788_8_gram1_left_eq : splitChild? row18788Orientation.signs box18788_8_gram1_run0 0 0 3 4 (142153186318984) false = box18788_8_gram1_left := by decide +kernel

private def box18788_8_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18788Orientation.signs box18788_8_gram1_run0 0 0 3 4 (142153186318984) true).map Grid.toRows)
private def box18788_8_gram1_right : Option (Grid 12) := box18788_8_gram1_rightRows.map Grid.ofRows
private theorem box18788_8_gram1_right_eq : splitChild? row18788Orientation.signs box18788_8_gram1_run0 0 0 3 4 (142153186318984) true = box18788_8_gram1_right := by decide +kernel

private def box18788_8_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18788_8_gram1_left.bind (run row18788Orientation.signs 32 0x2154546342636532326164314231632121303210428643656184536463545463216364536532613221303210618421636120819461846084915464538143534154314031))).map Grid.toRows)
private def box18788_8_gram2_run0 : Option (Grid 12) := box18788_8_gram2_run0Rows.map Grid.ofRows
private theorem box18788_8_gram2_run0_eq : (box18788_8_gram1_left.bind (run row18788Orientation.signs 32 0x2154546342636532326164314231632121303210428643656184536463545463216364536532613221303210618421636120819461846084915464538143534154314031)) = box18788_8_gram2_run0 := by decide +kernel

private def box18788_8_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18788_8_gram2_run0.bind (run row18788Orientation.signs 2 0x21545463))).map Grid.toRows)
private def box18788_8_gram2_run32 : Option (Grid 12) := box18788_8_gram2_run32Rows.map Grid.ofRows
private theorem box18788_8_gram2_run32_eq : (box18788_8_gram2_run0.bind (run row18788Orientation.signs 2 0x21545463)) = box18788_8_gram2_run32 := by decide +kernel

private theorem box18788_8_gram2_run : box18788_8_gram1_left.bind (run row18788Orientation.signs 34 0x2154546342636532326164314231632121303210428643656184536463545463216364536532613221303210618421636120819461846084915464538143534154314031) = box18788_8_gram2_run32 :=
  run_from_eq row18788Orientation.signs 32 2 0x2154546342636532326164314231632121303210428643656184536463545463216364536532613221303210618421636120819461846084915464538143534154314031 box18788_8_gram2_run0_eq (box18788_8_gram2_run32_eq)

def box18788_8_gram2 : Tree 12 := .close 34 0x2154546342636532326164314231632121303210428643656184536463545463216364536532613221303210618421636120819461846084915464538143534154314031
private theorem box18788_8_gram2_checked : box18788_8_gram2.checkToFrom row18788Orientation.signs (fun _ => false) box18788_8_gram1_left = true :=
  Tree.checkToFrom_close_eq box18788_8_gram2_run (by decide +kernel)

private def box18788_8_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18788_8_gram1_right.bind (run row18788Orientation.signs 7 0x6132984081406120608464534031))).map Grid.toRows)
private def box18788_8_gram3_run0 : Option (Grid 12) := box18788_8_gram3_run0Rows.map Grid.ofRows
private theorem box18788_8_gram3_run0_eq : (box18788_8_gram1_right.bind (run row18788Orientation.signs 7 0x6132984081406120608464534031)) = box18788_8_gram3_run0 := by decide +kernel

private theorem box18788_8_gram3_run : box18788_8_gram1_right.bind (run row18788Orientation.signs 7 0x6132984081406120608464534031) = box18788_8_gram3_run0 :=
  box18788_8_gram3_run0_eq

private def box18788_8_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18788Orientation.signs box18788_8_gram3_run0 0 0 4 5 (71693881273668) false).map Grid.toRows)
private def box18788_8_gram3_left : Option (Grid 12) := box18788_8_gram3_leftRows.map Grid.ofRows
private theorem box18788_8_gram3_left_eq : splitChild? row18788Orientation.signs box18788_8_gram3_run0 0 0 4 5 (71693881273668) false = box18788_8_gram3_left := by decide +kernel

private def box18788_8_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18788Orientation.signs box18788_8_gram3_run0 0 0 4 5 (71693881273668) true).map Grid.toRows)
private def box18788_8_gram3_right : Option (Grid 12) := box18788_8_gram3_rightRows.map Grid.ofRows
private theorem box18788_8_gram3_right_eq : splitChild? row18788Orientation.signs box18788_8_gram3_run0 0 0 4 5 (71693881273668) true = box18788_8_gram3_right := by decide +kernel

private def box18788_8_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18788_8_gram3_left.bind (run row18788Orientation.signs 29 0x43212130321042862194915482939253549193416431423132909840428661849154829380939253549190519341984081949154905464535041))).map Grid.toRows)
private def box18788_8_gram4_run0 : Option (Grid 12) := box18788_8_gram4_run0Rows.map Grid.ofRows
private theorem box18788_8_gram4_run0_eq : (box18788_8_gram3_left.bind (run row18788Orientation.signs 29 0x43212130321042862194915482939253549193416431423132909840428661849154829380939253549190519341984081949154905464535041)) = box18788_8_gram4_run0 := by decide +kernel

private theorem box18788_8_gram4_run : box18788_8_gram3_left.bind (run row18788Orientation.signs 29 0x43212130321042862194915482939253549193416431423132909840428661849154829380939253549190519341984081949154905464535041) = box18788_8_gram4_run0 :=
  box18788_8_gram4_run0_eq

def box18788_8_gram4 : Tree 12 := .close 29 0x43212130321042862194915482939253549193416431423132909840428661849154829380939253549190519341984081949154905464535041
private theorem box18788_8_gram4_checked : box18788_8_gram4.checkToFrom row18788Orientation.signs (fun _ => false) box18788_8_gram3_left = true :=
  Tree.checkToFrom_close_eq box18788_8_gram4_run (by decide +kernel)

private def box18788_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18788_8_gram3_right.bind (run row18788Orientation.signs 12 0x428661844253215361329051213032108194915421535341))).map Grid.toRows)
private def box18788_8_gram5_run0 : Option (Grid 12) := box18788_8_gram5_run0Rows.map Grid.ofRows
private theorem box18788_8_gram5_run0_eq : (box18788_8_gram3_right.bind (run row18788Orientation.signs 12 0x428661844253215361329051213032108194915421535341)) = box18788_8_gram5_run0 := by decide +kernel

private theorem box18788_8_gram5_run : box18788_8_gram3_right.bind (run row18788Orientation.signs 12 0x428661844253215361329051213032108194915421535341) = box18788_8_gram5_run0 :=
  box18788_8_gram5_run0_eq

private def box18788_8_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18788Orientation.signs box18788_8_gram5_run0 0 0 3 4 (174632996309946) false).map Grid.toRows)
private def box18788_8_gram5_left : Option (Grid 12) := box18788_8_gram5_leftRows.map Grid.ofRows
private theorem box18788_8_gram5_left_eq : splitChild? row18788Orientation.signs box18788_8_gram5_run0 0 0 3 4 (174632996309946) false = box18788_8_gram5_left := by decide +kernel

private def box18788_8_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18788Orientation.signs box18788_8_gram5_run0 0 0 3 4 (174632996309946) true).map Grid.toRows)
private def box18788_8_gram5_right : Option (Grid 12) := box18788_8_gram5_rightRows.map Grid.ofRows
private theorem box18788_8_gram5_right_eq : splitChild? row18788Orientation.signs box18788_8_gram5_run0 0 0 3 4 (174632996309946) true = box18788_8_gram5_right := by decide +kernel

private def box18788_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18788_8_gram5_left.bind (run row18788Orientation.signs 26 0x32644263634232616431423121306320321042866184608482939253215381439342613293415341643142314031984021303210))).map Grid.toRows)
private def box18788_8_gram6_run0 : Option (Grid 12) := box18788_8_gram6_run0Rows.map Grid.ofRows
private theorem box18788_8_gram6_run0_eq : (box18788_8_gram5_left.bind (run row18788Orientation.signs 26 0x32644263634232616431423121306320321042866184608482939253215381439342613293415341643142314031984021303210)) = box18788_8_gram6_run0 := by decide +kernel

private theorem box18788_8_gram6_run : box18788_8_gram5_left.bind (run row18788Orientation.signs 26 0x32644263634232616431423121306320321042866184608482939253215381439342613293415341643142314031984021303210) = box18788_8_gram6_run0 :=
  box18788_8_gram6_run0_eq

def box18788_8_gram6 : Tree 12 := .close 26 0x32644263634232616431423121306320321042866184608482939253215381439342613293415341643142314031984021303210
private theorem box18788_8_gram6_checked : box18788_8_gram6.checkToFrom row18788Orientation.signs (fun _ => false) box18788_8_gram5_left = true :=
  Tree.checkToFrom_close_eq box18788_8_gram6_run (by decide +kernel)

private def box18788_8_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18788_8_gram5_right.bind (run row18788Orientation.signs 21 0x428682939253934264314231932121509840213032104286618482932153814390519341534150414031))).map Grid.toRows)
private def box18788_8_gram7_run0 : Option (Grid 12) := box18788_8_gram7_run0Rows.map Grid.ofRows
private theorem box18788_8_gram7_run0_eq : (box18788_8_gram5_right.bind (run row18788Orientation.signs 21 0x428682939253934264314231932121509840213032104286618482932153814390519341534150414031)) = box18788_8_gram7_run0 := by decide +kernel

private theorem box18788_8_gram7_run : box18788_8_gram5_right.bind (run row18788Orientation.signs 21 0x428682939253934264314231932121509840213032104286618482932153814390519341534150414031) = box18788_8_gram7_run0 :=
  box18788_8_gram7_run0_eq

def box18788_8_gram7 : Tree 12 := .close 21 0x428682939253934264314231932121509840213032104286618482932153814390519341534150414031
private theorem box18788_8_gram7_checked : box18788_8_gram7.checkToFrom row18788Orientation.signs (fun _ => false) box18788_8_gram5_right = true :=
  Tree.checkToFrom_close_eq box18788_8_gram7_run (by decide +kernel)

def box18788_8_gram5 : Tree 12 := .split 12 0x428661844253215361329051213032108194915421535341 3 4 (174632996309946) box18788_8_gram6 box18788_8_gram7
private theorem box18788_8_gram5_checked : box18788_8_gram5.checkToFrom row18788Orientation.signs (fun _ => false) box18788_8_gram3_right = true :=
  Tree.checkToFrom_split_eq box18788_8_gram5_run box18788_8_gram5_left_eq box18788_8_gram5_right_eq box18788_8_gram6_checked box18788_8_gram7_checked

def box18788_8_gram3 : Tree 12 := .split 7 0x6132984081406120608464534031 4 5 (71693881273668) box18788_8_gram4 box18788_8_gram5
private theorem box18788_8_gram3_checked : box18788_8_gram3.checkToFrom row18788Orientation.signs (fun _ => false) box18788_8_gram1_right = true :=
  Tree.checkToFrom_split_eq box18788_8_gram3_run box18788_8_gram3_left_eq box18788_8_gram3_right_eq box18788_8_gram4_checked box18788_8_gram5_checked

def box18788_8_gram1 : Tree 12 := .split 21 0x653290519321502121303210215360322130321021532130321098532153934121303210819491544351 3 4 (142153186318984) box18788_8_gram2 box18788_8_gram3
private theorem box18788_8_gram1_checked : box18788_8_gram1.checkToFrom row18788Orientation.signs (fun _ => false) box18788_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box18788_8_gram1_run box18788_8_gram1_left_eq box18788_8_gram1_right_eq box18788_8_gram2_checked box18788_8_gram3_checked

private def box18788_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18788_8_gram0_right.bind (run row18788Orientation.signs 22 0x5021213032102153653260324231213032104253215321303210215391522130321043852153213042103210))).map Grid.toRows)
private def box18788_8_gram8_run0 : Option (Grid 12) := box18788_8_gram8_run0Rows.map Grid.ofRows
private theorem box18788_8_gram8_run0_eq : (box18788_8_gram0_right.bind (run row18788Orientation.signs 22 0x5021213032102153653260324231213032104253215321303210215391522130321043852153213042103210)) = box18788_8_gram8_run0 := by decide +kernel

private theorem box18788_8_gram8_run : box18788_8_gram0_right.bind (run row18788Orientation.signs 22 0x5021213032102153653260324231213032104253215321303210215391522130321043852153213042103210) = box18788_8_gram8_run0 :=
  box18788_8_gram8_run0_eq

private def box18788_8_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18788Orientation.signs box18788_8_gram8_run0 0 0 3 4 (143294061692430) false).map Grid.toRows)
private def box18788_8_gram8_left : Option (Grid 12) := box18788_8_gram8_leftRows.map Grid.ofRows
private theorem box18788_8_gram8_left_eq : splitChild? row18788Orientation.signs box18788_8_gram8_run0 0 0 3 4 (143294061692430) false = box18788_8_gram8_left := by decide +kernel

private def box18788_8_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18788Orientation.signs box18788_8_gram8_run0 0 0 3 4 (143294061692430) true).map Grid.toRows)
private def box18788_8_gram8_right : Option (Grid 12) := box18788_8_gram8_rightRows.map Grid.ofRows
private theorem box18788_8_gram8_right_eq : splitChild? row18788Orientation.signs box18788_8_gram8_run0 0 0 3 4 (143294061692430) true = box18788_8_gram8_right := by decide +kernel

private def box18788_8_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18788_8_gram8_left.bind (run row18788Orientation.signs 3 0x985381439341))).map Grid.toRows)
private def box18788_8_gram9_run0 : Option (Grid 12) := box18788_8_gram9_run0Rows.map Grid.ofRows
private theorem box18788_8_gram9_run0_eq : (box18788_8_gram8_left.bind (run row18788Orientation.signs 3 0x985381439341)) = box18788_8_gram9_run0 := by decide +kernel

private theorem box18788_8_gram9_run : box18788_8_gram8_left.bind (run row18788Orientation.signs 3 0x985381439341) = box18788_8_gram9_run0 :=
  box18788_8_gram9_run0_eq

private def box18788_8_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18788Orientation.signs box18788_8_gram9_run0 0 0 4 5 (154451134905251) false).map Grid.toRows)
private def box18788_8_gram9_left : Option (Grid 12) := box18788_8_gram9_leftRows.map Grid.ofRows
private theorem box18788_8_gram9_left_eq : splitChild? row18788Orientation.signs box18788_8_gram9_run0 0 0 4 5 (154451134905251) false = box18788_8_gram9_left := by decide +kernel

private def box18788_8_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18788Orientation.signs box18788_8_gram9_run0 0 0 4 5 (154451134905251) true).map Grid.toRows)
private def box18788_8_gram9_right : Option (Grid 12) := box18788_8_gram9_rightRows.map Grid.ofRows
private theorem box18788_8_gram9_right_eq : splitChild? row18788Orientation.signs box18788_8_gram9_run0 0 0 4 5 (154451134905251) true = box18788_8_gram9_right := by decide +kernel

private def box18788_8_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18788_8_gram9_left.bind (run row18788Orientation.signs 9 0x984061329051612061846084915464534051))).map Grid.toRows)
private def box18788_8_gram10_run0 : Option (Grid 12) := box18788_8_gram10_run0Rows.map Grid.ofRows
private theorem box18788_8_gram10_run0_eq : (box18788_8_gram9_left.bind (run row18788Orientation.signs 9 0x984061329051612061846084915464534051)) = box18788_8_gram10_run0 := by decide +kernel

private theorem box18788_8_gram10_run : box18788_8_gram9_left.bind (run row18788Orientation.signs 9 0x984061329051612061846084915464534051) = box18788_8_gram10_run0 :=
  box18788_8_gram10_run0_eq

private def box18788_8_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18788Orientation.signs box18788_8_gram10_run0 0 0 3 4 (111384689388191) false).map Grid.toRows)
private def box18788_8_gram10_left : Option (Grid 12) := box18788_8_gram10_leftRows.map Grid.ofRows
private theorem box18788_8_gram10_left_eq : splitChild? row18788Orientation.signs box18788_8_gram10_run0 0 0 3 4 (111384689388191) false = box18788_8_gram10_left := by decide +kernel

private def box18788_8_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18788Orientation.signs box18788_8_gram10_run0 0 0 3 4 (111384689388191) true).map Grid.toRows)
private def box18788_8_gram10_right : Option (Grid 12) := box18788_8_gram10_rightRows.map Grid.ofRows
private theorem box18788_8_gram10_right_eq : splitChild? row18788Orientation.signs box18788_8_gram10_run0 0 0 3 4 (111384689388191) true = box18788_8_gram10_right := by decide +kernel

private def box18788_8_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18788_8_gram10_left.bind (run row18788Orientation.signs 32 0x63212160213061203210618460842163648032402130819563859184618460846453814365326032854153414231803140319840324081954385908591844263645342538543814353414031))).map Grid.toRows)
private def box18788_8_gram11_run0 : Option (Grid 12) := box18788_8_gram11_run0Rows.map Grid.ofRows
private theorem box18788_8_gram11_run0_eq : (box18788_8_gram10_left.bind (run row18788Orientation.signs 32 0x63212160213061203210618460842163648032402130819563859184618460846453814365326032854153414231803140319840324081954385908591844263645342538543814353414031)) = box18788_8_gram11_run0 := by decide +kernel

private def box18788_8_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18788_8_gram11_run0.bind (run row18788Orientation.signs 6 0x632121602130612032106184))).map Grid.toRows)
private def box18788_8_gram11_run32 : Option (Grid 12) := box18788_8_gram11_run32Rows.map Grid.ofRows
private theorem box18788_8_gram11_run32_eq : (box18788_8_gram11_run0.bind (run row18788Orientation.signs 6 0x632121602130612032106184)) = box18788_8_gram11_run32 := by decide +kernel

private theorem box18788_8_gram11_run : box18788_8_gram10_left.bind (run row18788Orientation.signs 38 0x63212160213061203210618460842163648032402130819563859184618460846453814365326032854153414231803140319840324081954385908591844263645342538543814353414031) = box18788_8_gram11_run32 :=
  run_from_eq row18788Orientation.signs 32 6 0x63212160213061203210618460842163648032402130819563859184618460846453814365326032854153414231803140319840324081954385908591844263645342538543814353414031 box18788_8_gram11_run0_eq (box18788_8_gram11_run32_eq)

def box18788_8_gram11 : Tree 12 := .close 38 0x63212160213061203210618460842163648032402130819563859184618460846453814365326032854153414231803140319840324081954385908591844263645342538543814353414031
private theorem box18788_8_gram11_checked : box18788_8_gram11.checkToFrom row18788Orientation.signs (fun _ => false) box18788_8_gram10_left = true :=
  Tree.checkToFrom_close_eq box18788_8_gram11_run (by decide +kernel)

private def box18788_8_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18788_8_gram10_right.bind (run row18788Orientation.signs 20 0x64323261423163214260213064203210618460844263425321538143603232515341643142314031))).map Grid.toRows)
private def box18788_8_gram12_run0 : Option (Grid 12) := box18788_8_gram12_run0Rows.map Grid.ofRows
private theorem box18788_8_gram12_run0_eq : (box18788_8_gram10_right.bind (run row18788Orientation.signs 20 0x64323261423163214260213064203210618460844263425321538143603232515341643142314031)) = box18788_8_gram12_run0 := by decide +kernel

private theorem box18788_8_gram12_run : box18788_8_gram10_right.bind (run row18788Orientation.signs 20 0x64323261423163214260213064203210618460844263425321538143603232515341643142314031) = box18788_8_gram12_run0 :=
  box18788_8_gram12_run0_eq

def box18788_8_gram12 : Tree 12 := .close 20 0x64323261423163214260213064203210618460844263425321538143603232515341643142314031
private theorem box18788_8_gram12_checked : box18788_8_gram12.checkToFrom row18788Orientation.signs (fun _ => false) box18788_8_gram10_right = true :=
  Tree.checkToFrom_close_eq box18788_8_gram12_run (by decide +kernel)

def box18788_8_gram10 : Tree 12 := .split 9 0x984061329051612061846084915464534051 3 4 (111384689388191) box18788_8_gram11 box18788_8_gram12
private theorem box18788_8_gram10_checked : box18788_8_gram10.checkToFrom row18788Orientation.signs (fun _ => false) box18788_8_gram9_left = true :=
  Tree.checkToFrom_split_eq box18788_8_gram10_run box18788_8_gram10_left_eq box18788_8_gram10_right_eq box18788_8_gram11_checked box18788_8_gram12_checked

private def box18788_8_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18788_8_gram9_right.bind (run row18788Orientation.signs 9 0x43212130321042a54385a254548321535341))).map Grid.toRows)
private def box18788_8_gram13_run0 : Option (Grid 12) := box18788_8_gram13_run0Rows.map Grid.ofRows
private theorem box18788_8_gram13_run0_eq : (box18788_8_gram9_right.bind (run row18788Orientation.signs 9 0x43212130321042a54385a254548321535341)) = box18788_8_gram13_run0 := by decide +kernel

private theorem box18788_8_gram13_run : box18788_8_gram9_right.bind (run row18788Orientation.signs 9 0x43212130321042a54385a254548321535341) = box18788_8_gram13_run0 :=
  box18788_8_gram13_run0_eq

def box18788_8_gram13 : Tree 12 := .close 9 0x43212130321042a54385a254548321535341
private theorem box18788_8_gram13_checked : box18788_8_gram13.checkToFrom row18788Orientation.signs (fun _ => false) box18788_8_gram9_right = true :=
  Tree.checkToFrom_close_eq box18788_8_gram13_run (by decide +kernel)

def box18788_8_gram9 : Tree 12 := .split 3 0x985381439341 4 5 (154451134905251) box18788_8_gram10 box18788_8_gram13
private theorem box18788_8_gram9_checked : box18788_8_gram9.checkToFrom row18788Orientation.signs (fun _ => false) box18788_8_gram8_left = true :=
  Tree.checkToFrom_split_eq box18788_8_gram9_run box18788_8_gram9_left_eq box18788_8_gram9_right_eq box18788_8_gram10_checked box18788_8_gram13_checked

private def box18788_8_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18788_8_gram8_right.bind (run row18788Orientation.signs 29 0x43214260213064203210608464534253215343525342653254326032405153414231503121304310321021535432405153414253543242314031))).map Grid.toRows)
private def box18788_8_gram14_run0 : Option (Grid 12) := box18788_8_gram14_run0Rows.map Grid.ofRows
private theorem box18788_8_gram14_run0_eq : (box18788_8_gram8_right.bind (run row18788Orientation.signs 29 0x43214260213064203210608464534253215343525342653254326032405153414231503121304310321021535432405153414253543242314031)) = box18788_8_gram14_run0 := by decide +kernel

private theorem box18788_8_gram14_run : box18788_8_gram8_right.bind (run row18788Orientation.signs 29 0x43214260213064203210608464534253215343525342653254326032405153414231503121304310321021535432405153414253543242314031) = box18788_8_gram14_run0 :=
  box18788_8_gram14_run0_eq

def box18788_8_gram14 : Tree 12 := .close 29 0x43214260213064203210608464534253215343525342653254326032405153414231503121304310321021535432405153414253543242314031
private theorem box18788_8_gram14_checked : box18788_8_gram14.checkToFrom row18788Orientation.signs (fun _ => false) box18788_8_gram8_right = true :=
  Tree.checkToFrom_close_eq box18788_8_gram14_run (by decide +kernel)

def box18788_8_gram8 : Tree 12 := .split 22 0x5021213032102153653260324231213032104253215321303210215391522130321043852153213042103210 3 4 (143294061692430) box18788_8_gram9 box18788_8_gram14
private theorem box18788_8_gram8_checked : box18788_8_gram8.checkToFrom row18788Orientation.signs (fun _ => false) box18788_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box18788_8_gram8_run box18788_8_gram8_left_eq box18788_8_gram8_right_eq box18788_8_gram9_checked box18788_8_gram14_checked

def box18788_8_gram0 : Tree 12 := .split 6 0x215321303210215321303210 4 5 (116833522949415) box18788_8_gram1 box18788_8_gram8
private theorem box18788_8_gram0_checked : box18788_8_gram0.checkToFrom row18788Orientation.signs (fun _ => false) box18788_8_start = true :=
  Tree.checkToFrom_split_eq box18788_8_gram0_run box18788_8_gram0_left_eq box18788_8_gram0_right_eq box18788_8_gram1_checked box18788_8_gram8_checked

def box18788_8 : CoherenceTree 12 := .box box18788_8_gram0

theorem box18788_8_checked : box18788_8.withAngles row18788Pattern row18788Orientation.signs row18788Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row18788Pattern) (s := row18788Orientation.signs) (cuts := row18788Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box18788_8_gram0)
    box18788_8_start_eq box18788_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
