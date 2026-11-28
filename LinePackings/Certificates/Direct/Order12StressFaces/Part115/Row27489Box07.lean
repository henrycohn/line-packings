module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27489Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27489Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27489 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27489_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27489Pattern row27489Cuts (206373934487043, 206743370393976)))).map Grid.toRows)
private def box27489_7_start : Option (Grid 12) := box27489_7_startRows.map Grid.ofRows
private theorem box27489_7_start_eq : (some (angleStart row27489Pattern row27489Cuts (206373934487043, 206743370393976))) = box27489_7_start := by decide +kernel

private def box27489_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_7_start.bind (run row27489Orientation.signs 2 0x32102150))).map Grid.toRows)
private def box27489_7_gram0_run0 : Option (Grid 12) := box27489_7_gram0_run0Rows.map Grid.ofRows
private theorem box27489_7_gram0_run0_eq : (box27489_7_start.bind (run row27489Orientation.signs 2 0x32102150)) = box27489_7_gram0_run0 := by decide +kernel

private theorem box27489_7_gram0_run : box27489_7_start.bind (run row27489Orientation.signs 2 0x32102150) = box27489_7_gram0_run0 :=
  box27489_7_gram0_run0_eq

private def box27489_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_7_gram0_run0 0 0 1 7 (-116139792878994) false).map Grid.toRows)
private def box27489_7_gram0_left : Option (Grid 12) := box27489_7_gram0_leftRows.map Grid.ofRows
private theorem box27489_7_gram0_left_eq : splitChild? row27489Orientation.signs box27489_7_gram0_run0 0 0 1 7 (-116139792878994) false = box27489_7_gram0_left := by decide +kernel

private def box27489_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_7_gram0_run0 0 0 1 7 (-116139792878994) true).map Grid.toRows)
private def box27489_7_gram0_right : Option (Grid 12) := box27489_7_gram0_rightRows.map Grid.ofRows
private theorem box27489_7_gram0_right_eq : splitChild? row27489Orientation.signs box27489_7_gram0_run0 0 0 1 7 (-116139792878994) true = box27489_7_gram0_right := by decide +kernel

private def box27489_7_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_7_gram0_left.bind (run row27489Orientation.signs 5 0xa287a781827170417621))).map Grid.toRows)
private def box27489_7_gram1_run0 : Option (Grid 12) := box27489_7_gram1_run0Rows.map Grid.ofRows
private theorem box27489_7_gram1_run0_eq : (box27489_7_gram0_left.bind (run row27489Orientation.signs 5 0xa287a781827170417621)) = box27489_7_gram1_run0 := by decide +kernel

private theorem box27489_7_gram1_run : box27489_7_gram0_left.bind (run row27489Orientation.signs 5 0xa287a781827170417621) = box27489_7_gram1_run0 :=
  box27489_7_gram1_run0_eq

private def box27489_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_7_gram1_run0 0 0 0 7 (79814283701512) false).map Grid.toRows)
private def box27489_7_gram1_left : Option (Grid 12) := box27489_7_gram1_leftRows.map Grid.ofRows
private theorem box27489_7_gram1_left_eq : splitChild? row27489Orientation.signs box27489_7_gram1_run0 0 0 0 7 (79814283701512) false = box27489_7_gram1_left := by decide +kernel

private def box27489_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_7_gram1_run0 0 0 0 7 (79814283701512) true).map Grid.toRows)
private def box27489_7_gram1_right : Option (Grid 12) := box27489_7_gram1_rightRows.map Grid.ofRows
private theorem box27489_7_gram1_right_eq : splitChild? row27489Orientation.signs box27489_7_gram1_run0 0 0 0 7 (79814283701512) true = box27489_7_gram1_right := by decide +kernel

private def box27489_7_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_7_gram1_left.bind (run row27489Orientation.signs 11 0x32102130321050212130a17591735471327071307310))).map Grid.toRows)
private def box27489_7_gram2_run0 : Option (Grid 12) := box27489_7_gram2_run0Rows.map Grid.ofRows
private theorem box27489_7_gram2_run0_eq : (box27489_7_gram1_left.bind (run row27489Orientation.signs 11 0x32102130321050212130a17591735471327071307310)) = box27489_7_gram2_run0 := by decide +kernel

private theorem box27489_7_gram2_run : box27489_7_gram1_left.bind (run row27489Orientation.signs 11 0x32102130321050212130a17591735471327071307310) = box27489_7_gram2_run0 :=
  box27489_7_gram2_run0_eq

private def box27489_7_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_7_gram2_run0 0 0 0 7 (50480442587146) false).map Grid.toRows)
private def box27489_7_gram2_left : Option (Grid 12) := box27489_7_gram2_leftRows.map Grid.ofRows
private theorem box27489_7_gram2_left_eq : splitChild? row27489Orientation.signs box27489_7_gram2_run0 0 0 0 7 (50480442587146) false = box27489_7_gram2_left := by decide +kernel

private def box27489_7_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_7_gram2_run0 0 0 0 7 (50480442587146) true).map Grid.toRows)
private def box27489_7_gram2_right : Option (Grid 12) := box27489_7_gram2_rightRows.map Grid.ofRows
private theorem box27489_7_gram2_right_eq : splitChild? row27489Orientation.signs box27489_7_gram2_run0 0 0 0 7 (50480442587146) true = box27489_7_gram2_right := by decide +kernel

private def box27489_7_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_7_gram2_left.bind (run row27489Orientation.signs 32 0x976276327690974096baa6b9a9b663959273907396537653a952a2814031a621652163215321602195707350974021306120321043756394609492649573927352739073a2814251963192314231403163215321502196705470437073502130732032105073532160215021213091736372954154709270327097407320))).map Grid.toRows)
private def box27489_7_gram3_run0 : Option (Grid 12) := box27489_7_gram3_run0Rows.map Grid.ofRows
private theorem box27489_7_gram3_run0_eq : (box27489_7_gram2_left.bind (run row27489Orientation.signs 32 0x976276327690974096baa6b9a9b663959273907396537653a952a2814031a621652163215321602195707350974021306120321043756394609492649573927352739073a2814251963192314231403163215321502196705470437073502130732032105073532160215021213091736372954154709270327097407320)) = box27489_7_gram3_run0 := by decide +kernel

private def box27489_7_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_7_gram3_run0.bind (run row27489Orientation.signs 31 0x976276327690974096baa6b9a9b663959273907396537653a952a2814031a621652163215321602195707350974021306120321043756394609492649573))).map Grid.toRows)
private def box27489_7_gram3_run32 : Option (Grid 12) := box27489_7_gram3_run32Rows.map Grid.ofRows
private theorem box27489_7_gram3_run32_eq : (box27489_7_gram3_run0.bind (run row27489Orientation.signs 31 0x976276327690974096baa6b9a9b663959273907396537653a952a2814031a621652163215321602195707350974021306120321043756394609492649573)) = box27489_7_gram3_run32 := by decide +kernel

private theorem box27489_7_gram3_run : box27489_7_gram2_left.bind (run row27489Orientation.signs 63 0x976276327690974096baa6b9a9b663959273907396537653a952a2814031a621652163215321602195707350974021306120321043756394609492649573927352739073a2814251963192314231403163215321502196705470437073502130732032105073532160215021213091736372954154709270327097407320) = box27489_7_gram3_run32 :=
  run_from_eq row27489Orientation.signs 32 31 0x976276327690974096baa6b9a9b663959273907396537653a952a2814031a621652163215321602195707350974021306120321043756394609492649573927352739073a2814251963192314231403163215321502196705470437073502130732032105073532160215021213091736372954154709270327097407320 box27489_7_gram3_run0_eq (box27489_7_gram3_run32_eq)

def box27489_7_gram3 : Tree 12 := .close 63 0x976276327690974096baa6b9a9b663959273907396537653a952a2814031a621652163215321602195707350974021306120321043756394609492649573927352739073a2814251963192314231403163215321502196705470437073502130732032105073532160215021213091736372954154709270327097407320
private theorem box27489_7_gram3_checked : box27489_7_gram3.checkToFrom row27489Orientation.signs (fun _ => false) box27489_7_gram2_left = true :=
  Tree.checkToFrom_close_eq box27489_7_gram3_run (by decide +kernel)

private def box27489_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_7_gram2_right.bind (run row27489Orientation.signs 9 0x967076203210609496702130607295413270))).map Grid.toRows)
private def box27489_7_gram4_run0 : Option (Grid 12) := box27489_7_gram4_run0Rows.map Grid.ofRows
private theorem box27489_7_gram4_run0_eq : (box27489_7_gram2_right.bind (run row27489Orientation.signs 9 0x967076203210609496702130607295413270)) = box27489_7_gram4_run0 := by decide +kernel

private theorem box27489_7_gram4_run : box27489_7_gram2_right.bind (run row27489Orientation.signs 9 0x967076203210609496702130607295413270) = box27489_7_gram4_run0 :=
  box27489_7_gram4_run0_eq

private def box27489_7_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_7_gram4_run0 0 0 1 7 (-133431266923147) false).map Grid.toRows)
private def box27489_7_gram4_left : Option (Grid 12) := box27489_7_gram4_leftRows.map Grid.ofRows
private theorem box27489_7_gram4_left_eq : splitChild? row27489Orientation.signs box27489_7_gram4_run0 0 0 1 7 (-133431266923147) false = box27489_7_gram4_left := by decide +kernel

private def box27489_7_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_7_gram4_run0 0 0 1 7 (-133431266923147) true).map Grid.toRows)
private def box27489_7_gram4_right : Option (Grid 12) := box27489_7_gram4_rightRows.map Grid.ofRows
private theorem box27489_7_gram4_right_eq : splitChild? row27489Orientation.signs box27489_7_gram4_run0 0 0 1 7 (-133431266923147) true = box27489_7_gram4_right := by decide +kernel

private def box27489_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_7_gram4_left.bind (run row27489Orientation.signs 13 0x7096907360727062769096707620609497649073607276217310))).map Grid.toRows)
private def box27489_7_gram5_run0 : Option (Grid 12) := box27489_7_gram5_run0Rows.map Grid.ofRows
private theorem box27489_7_gram5_run0_eq : (box27489_7_gram4_left.bind (run row27489Orientation.signs 13 0x7096907360727062769096707620609497649073607276217310)) = box27489_7_gram5_run0 := by decide +kernel

private theorem box27489_7_gram5_run : box27489_7_gram4_left.bind (run row27489Orientation.signs 13 0x7096907360727062769096707620609497649073607276217310) = box27489_7_gram5_run0 :=
  box27489_7_gram5_run0_eq

def box27489_7_gram5 : Tree 12 := .close 13 0x7096907360727062769096707620609497649073607276217310
private theorem box27489_7_gram5_checked : box27489_7_gram5.checkToFrom row27489Orientation.signs (fun _ => false) box27489_7_gram4_left = true :=
  Tree.checkToFrom_close_eq box27489_7_gram5_run (by decide +kernel)

private def box27489_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_7_gram4_right.bind (run row27489Orientation.signs 7 0x9264967076206094425154714371))).map Grid.toRows)
private def box27489_7_gram6_run0 : Option (Grid 12) := box27489_7_gram6_run0Rows.map Grid.ofRows
private theorem box27489_7_gram6_run0_eq : (box27489_7_gram4_right.bind (run row27489Orientation.signs 7 0x9264967076206094425154714371)) = box27489_7_gram6_run0 := by decide +kernel

private theorem box27489_7_gram6_run : box27489_7_gram4_right.bind (run row27489Orientation.signs 7 0x9264967076206094425154714371) = box27489_7_gram6_run0 :=
  box27489_7_gram6_run0_eq

private def box27489_7_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_7_gram6_run0 0 0 0 7 (65147363144329) false).map Grid.toRows)
private def box27489_7_gram6_left : Option (Grid 12) := box27489_7_gram6_leftRows.map Grid.ofRows
private theorem box27489_7_gram6_left_eq : splitChild? row27489Orientation.signs box27489_7_gram6_run0 0 0 0 7 (65147363144329) false = box27489_7_gram6_left := by decide +kernel

private def box27489_7_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_7_gram6_run0 0 0 0 7 (65147363144329) true).map Grid.toRows)
private def box27489_7_gram6_right : Option (Grid 12) := box27489_7_gram6_rightRows.map Grid.ofRows
private theorem box27489_7_gram6_right_eq : splitChild? row27489Orientation.signs box27489_7_gram6_run0 0 0 0 7 (65147363144329) true = box27489_7_gram6_right := by decide +kernel

private def box27489_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_7_gram6_left.bind (run row27489Orientation.signs 32 0x3192913292319130213032109176917561749264907295324251532196709270427021307620321060949764926440319670427043509253427142515341602150214350954021309764957350739670327076207310))).map Grid.toRows)
private def box27489_7_gram7_run0 : Option (Grid 12) := box27489_7_gram7_run0Rows.map Grid.ofRows
private theorem box27489_7_gram7_run0_eq : (box27489_7_gram6_left.bind (run row27489Orientation.signs 32 0x3192913292319130213032109176917561749264907295324251532196709270427021307620321060949764926440319670427043509253427142515341602150214350954021309764957350739670327076207310)) = box27489_7_gram7_run0 := by decide +kernel

private def box27489_7_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_7_gram7_run0.bind (run row27489Orientation.signs 11 0x31929132923191302130321091769175617492649072))).map Grid.toRows)
private def box27489_7_gram7_run32 : Option (Grid 12) := box27489_7_gram7_run32Rows.map Grid.ofRows
private theorem box27489_7_gram7_run32_eq : (box27489_7_gram7_run0.bind (run row27489Orientation.signs 11 0x31929132923191302130321091769175617492649072)) = box27489_7_gram7_run32 := by decide +kernel

private theorem box27489_7_gram7_run : box27489_7_gram6_left.bind (run row27489Orientation.signs 43 0x3192913292319130213032109176917561749264907295324251532196709270427021307620321060949764926440319670427043509253427142515341602150214350954021309764957350739670327076207310) = box27489_7_gram7_run32 :=
  run_from_eq row27489Orientation.signs 32 11 0x3192913292319130213032109176917561749264907295324251532196709270427021307620321060949764926440319670427043509253427142515341602150214350954021309764957350739670327076207310 box27489_7_gram7_run0_eq (box27489_7_gram7_run32_eq)

def box27489_7_gram7 : Tree 12 := .close 43 0x3192913292319130213032109176917561749264907295324251532196709270427021307620321060949764926440319670427043509253427142515341602150214350954021309764957350739670327076207310
private theorem box27489_7_gram7_checked : box27489_7_gram7.checkToFrom row27489Orientation.signs (fun _ => false) box27489_7_gram6_left = true :=
  Tree.checkToFrom_close_eq box27489_7_gram7_run (by decide +kernel)

private def box27489_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_7_gram6_right.bind (run row27489Orientation.signs 8 0x70969764907360729670764076207310))).map Grid.toRows)
private def box27489_7_gram8_run0 : Option (Grid 12) := box27489_7_gram8_run0Rows.map Grid.ofRows
private theorem box27489_7_gram8_run0_eq : (box27489_7_gram6_right.bind (run row27489Orientation.signs 8 0x70969764907360729670764076207310)) = box27489_7_gram8_run0 := by decide +kernel

private theorem box27489_7_gram8_run : box27489_7_gram6_right.bind (run row27489Orientation.signs 8 0x70969764907360729670764076207310) = box27489_7_gram8_run0 :=
  box27489_7_gram8_run0_eq

def box27489_7_gram8 : Tree 12 := .close 8 0x70969764907360729670764076207310
private theorem box27489_7_gram8_checked : box27489_7_gram8.checkToFrom row27489Orientation.signs (fun _ => false) box27489_7_gram6_right = true :=
  Tree.checkToFrom_close_eq box27489_7_gram8_run (by decide +kernel)

def box27489_7_gram6 : Tree 12 := .split 7 0x9264967076206094425154714371 0 7 (65147363144329) box27489_7_gram7 box27489_7_gram8
private theorem box27489_7_gram6_checked : box27489_7_gram6.checkToFrom row27489Orientation.signs (fun _ => false) box27489_7_gram4_right = true :=
  Tree.checkToFrom_split_eq box27489_7_gram6_run box27489_7_gram6_left_eq box27489_7_gram6_right_eq box27489_7_gram7_checked box27489_7_gram8_checked

def box27489_7_gram4 : Tree 12 := .split 9 0x967076203210609496702130607295413270 1 7 (-133431266923147) box27489_7_gram5 box27489_7_gram6
private theorem box27489_7_gram4_checked : box27489_7_gram4.checkToFrom row27489Orientation.signs (fun _ => false) box27489_7_gram2_right = true :=
  Tree.checkToFrom_split_eq box27489_7_gram4_run box27489_7_gram4_left_eq box27489_7_gram4_right_eq box27489_7_gram5_checked box27489_7_gram6_checked

def box27489_7_gram2 : Tree 12 := .split 11 0x32102130321050212130a17591735471327071307310 0 7 (50480442587146) box27489_7_gram3 box27489_7_gram4
private theorem box27489_7_gram2_checked : box27489_7_gram2.checkToFrom row27489Orientation.signs (fun _ => false) box27489_7_gram1_left = true :=
  Tree.checkToFrom_split_eq box27489_7_gram2_run box27489_7_gram2_left_eq box27489_7_gram2_right_eq box27489_7_gram3_checked box27489_7_gram4_checked

private def box27489_7_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_7_gram1_right.bind (run row27489Orientation.signs 8 0x90646072769096706072703171307310))).map Grid.toRows)
private def box27489_7_gram9_run0 : Option (Grid 12) := box27489_7_gram9_run0Rows.map Grid.ofRows
private theorem box27489_7_gram9_run0_eq : (box27489_7_gram1_right.bind (run row27489Orientation.signs 8 0x90646072769096706072703171307310)) = box27489_7_gram9_run0 := by decide +kernel

private theorem box27489_7_gram9_run : box27489_7_gram1_right.bind (run row27489Orientation.signs 8 0x90646072769096706072703171307310) = box27489_7_gram9_run0 :=
  box27489_7_gram9_run0_eq

def box27489_7_gram9 : Tree 12 := .close 8 0x90646072769096706072703171307310
private theorem box27489_7_gram9_checked : box27489_7_gram9.checkToFrom row27489Orientation.signs (fun _ => false) box27489_7_gram1_right = true :=
  Tree.checkToFrom_close_eq box27489_7_gram9_run (by decide +kernel)

def box27489_7_gram1 : Tree 12 := .split 5 0xa287a781827170417621 0 7 (79814283701512) box27489_7_gram2 box27489_7_gram9
private theorem box27489_7_gram1_checked : box27489_7_gram1.checkToFrom row27489Orientation.signs (fun _ => false) box27489_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box27489_7_gram1_run box27489_7_gram1_left_eq box27489_7_gram1_right_eq box27489_7_gram2_checked box27489_7_gram9_checked

private def box27489_7_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_7_gram0_right.bind (run row27489Orientation.signs 4 0x6094917496717641))).map Grid.toRows)
private def box27489_7_gram10_run0 : Option (Grid 12) := box27489_7_gram10_run0Rows.map Grid.ofRows
private theorem box27489_7_gram10_run0_eq : (box27489_7_gram0_right.bind (run row27489Orientation.signs 4 0x6094917496717641)) = box27489_7_gram10_run0 := by decide +kernel

private theorem box27489_7_gram10_run : box27489_7_gram0_right.bind (run row27489Orientation.signs 4 0x6094917496717641) = box27489_7_gram10_run0 :=
  box27489_7_gram10_run0_eq

private def box27489_7_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_7_gram10_run0 0 0 0 7 (103722024096352) false).map Grid.toRows)
private def box27489_7_gram10_left : Option (Grid 12) := box27489_7_gram10_leftRows.map Grid.ofRows
private theorem box27489_7_gram10_left_eq : splitChild? row27489Orientation.signs box27489_7_gram10_run0 0 0 0 7 (103722024096352) false = box27489_7_gram10_left := by decide +kernel

private def box27489_7_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_7_gram10_run0 0 0 0 7 (103722024096352) true).map Grid.toRows)
private def box27489_7_gram10_right : Option (Grid 12) := box27489_7_gram10_rightRows.map Grid.ofRows
private theorem box27489_7_gram10_right_eq : splitChild? row27489Orientation.signs box27489_7_gram10_run0 0 0 0 7 (103722024096352) true = box27489_7_gram10_right := by decide +kernel

private theorem box27489_7_gram11_run : box27489_7_gram10_left.bind (run row27489Orientation.signs 0 0x0) = box27489_7_gram10_left :=
  run_from_zero row27489Orientation.signs 0 box27489_7_gram10_left

private def box27489_7_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_7_gram10_left 0 0 1 7 (-70838004121503) false).map Grid.toRows)
private def box27489_7_gram11_left : Option (Grid 12) := box27489_7_gram11_leftRows.map Grid.ofRows
private theorem box27489_7_gram11_left_eq : splitChild? row27489Orientation.signs box27489_7_gram10_left 0 0 1 7 (-70838004121503) false = box27489_7_gram11_left := by decide +kernel

private def box27489_7_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_7_gram10_left 0 0 1 7 (-70838004121503) true).map Grid.toRows)
private def box27489_7_gram11_right : Option (Grid 12) := box27489_7_gram11_rightRows.map Grid.ofRows
private theorem box27489_7_gram11_right_eq : splitChild? row27489Orientation.signs box27489_7_gram10_left 0 0 1 7 (-70838004121503) true = box27489_7_gram11_right := by decide +kernel

private theorem box27489_7_gram12_run : box27489_7_gram11_left.bind (run row27489Orientation.signs 0 0x0) = box27489_7_gram11_left :=
  run_from_zero row27489Orientation.signs 0 box27489_7_gram11_left

private def box27489_7_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_7_gram11_left 0 0 0 7 (62434312784566) false).map Grid.toRows)
private def box27489_7_gram12_left : Option (Grid 12) := box27489_7_gram12_leftRows.map Grid.ofRows
private theorem box27489_7_gram12_left_eq : splitChild? row27489Orientation.signs box27489_7_gram11_left 0 0 0 7 (62434312784566) false = box27489_7_gram12_left := by decide +kernel

private def box27489_7_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_7_gram11_left 0 0 0 7 (62434312784566) true).map Grid.toRows)
private def box27489_7_gram12_right : Option (Grid 12) := box27489_7_gram12_rightRows.map Grid.ofRows
private theorem box27489_7_gram12_right_eq : splitChild? row27489Orientation.signs box27489_7_gram11_left 0 0 0 7 (62434312784566) true = box27489_7_gram12_right := by decide +kernel

private def box27489_7_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_7_gram12_left.bind (run row27489Orientation.signs 32 0x659363726571764195417621957097409130713021306120731053103210639560946174906454715071705140517621652163216021957054703270735071302130732073105310321061745471507170514051954176217130213073207310321095735073706254715321602150219670327091709540713021307320731032106174706295417621602121303210617454717621213032105021213032707310))).map Grid.toRows)
private def box27489_7_gram13_run0 : Option (Grid 12) := box27489_7_gram13_run0Rows.map Grid.ofRows
private theorem box27489_7_gram13_run0_eq : (box27489_7_gram12_left.bind (run row27489Orientation.signs 32 0x659363726571764195417621957097409130713021306120731053103210639560946174906454715071705140517621652163216021957054703270735071302130732073105310321061745471507170514051954176217130213073207310321095735073706254715321602150219670327091709540713021307320731032106174706295417621602121303210617454717621213032105021213032707310)) = box27489_7_gram13_run0 := by decide +kernel

private def box27489_7_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_7_gram13_run0.bind (run row27489Orientation.signs 32 0x6593637265717641954176219570974091307130213061207310531032106395609461749064547150717051405176216521632160219570547032707350713021307320731053103210617454715071705140519541762171302130732073103210))).map Grid.toRows)
private def box27489_7_gram13_run32 : Option (Grid 12) := box27489_7_gram13_run32Rows.map Grid.ofRows
private theorem box27489_7_gram13_run32_eq : (box27489_7_gram13_run0.bind (run row27489Orientation.signs 32 0x6593637265717641954176219570974091307130213061207310531032106395609461749064547150717051405176216521632160219570547032707350713021307320731053103210617454715071705140519541762171302130732073103210)) = box27489_7_gram13_run32 := by decide +kernel

private def box27489_7_gram13_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_7_gram13_run32.bind (run row27489Orientation.signs 17 0x65936372657176419541762195709740913071302130612073105310321063956094))).map Grid.toRows)
private def box27489_7_gram13_run64 : Option (Grid 12) := box27489_7_gram13_run64Rows.map Grid.ofRows
private theorem box27489_7_gram13_run64_eq : (box27489_7_gram13_run32.bind (run row27489Orientation.signs 17 0x65936372657176419541762195709740913071302130612073105310321063956094)) = box27489_7_gram13_run64 := by decide +kernel

private theorem box27489_7_gram13_run : box27489_7_gram12_left.bind (run row27489Orientation.signs 81 0x659363726571764195417621957097409130713021306120731053103210639560946174906454715071705140517621652163216021957054703270735071302130732073105310321061745471507170514051954176217130213073207310321095735073706254715321602150219670327091709540713021307320731032106174706295417621602121303210617454717621213032105021213032707310) = box27489_7_gram13_run64 :=
  run_from_eq row27489Orientation.signs 32 49 0x659363726571764195417621957097409130713021306120731053103210639560946174906454715071705140517621652163216021957054703270735071302130732073105310321061745471507170514051954176217130213073207310321095735073706254715321602150219670327091709540713021307320731032106174706295417621602121303210617454717621213032105021213032707310 box27489_7_gram13_run0_eq (run_from_eq row27489Orientation.signs 32 17 0x6593637265717641954176219570974091307130213061207310531032106395609461749064547150717051405176216521632160219570547032707350713021307320731053103210617454715071705140519541762171302130732073103210 box27489_7_gram13_run32_eq (box27489_7_gram13_run64_eq))

def box27489_7_gram13 : Tree 12 := .close 81 0x659363726571764195417621957097409130713021306120731053103210639560946174906454715071705140517621652163216021957054703270735071302130732073105310321061745471507170514051954176217130213073207310321095735073706254715321602150219670327091709540713021307320731032106174706295417621602121303210617454717621213032105021213032707310
private theorem box27489_7_gram13_checked : box27489_7_gram13.checkToFrom row27489Orientation.signs (fun _ => false) box27489_7_gram12_left = true :=
  Tree.checkToFrom_close_eq box27489_7_gram13_run (by decide +kernel)

private theorem box27489_7_gram14_run : box27489_7_gram12_right.bind (run row27489Orientation.signs 0 0x0) = box27489_7_gram12_right :=
  run_from_zero row27489Orientation.signs 0 box27489_7_gram12_right

private def box27489_7_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_7_gram12_right 0 0 1 7 (-93488898500249) false).map Grid.toRows)
private def box27489_7_gram14_left : Option (Grid 12) := box27489_7_gram14_leftRows.map Grid.ofRows
private theorem box27489_7_gram14_left_eq : splitChild? row27489Orientation.signs box27489_7_gram12_right 0 0 1 7 (-93488898500249) false = box27489_7_gram14_left := by decide +kernel

private def box27489_7_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_7_gram12_right 0 0 1 7 (-93488898500249) true).map Grid.toRows)
private def box27489_7_gram14_right : Option (Grid 12) := box27489_7_gram14_rightRows.map Grid.ofRows
private theorem box27489_7_gram14_right_eq : splitChild? row27489Orientation.signs box27489_7_gram12_right 0 0 1 7 (-93488898500249) true = box27489_7_gram14_right := by decide +kernel

private def box27489_7_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_7_gram14_left.bind (run row27489Orientation.signs 24 0x709697646072706276909670762097646072706296707640609460729670764076206094967076206094967060727621))).map Grid.toRows)
private def box27489_7_gram15_run0 : Option (Grid 12) := box27489_7_gram15_run0Rows.map Grid.ofRows
private theorem box27489_7_gram15_run0_eq : (box27489_7_gram14_left.bind (run row27489Orientation.signs 24 0x709697646072706276909670762097646072706296707640609460729670764076206094967076206094967060727621)) = box27489_7_gram15_run0 := by decide +kernel

private theorem box27489_7_gram15_run : box27489_7_gram14_left.bind (run row27489Orientation.signs 24 0x709697646072706276909670762097646072706296707640609460729670764076206094967076206094967060727621) = box27489_7_gram15_run0 :=
  box27489_7_gram15_run0_eq

def box27489_7_gram15 : Tree 12 := .close 24 0x709697646072706276909670762097646072706296707640609460729670764076206094967076206094967060727621
private theorem box27489_7_gram15_checked : box27489_7_gram15.checkToFrom row27489Orientation.signs (fun _ => false) box27489_7_gram14_left = true :=
  Tree.checkToFrom_close_eq box27489_7_gram15_run (by decide +kernel)

private def box27489_7_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_7_gram14_right.bind (run row27489Orientation.signs 15 0x709697646072706276909640762060949764967076206094607296717641))).map Grid.toRows)
private def box27489_7_gram16_run0 : Option (Grid 12) := box27489_7_gram16_run0Rows.map Grid.ofRows
private theorem box27489_7_gram16_run0_eq : (box27489_7_gram14_right.bind (run row27489Orientation.signs 15 0x709697646072706276909640762060949764967076206094607296717641)) = box27489_7_gram16_run0 := by decide +kernel

private theorem box27489_7_gram16_run : box27489_7_gram14_right.bind (run row27489Orientation.signs 15 0x709697646072706276909640762060949764967076206094607296717641) = box27489_7_gram16_run0 :=
  box27489_7_gram16_run0_eq

def box27489_7_gram16 : Tree 12 := .close 15 0x709697646072706276909640762060949764967076206094607296717641
private theorem box27489_7_gram16_checked : box27489_7_gram16.checkToFrom row27489Orientation.signs (fun _ => false) box27489_7_gram14_right = true :=
  Tree.checkToFrom_close_eq box27489_7_gram16_run (by decide +kernel)

def box27489_7_gram14 : Tree 12 := .split 0 0x0 1 7 (-93488898500249) box27489_7_gram15 box27489_7_gram16
private theorem box27489_7_gram14_checked : box27489_7_gram14.checkToFrom row27489Orientation.signs (fun _ => false) box27489_7_gram12_right = true :=
  Tree.checkToFrom_split_eq box27489_7_gram14_run box27489_7_gram14_left_eq box27489_7_gram14_right_eq box27489_7_gram15_checked box27489_7_gram16_checked

def box27489_7_gram12 : Tree 12 := .split 0 0x0 0 7 (62434312784566) box27489_7_gram13 box27489_7_gram14
private theorem box27489_7_gram12_checked : box27489_7_gram12.checkToFrom row27489Orientation.signs (fun _ => false) box27489_7_gram11_left = true :=
  Tree.checkToFrom_split_eq box27489_7_gram12_run box27489_7_gram12_left_eq box27489_7_gram12_right_eq box27489_7_gram13_checked box27489_7_gram14_checked

private def box27489_7_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_7_gram11_right.bind (run row27489Orientation.signs 10 0x7621213032103270731070627641216060949671))).map Grid.toRows)
private def box27489_7_gram17_run0 : Option (Grid 12) := box27489_7_gram17_run0Rows.map Grid.ofRows
private theorem box27489_7_gram17_run0_eq : (box27489_7_gram11_right.bind (run row27489Orientation.signs 10 0x7621213032103270731070627641216060949671)) = box27489_7_gram17_run0 := by decide +kernel

private theorem box27489_7_gram17_run : box27489_7_gram11_right.bind (run row27489Orientation.signs 10 0x7621213032103270731070627641216060949671) = box27489_7_gram17_run0 :=
  box27489_7_gram17_run0_eq

def box27489_7_gram17 : Tree 12 := .close 10 0x7621213032103270731070627641216060949671
private theorem box27489_7_gram17_checked : box27489_7_gram17.checkToFrom row27489Orientation.signs (fun _ => false) box27489_7_gram11_right = true :=
  Tree.checkToFrom_close_eq box27489_7_gram17_run (by decide +kernel)

def box27489_7_gram11 : Tree 12 := .split 0 0x0 1 7 (-70838004121503) box27489_7_gram12 box27489_7_gram17
private theorem box27489_7_gram11_checked : box27489_7_gram11.checkToFrom row27489Orientation.signs (fun _ => false) box27489_7_gram10_left = true :=
  Tree.checkToFrom_split_eq box27489_7_gram11_run box27489_7_gram11_left_eq box27489_7_gram11_right_eq box27489_7_gram12_checked box27489_7_gram17_checked

private def box27489_7_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_7_gram10_right.bind (run row27489Orientation.signs 10 0x9064607296707640762060946072706296717640))).map Grid.toRows)
private def box27489_7_gram18_run0 : Option (Grid 12) := box27489_7_gram18_run0Rows.map Grid.ofRows
private theorem box27489_7_gram18_run0_eq : (box27489_7_gram10_right.bind (run row27489Orientation.signs 10 0x9064607296707640762060946072706296717640)) = box27489_7_gram18_run0 := by decide +kernel

private theorem box27489_7_gram18_run : box27489_7_gram10_right.bind (run row27489Orientation.signs 10 0x9064607296707640762060946072706296717640) = box27489_7_gram18_run0 :=
  box27489_7_gram18_run0_eq

def box27489_7_gram18 : Tree 12 := .close 10 0x9064607296707640762060946072706296717640
private theorem box27489_7_gram18_checked : box27489_7_gram18.checkToFrom row27489Orientation.signs (fun _ => false) box27489_7_gram10_right = true :=
  Tree.checkToFrom_close_eq box27489_7_gram18_run (by decide +kernel)

def box27489_7_gram10 : Tree 12 := .split 4 0x6094917496717641 0 7 (103722024096352) box27489_7_gram11 box27489_7_gram18
private theorem box27489_7_gram10_checked : box27489_7_gram10.checkToFrom row27489Orientation.signs (fun _ => false) box27489_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box27489_7_gram10_run box27489_7_gram10_left_eq box27489_7_gram10_right_eq box27489_7_gram11_checked box27489_7_gram18_checked

def box27489_7_gram0 : Tree 12 := .split 2 0x32102150 1 7 (-116139792878994) box27489_7_gram1 box27489_7_gram10
private theorem box27489_7_gram0_checked : box27489_7_gram0.checkToFrom row27489Orientation.signs (fun _ => false) box27489_7_start = true :=
  Tree.checkToFrom_split_eq box27489_7_gram0_run box27489_7_gram0_left_eq box27489_7_gram0_right_eq box27489_7_gram1_checked box27489_7_gram10_checked

def box27489_7 : CoherenceTree 12 := .box box27489_7_gram0

theorem box27489_7_checked : box27489_7.withAngles row27489Pattern row27489Orientation.signs row27489Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27489Pattern) (s := row27489Orientation.signs) (cuts := row27489Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box27489_7_gram0)
    box27489_7_start_eq box27489_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
