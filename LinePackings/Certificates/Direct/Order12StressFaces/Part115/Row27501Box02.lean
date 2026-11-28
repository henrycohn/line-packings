module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27501Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27501Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27501 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27501_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27501Pattern row27501Cuts (204526754952379, 204896190859312)))).map Grid.toRows)
private def box27501_2_start : Option (Grid 12) := box27501_2_startRows.map Grid.ofRows
private theorem box27501_2_start_eq : (some (angleStart row27501Pattern row27501Cuts (204526754952379, 204896190859312))) = box27501_2_start := by decide +kernel

private def box27501_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27501_2_start.bind (run row27501Orientation.signs 30 0x7095b16521656094506165219650216560945061605165215021965021656094965060516521502160952165652150217395b3759275216565212150))).map Grid.toRows)
private def box27501_2_gram0_run0 : Option (Grid 12) := box27501_2_gram0_run0Rows.map Grid.ofRows
private theorem box27501_2_gram0_run0_eq : (box27501_2_start.bind (run row27501Orientation.signs 30 0x7095b16521656094506165219650216560945061605165215021965021656094965060516521502160952165652150217395b3759275216565212150)) = box27501_2_gram0_run0 := by decide +kernel

private theorem box27501_2_gram0_run : box27501_2_start.bind (run row27501Orientation.signs 30 0x7095b16521656094506165219650216560945061605165215021965021656094965060516521502160952165652150217395b3759275216565212150) = box27501_2_gram0_run0 :=
  box27501_2_gram0_run0_eq

private def box27501_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27501Orientation.signs box27501_2_gram0_run0 0 0 0 7 (98533528838822) false).map Grid.toRows)
private def box27501_2_gram0_left : Option (Grid 12) := box27501_2_gram0_leftRows.map Grid.ofRows
private theorem box27501_2_gram0_left_eq : splitChild? row27501Orientation.signs box27501_2_gram0_run0 0 0 0 7 (98533528838822) false = box27501_2_gram0_left := by decide +kernel

private def box27501_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27501Orientation.signs box27501_2_gram0_run0 0 0 0 7 (98533528838822) true).map Grid.toRows)
private def box27501_2_gram0_right : Option (Grid 12) := box27501_2_gram0_rightRows.map Grid.ofRows
private theorem box27501_2_gram0_right_eq : splitChild? row27501Orientation.signs box27501_2_gram0_run0 0 0 0 7 (98533528838822) true = box27501_2_gram0_right := by decide +kernel

private def box27501_2_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27501_2_gram0_left.bind (run row27501Orientation.signs 7 0x80b7a6b5a2b59253b06271303210))).map Grid.toRows)
private def box27501_2_gram1_run0 : Option (Grid 12) := box27501_2_gram1_run0Rows.map Grid.ofRows
private theorem box27501_2_gram1_run0_eq : (box27501_2_gram0_left.bind (run row27501Orientation.signs 7 0x80b7a6b5a2b59253b06271303210)) = box27501_2_gram1_run0 := by decide +kernel

private theorem box27501_2_gram1_run : box27501_2_gram0_left.bind (run row27501Orientation.signs 7 0x80b7a6b5a2b59253b06271303210) = box27501_2_gram1_run0 :=
  box27501_2_gram1_run0_eq

private def box27501_2_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27501Orientation.signs box27501_2_gram1_run0 0 0 1 7 (-133191520339583) false).map Grid.toRows)
private def box27501_2_gram1_left : Option (Grid 12) := box27501_2_gram1_leftRows.map Grid.ofRows
private theorem box27501_2_gram1_left_eq : splitChild? row27501Orientation.signs box27501_2_gram1_run0 0 0 1 7 (-133191520339583) false = box27501_2_gram1_left := by decide +kernel

private def box27501_2_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27501Orientation.signs box27501_2_gram1_run0 0 0 1 7 (-133191520339583) true).map Grid.toRows)
private def box27501_2_gram1_right : Option (Grid 12) := box27501_2_gram1_rightRows.map Grid.ofRows
private theorem box27501_2_gram1_right_eq : splitChild? row27501Orientation.signs box27501_2_gram1_run0 0 0 1 7 (-133191520339583) true = box27501_2_gram1_right := by decide +kernel

private def box27501_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27501_2_gram1_left.bind (run row27501Orientation.signs 32 0x916461939163913232619631923163212130321063959175926561749764216396537162915276323261321065ba73b8a6b5639563946174965376539253a6818621b32163215321965043502130b310321065baa6b5b265b062b15286a1a68186216521602121303210b287a17561742173867263726352a7815471827132717621))).map Grid.toRows)
private def box27501_2_gram2_run0 : Option (Grid 12) := box27501_2_gram2_run0Rows.map Grid.ofRows
private theorem box27501_2_gram2_run0_eq : (box27501_2_gram1_left.bind (run row27501Orientation.signs 32 0x916461939163913232619631923163212130321063959175926561749764216396537162915276323261321065ba73b8a6b5639563946174965376539253a6818621b32163215321965043502130b310321065baa6b5b265b062b15286a1a68186216521602121303210b287a17561742173867263726352a7815471827132717621)) = box27501_2_gram2_run0 := by decide +kernel

private def box27501_2_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27501_2_gram2_run0.bind (run row27501Orientation.signs 32 0x916461939163913232619631923163212130321063959175926561749764216396537162915276323261321065ba73b8a6b5639563946174965376539253a6818621))).map Grid.toRows)
private def box27501_2_gram2_run32 : Option (Grid 12) := box27501_2_gram2_run32Rows.map Grid.ofRows
private theorem box27501_2_gram2_run32_eq : (box27501_2_gram2_run0.bind (run row27501Orientation.signs 32 0x916461939163913232619631923163212130321063959175926561749764216396537162915276323261321065ba73b8a6b5639563946174965376539253a6818621)) = box27501_2_gram2_run32 := by decide +kernel

private def box27501_2_gram2_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27501_2_gram2_run32.bind (run row27501Orientation.signs 1 0x9164))).map Grid.toRows)
private def box27501_2_gram2_run64 : Option (Grid 12) := box27501_2_gram2_run64Rows.map Grid.ofRows
private theorem box27501_2_gram2_run64_eq : (box27501_2_gram2_run32.bind (run row27501Orientation.signs 1 0x9164)) = box27501_2_gram2_run64 := by decide +kernel

private theorem box27501_2_gram2_run : box27501_2_gram1_left.bind (run row27501Orientation.signs 65 0x916461939163913232619631923163212130321063959175926561749764216396537162915276323261321065ba73b8a6b5639563946174965376539253a6818621b32163215321965043502130b310321065baa6b5b265b062b15286a1a68186216521602121303210b287a17561742173867263726352a7815471827132717621) = box27501_2_gram2_run64 :=
  run_from_eq row27501Orientation.signs 32 33 0x916461939163913232619631923163212130321063959175926561749764216396537162915276323261321065ba73b8a6b5639563946174965376539253a6818621b32163215321965043502130b310321065baa6b5b265b062b15286a1a68186216521602121303210b287a17561742173867263726352a7815471827132717621 box27501_2_gram2_run0_eq (run_from_eq row27501Orientation.signs 32 1 0x916461939163913232619631923163212130321063959175926561749764216396537162915276323261321065ba73b8a6b5639563946174965376539253a6818621 box27501_2_gram2_run32_eq (box27501_2_gram2_run64_eq))

def box27501_2_gram2 : Tree 12 := .close 65 0x916461939163913232619631923163212130321063959175926561749764216396537162915276323261321065ba73b8a6b5639563946174965376539253a6818621b32163215321965043502130b310321065baa6b5b265b062b15286a1a68186216521602121303210b287a17561742173867263726352a7815471827132717621
private theorem box27501_2_gram2_checked : box27501_2_gram2.checkToFrom row27501Orientation.signs (fun _ => false) box27501_2_gram1_left = true :=
  Tree.checkToFrom_close_eq box27501_2_gram2_run (by decide +kernel)

private def box27501_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27501_2_gram1_right.bind (run row27501Orientation.signs 8 0x6094a7b19671b175917591747651a741))).map Grid.toRows)
private def box27501_2_gram3_run0 : Option (Grid 12) := box27501_2_gram3_run0Rows.map Grid.ofRows
private theorem box27501_2_gram3_run0_eq : (box27501_2_gram1_right.bind (run row27501Orientation.signs 8 0x6094a7b19671b175917591747651a741)) = box27501_2_gram3_run0 := by decide +kernel

private theorem box27501_2_gram3_run : box27501_2_gram1_right.bind (run row27501Orientation.signs 8 0x6094a7b19671b175917591747651a741) = box27501_2_gram3_run0 :=
  box27501_2_gram3_run0_eq

private def box27501_2_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27501Orientation.signs box27501_2_gram3_run0 0 0 0 7 (57143529381354) false).map Grid.toRows)
private def box27501_2_gram3_left : Option (Grid 12) := box27501_2_gram3_leftRows.map Grid.ofRows
private theorem box27501_2_gram3_left_eq : splitChild? row27501Orientation.signs box27501_2_gram3_run0 0 0 0 7 (57143529381354) false = box27501_2_gram3_left := by decide +kernel

private def box27501_2_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27501Orientation.signs box27501_2_gram3_run0 0 0 0 7 (57143529381354) true).map Grid.toRows)
private def box27501_2_gram3_right : Option (Grid 12) := box27501_2_gram3_rightRows.map Grid.ofRows
private theorem box27501_2_gram3_right_eq : splitChild? row27501Orientation.signs box27501_2_gram3_run0 0 0 0 7 (57143529381354) true = box27501_2_gram3_right := by decide +kernel

private def box27501_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27501_2_gram3_left.bind (run row27501Orientation.signs 32 0x329773967695639597659265976465939653765376323261632153212130321065ba73b8b397a6b56395639461949653a621652163215321b37043709170713021306320321073b8a1b5a281a261b37082702130b31080b7b097a2876352b970827032709740))).map Grid.toRows)
private def box27501_2_gram4_run0 : Option (Grid 12) := box27501_2_gram4_run0Rows.map Grid.ofRows
private theorem box27501_2_gram4_run0_eq : (box27501_2_gram3_left.bind (run row27501Orientation.signs 32 0x329773967695639597659265976465939653765376323261632153212130321065ba73b8b397a6b56395639461949653a621652163215321b37043709170713021306320321073b8a1b5a281a261b37082702130b31080b7b097a2876352b970827032709740)) = box27501_2_gram4_run0 := by decide +kernel

private def box27501_2_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27501_2_gram4_run0.bind (run row27501Orientation.signs 19 0x329773967695639597659265976465939653765376323261632153212130321065ba73b8b397))).map Grid.toRows)
private def box27501_2_gram4_run32 : Option (Grid 12) := box27501_2_gram4_run32Rows.map Grid.ofRows
private theorem box27501_2_gram4_run32_eq : (box27501_2_gram4_run0.bind (run row27501Orientation.signs 19 0x329773967695639597659265976465939653765376323261632153212130321065ba73b8b397)) = box27501_2_gram4_run32 := by decide +kernel

private theorem box27501_2_gram4_run : box27501_2_gram3_left.bind (run row27501Orientation.signs 51 0x329773967695639597659265976465939653765376323261632153212130321065ba73b8b397a6b56395639461949653a621652163215321b37043709170713021306320321073b8a1b5a281a261b37082702130b31080b7b097a2876352b970827032709740) = box27501_2_gram4_run32 :=
  run_from_eq row27501Orientation.signs 32 19 0x329773967695639597659265976465939653765376323261632153212130321065ba73b8b397a6b56395639461949653a621652163215321b37043709170713021306320321073b8a1b5a281a261b37082702130b31080b7b097a2876352b970827032709740 box27501_2_gram4_run0_eq (box27501_2_gram4_run32_eq)

def box27501_2_gram4 : Tree 12 := .close 51 0x329773967695639597659265976465939653765376323261632153212130321065ba73b8b397a6b56395639461949653a621652163215321b37043709170713021306320321073b8a1b5a281a261b37082702130b31080b7b097a2876352b970827032709740
private theorem box27501_2_gram4_checked : box27501_2_gram4.checkToFrom row27501Orientation.signs (fun _ => false) box27501_2_gram3_left = true :=
  Tree.checkToFrom_close_eq box27501_2_gram4_run (by decide +kernel)

private def box27501_2_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27501_2_gram3_right.bind (run row27501Orientation.signs 21 0x976276909670927097609640762097649264607270629670764076206094967076204297607292707640))).map Grid.toRows)
private def box27501_2_gram5_run0 : Option (Grid 12) := box27501_2_gram5_run0Rows.map Grid.ofRows
private theorem box27501_2_gram5_run0_eq : (box27501_2_gram3_right.bind (run row27501Orientation.signs 21 0x976276909670927097609640762097649264607270629670764076206094967076204297607292707640)) = box27501_2_gram5_run0 := by decide +kernel

private theorem box27501_2_gram5_run : box27501_2_gram3_right.bind (run row27501Orientation.signs 21 0x976276909670927097609640762097649264607270629670764076206094967076204297607292707640) = box27501_2_gram5_run0 :=
  box27501_2_gram5_run0_eq

def box27501_2_gram5 : Tree 12 := .close 21 0x976276909670927097609640762097649264607270629670764076206094967076204297607292707640
private theorem box27501_2_gram5_checked : box27501_2_gram5.checkToFrom row27501Orientation.signs (fun _ => false) box27501_2_gram3_right = true :=
  Tree.checkToFrom_close_eq box27501_2_gram5_run (by decide +kernel)

def box27501_2_gram3 : Tree 12 := .split 8 0x6094a7b19671b175917591747651a741 0 7 (57143529381354) box27501_2_gram4 box27501_2_gram5
private theorem box27501_2_gram3_checked : box27501_2_gram3.checkToFrom row27501Orientation.signs (fun _ => false) box27501_2_gram1_right = true :=
  Tree.checkToFrom_split_eq box27501_2_gram3_run box27501_2_gram3_left_eq box27501_2_gram3_right_eq box27501_2_gram4_checked box27501_2_gram5_checked

def box27501_2_gram1 : Tree 12 := .split 7 0x80b7a6b5a2b59253b06271303210 1 7 (-133191520339583) box27501_2_gram2 box27501_2_gram3
private theorem box27501_2_gram1_checked : box27501_2_gram1.checkToFrom row27501Orientation.signs (fun _ => false) box27501_2_gram0_left = true :=
  Tree.checkToFrom_split_eq box27501_2_gram1_run box27501_2_gram1_left_eq box27501_2_gram1_right_eq box27501_2_gram2_checked box27501_2_gram3_checked

private def box27501_2_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27501_2_gram0_right.bind (run row27501Orientation.signs 13 0x9640961091759065609491746072506165215021965076407130))).map Grid.toRows)
private def box27501_2_gram6_run0 : Option (Grid 12) := box27501_2_gram6_run0Rows.map Grid.ofRows
private theorem box27501_2_gram6_run0_eq : (box27501_2_gram0_right.bind (run row27501Orientation.signs 13 0x9640961091759065609491746072506165215021965076407130)) = box27501_2_gram6_run0 := by decide +kernel

private theorem box27501_2_gram6_run : box27501_2_gram0_right.bind (run row27501Orientation.signs 13 0x9640961091759065609491746072506165215021965076407130) = box27501_2_gram6_run0 :=
  box27501_2_gram6_run0_eq

def box27501_2_gram6 : Tree 12 := .close 13 0x9640961091759065609491746072506165215021965076407130
private theorem box27501_2_gram6_checked : box27501_2_gram6.checkToFrom row27501Orientation.signs (fun _ => false) box27501_2_gram0_right = true :=
  Tree.checkToFrom_close_eq box27501_2_gram6_run (by decide +kernel)

def box27501_2_gram0 : Tree 12 := .split 30 0x7095b16521656094506165219650216560945061605165215021965021656094965060516521502160952165652150217395b3759275216565212150 0 7 (98533528838822) box27501_2_gram1 box27501_2_gram6
private theorem box27501_2_gram0_checked : box27501_2_gram0.checkToFrom row27501Orientation.signs (fun _ => false) box27501_2_start = true :=
  Tree.checkToFrom_split_eq box27501_2_gram0_run box27501_2_gram0_left_eq box27501_2_gram0_right_eq box27501_2_gram1_checked box27501_2_gram6_checked

def box27501_2 : CoherenceTree 12 := .box box27501_2_gram0

theorem box27501_2_checked : box27501_2.withAngles row27501Pattern row27501Orientation.signs row27501Cuts
    (fun _ _ => false) (204526754952379, 204896190859312) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27501Pattern) (s := row27501Orientation.signs) (cuts := row27501Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 204896190859312)) (t := box27501_2_gram0)
    box27501_2_start_eq box27501_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
