module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part126.Row28022Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part126.Row28022Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 28022 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box28022_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row28022Pattern row28022Cuts (205265626766245, 205635062673177)))).map Grid.toRows)
private def box28022_4_start : Option (Grid 12) := box28022_4_startRows.map Grid.ofRows
private theorem box28022_4_start_eq : (some (angleStart row28022Pattern row28022Cuts (205265626766245, 205635062673177))) = box28022_4_start := by decide +kernel

private def box28022_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_4_start.bind (run row28022Orientation.signs 11 0x6340712054a3a153a053a04386916391609121608640))).map Grid.toRows)
private def box28022_4_gram0_run0 : Option (Grid 12) := box28022_4_gram0_run0Rows.map Grid.ofRows
private theorem box28022_4_gram0_run0_eq : (box28022_4_start.bind (run row28022Orientation.signs 11 0x6340712054a3a153a053a04386916391609121608640)) = box28022_4_gram0_run0 := by decide +kernel

private theorem box28022_4_gram0_run : box28022_4_start.bind (run row28022Orientation.signs 11 0x6340712054a3a153a053a04386916391609121608640) = box28022_4_gram0_run0 :=
  box28022_4_gram0_run0_eq

private def box28022_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_4_gram0_run0 0 0 3 11 (-111770001300544) false).map Grid.toRows)
private def box28022_4_gram0_left : Option (Grid 12) := box28022_4_gram0_leftRows.map Grid.ofRows
private theorem box28022_4_gram0_left_eq : splitChild? row28022Orientation.signs box28022_4_gram0_run0 0 0 3 11 (-111770001300544) false = box28022_4_gram0_left := by decide +kernel

private def box28022_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_4_gram0_run0 0 0 3 11 (-111770001300544) true).map Grid.toRows)
private def box28022_4_gram0_right : Option (Grid 12) := box28022_4_gram0_rightRows.map Grid.ofRows
private theorem box28022_4_gram0_right_eq : splitChild? row28022Orientation.signs box28022_4_gram0_run0 0 0 3 11 (-111770001300544) true = box28022_4_gram0_right := by decide +kernel

private theorem box28022_4_gram1_run : box28022_4_gram0_left.bind (run row28022Orientation.signs 0 0x0) = box28022_4_gram0_left :=
  run_from_zero row28022Orientation.signs 0 box28022_4_gram0_left

private def box28022_4_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_4_gram0_left 0 0 1 11 (79611047062818) false).map Grid.toRows)
private def box28022_4_gram1_left : Option (Grid 12) := box28022_4_gram1_leftRows.map Grid.ofRows
private theorem box28022_4_gram1_left_eq : splitChild? row28022Orientation.signs box28022_4_gram0_left 0 0 1 11 (79611047062818) false = box28022_4_gram1_left := by decide +kernel

private def box28022_4_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_4_gram0_left 0 0 1 11 (79611047062818) true).map Grid.toRows)
private def box28022_4_gram1_right : Option (Grid 12) := box28022_4_gram1_rightRows.map Grid.ofRows
private theorem box28022_4_gram1_right_eq : splitChild? row28022Orientation.signs box28022_4_gram0_left 0 0 1 11 (79611047062818) true = box28022_4_gram1_right := by decide +kernel

private def box28022_4_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_4_gram1_left.bind (run row28022Orientation.signs 16 0x806286918291609192612190926061846084849381939183908398b186b1b691))).map Grid.toRows)
private def box28022_4_gram2_run0 : Option (Grid 12) := box28022_4_gram2_run0Rows.map Grid.ofRows
private theorem box28022_4_gram2_run0_eq : (box28022_4_gram1_left.bind (run row28022Orientation.signs 16 0x806286918291609192612190926061846084849381939183908398b186b1b691)) = box28022_4_gram2_run0 := by decide +kernel

private theorem box28022_4_gram2_run : box28022_4_gram1_left.bind (run row28022Orientation.signs 16 0x806286918291609192612190926061846084849381939183908398b186b1b691) = box28022_4_gram2_run0 :=
  box28022_4_gram2_run0_eq

def box28022_4_gram2 : Tree 12 := .close 16 0x806286918291609192612190926061846084849381939183908398b186b1b691
private theorem box28022_4_gram2_checked : box28022_4_gram2.checkToFrom row28022Orientation.signs (fun _ => false) box28022_4_gram1_left = true :=
  Tree.checkToFrom_close_eq box28022_4_gram2_run (by decide +kernel)

private def box28022_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_4_gram1_right.bind (run row28022Orientation.signs 7 0xb195b043b49395b1b381b195b051))).map Grid.toRows)
private def box28022_4_gram3_run0 : Option (Grid 12) := box28022_4_gram3_run0Rows.map Grid.ofRows
private theorem box28022_4_gram3_run0_eq : (box28022_4_gram1_right.bind (run row28022Orientation.signs 7 0xb195b043b49395b1b381b195b051)) = box28022_4_gram3_run0 := by decide +kernel

private theorem box28022_4_gram3_run : box28022_4_gram1_right.bind (run row28022Orientation.signs 7 0xb195b043b49395b1b381b195b051) = box28022_4_gram3_run0 :=
  box28022_4_gram3_run0_eq

private def box28022_4_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_4_gram3_run0 0 0 3 11 (-145752117795855) false).map Grid.toRows)
private def box28022_4_gram3_left : Option (Grid 12) := box28022_4_gram3_leftRows.map Grid.ofRows
private theorem box28022_4_gram3_left_eq : splitChild? row28022Orientation.signs box28022_4_gram3_run0 0 0 3 11 (-145752117795855) false = box28022_4_gram3_left := by decide +kernel

private def box28022_4_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_4_gram3_run0 0 0 3 11 (-145752117795855) true).map Grid.toRows)
private def box28022_4_gram3_right : Option (Grid 12) := box28022_4_gram3_rightRows.map Grid.ofRows
private theorem box28022_4_gram3_right_eq : splitChild? row28022Orientation.signs box28022_4_gram3_run0 0 0 3 11 (-145752117795855) true = box28022_4_gram3_right := by decide +kernel

private def box28022_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_4_gram3_left.bind (run row28022Orientation.signs 1 0xb031))).map Grid.toRows)
private def box28022_4_gram4_run0 : Option (Grid 12) := box28022_4_gram4_run0Rows.map Grid.ofRows
private theorem box28022_4_gram4_run0_eq : (box28022_4_gram3_left.bind (run row28022Orientation.signs 1 0xb031)) = box28022_4_gram4_run0 := by decide +kernel

private theorem box28022_4_gram4_run : box28022_4_gram3_left.bind (run row28022Orientation.signs 1 0xb031) = box28022_4_gram4_run0 :=
  box28022_4_gram4_run0_eq

def box28022_4_gram4 : Tree 12 := .close 1 0xb031
private theorem box28022_4_gram4_checked : box28022_4_gram4.checkToFrom row28022Orientation.signs (fun _ => false) box28022_4_gram3_left = true :=
  Tree.checkToFrom_close_eq box28022_4_gram4_run (by decide +kernel)

private def box28022_4_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_4_gram3_right.bind (run row28022Orientation.signs 32 0xa092a062a952a29152919261526195b02190a94052a7a287a964a8939483a653a05391436591829150916381926195b02190a940a640943061846084a9648493819391839083b043869150919481926195b02160a64098b3b493b083609250b19261))).map Grid.toRows)
private def box28022_4_gram5_run0 : Option (Grid 12) := box28022_4_gram5_run0Rows.map Grid.ofRows
private theorem box28022_4_gram5_run0_eq : (box28022_4_gram3_right.bind (run row28022Orientation.signs 32 0xa092a062a952a29152919261526195b02190a94052a7a287a964a8939483a653a05391436591829150916381926195b02190a940a640943061846084a9648493819391839083b043869150919481926195b02160a64098b3b493b083609250b19261)) = box28022_4_gram5_run0 := by decide +kernel

private def box28022_4_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_4_gram5_run0.bind (run row28022Orientation.signs 17 0xa092a062a952a29152919261526195b02190a94052a7a287a964a8939483a653a053))).map Grid.toRows)
private def box28022_4_gram5_run32 : Option (Grid 12) := box28022_4_gram5_run32Rows.map Grid.ofRows
private theorem box28022_4_gram5_run32_eq : (box28022_4_gram5_run0.bind (run row28022Orientation.signs 17 0xa092a062a952a29152919261526195b02190a94052a7a287a964a8939483a653a053)) = box28022_4_gram5_run32 := by decide +kernel

private theorem box28022_4_gram5_run : box28022_4_gram3_right.bind (run row28022Orientation.signs 49 0xa092a062a952a29152919261526195b02190a94052a7a287a964a8939483a653a05391436591829150916381926195b02190a940a640943061846084a9648493819391839083b043869150919481926195b02160a64098b3b493b083609250b19261) = box28022_4_gram5_run32 :=
  run_from_eq row28022Orientation.signs 32 17 0xa092a062a952a29152919261526195b02190a94052a7a287a964a8939483a653a05391436591829150916381926195b02190a940a640943061846084a9648493819391839083b043869150919481926195b02160a64098b3b493b083609250b19261 box28022_4_gram5_run0_eq (box28022_4_gram5_run32_eq)

def box28022_4_gram5 : Tree 12 := .close 49 0xa092a062a952a29152919261526195b02190a94052a7a287a964a8939483a653a05391436591829150916381926195b02190a940a640943061846084a9648493819391839083b043869150919481926195b02160a64098b3b493b083609250b19261
private theorem box28022_4_gram5_checked : box28022_4_gram5.checkToFrom row28022Orientation.signs (fun _ => false) box28022_4_gram3_right = true :=
  Tree.checkToFrom_close_eq box28022_4_gram5_run (by decide +kernel)

def box28022_4_gram3 : Tree 12 := .split 7 0xb195b043b49395b1b381b195b051 3 11 (-145752117795855) box28022_4_gram4 box28022_4_gram5
private theorem box28022_4_gram3_checked : box28022_4_gram3.checkToFrom row28022Orientation.signs (fun _ => false) box28022_4_gram1_right = true :=
  Tree.checkToFrom_split_eq box28022_4_gram3_run box28022_4_gram3_left_eq box28022_4_gram3_right_eq box28022_4_gram4_checked box28022_4_gram5_checked

def box28022_4_gram1 : Tree 12 := .split 0 0x0 1 11 (79611047062818) box28022_4_gram2 box28022_4_gram3
private theorem box28022_4_gram1_checked : box28022_4_gram1.checkToFrom row28022Orientation.signs (fun _ => false) box28022_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box28022_4_gram1_run box28022_4_gram1_left_eq box28022_4_gram1_right_eq box28022_4_gram2_checked box28022_4_gram3_checked

private theorem box28022_4_gram6_run : box28022_4_gram0_right.bind (run row28022Orientation.signs 0 0x0) = box28022_4_gram0_right :=
  run_from_zero row28022Orientation.signs 0 box28022_4_gram0_right

private def box28022_4_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_4_gram0_right 0 0 1 11 (80509906179678) false).map Grid.toRows)
private def box28022_4_gram6_left : Option (Grid 12) := box28022_4_gram6_leftRows.map Grid.ofRows
private theorem box28022_4_gram6_left_eq : splitChild? row28022Orientation.signs box28022_4_gram0_right 0 0 1 11 (80509906179678) false = box28022_4_gram6_left := by decide +kernel

private def box28022_4_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_4_gram0_right 0 0 1 11 (80509906179678) true).map Grid.toRows)
private def box28022_4_gram6_right : Option (Grid 12) := box28022_4_gram6_rightRows.map Grid.ofRows
private theorem box28022_4_gram6_right_eq : splitChild? row28022Orientation.signs box28022_4_gram0_right 0 0 1 11 (80509906179678) true = box28022_4_gram6_right := by decide +kernel

private def box28022_4_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_4_gram6_left.bind (run row28022Orientation.signs 2 0xb98398b1))).map Grid.toRows)
private def box28022_4_gram7_run0 : Option (Grid 12) := box28022_4_gram7_run0Rows.map Grid.ofRows
private theorem box28022_4_gram7_run0_eq : (box28022_4_gram6_left.bind (run row28022Orientation.signs 2 0xb98398b1)) = box28022_4_gram7_run0 := by decide +kernel

private theorem box28022_4_gram7_run : box28022_4_gram6_left.bind (run row28022Orientation.signs 2 0xb98398b1) = box28022_4_gram7_run0 :=
  box28022_4_gram7_run0_eq

def box28022_4_gram7 : Tree 12 := .close 2 0xb98398b1
private theorem box28022_4_gram7_checked : box28022_4_gram7.checkToFrom row28022Orientation.signs (fun _ => false) box28022_4_gram6_left = true :=
  Tree.checkToFrom_close_eq box28022_4_gram7_run (by decide +kernel)

private def box28022_4_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_4_gram6_right.bind (run row28022Orientation.signs 6 0xb19595b1b19595b1b195b051))).map Grid.toRows)
private def box28022_4_gram8_run0 : Option (Grid 12) := box28022_4_gram8_run0Rows.map Grid.ofRows
private theorem box28022_4_gram8_run0_eq : (box28022_4_gram6_right.bind (run row28022Orientation.signs 6 0xb19595b1b19595b1b195b051)) = box28022_4_gram8_run0 := by decide +kernel

private theorem box28022_4_gram8_run : box28022_4_gram6_right.bind (run row28022Orientation.signs 6 0xb19595b1b19595b1b195b051) = box28022_4_gram8_run0 :=
  box28022_4_gram8_run0_eq

private def box28022_4_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_4_gram8_run0 0 0 3 11 (-64837470614227) false).map Grid.toRows)
private def box28022_4_gram8_left : Option (Grid 12) := box28022_4_gram8_leftRows.map Grid.ofRows
private theorem box28022_4_gram8_left_eq : splitChild? row28022Orientation.signs box28022_4_gram8_run0 0 0 3 11 (-64837470614227) false = box28022_4_gram8_left := by decide +kernel

private def box28022_4_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_4_gram8_run0 0 0 3 11 (-64837470614227) true).map Grid.toRows)
private def box28022_4_gram8_right : Option (Grid 12) := box28022_4_gram8_rightRows.map Grid.ofRows
private theorem box28022_4_gram8_right_eq : splitChild? row28022Orientation.signs box28022_4_gram8_run0 0 0 3 11 (-64837470614227) true = box28022_4_gram8_right := by decide +kernel

private def box28022_4_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_4_gram8_left.bind (run row28022Orientation.signs 1 0xb493))).map Grid.toRows)
private def box28022_4_gram9_run0 : Option (Grid 12) := box28022_4_gram9_run0Rows.map Grid.ofRows
private theorem box28022_4_gram9_run0_eq : (box28022_4_gram8_left.bind (run row28022Orientation.signs 1 0xb493)) = box28022_4_gram9_run0 := by decide +kernel

private theorem box28022_4_gram9_run : box28022_4_gram8_left.bind (run row28022Orientation.signs 1 0xb493) = box28022_4_gram9_run0 :=
  box28022_4_gram9_run0_eq

private def box28022_4_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_4_gram9_run0 0 0 1 11 (108620884945477) false).map Grid.toRows)
private def box28022_4_gram9_left : Option (Grid 12) := box28022_4_gram9_leftRows.map Grid.ofRows
private theorem box28022_4_gram9_left_eq : splitChild? row28022Orientation.signs box28022_4_gram9_run0 0 0 1 11 (108620884945477) false = box28022_4_gram9_left := by decide +kernel

private def box28022_4_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_4_gram9_run0 0 0 1 11 (108620884945477) true).map Grid.toRows)
private def box28022_4_gram9_right : Option (Grid 12) := box28022_4_gram9_rightRows.map Grid.ofRows
private theorem box28022_4_gram9_right_eq : splitChild? row28022Orientation.signs box28022_4_gram9_run0 0 0 1 11 (108620884945477) true = box28022_4_gram9_right := by decide +kernel

private def box28022_4_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_4_gram9_left.bind (run row28022Orientation.signs 32 0x321032a921a9a287a195a964a893a953a65365918291926195b094b0219050919261a95195b0216060b4a964a653b053b04360926591b0915091b4819261b4902160a64063b460b484939083a053b04398b195b150b1b691b091b481b451))).map Grid.toRows)
private def box28022_4_gram10_run0 : Option (Grid 12) := box28022_4_gram10_run0Rows.map Grid.ofRows
private theorem box28022_4_gram10_run0_eq : (box28022_4_gram9_left.bind (run row28022Orientation.signs 32 0x321032a921a9a287a195a964a893a953a65365918291926195b094b0219050919261a95195b0216060b4a964a653b053b04360926591b0915091b4819261b4902160a64063b460b484939083a053b04398b195b150b1b691b091b481b451)) = box28022_4_gram10_run0 := by decide +kernel

private def box28022_4_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_4_gram10_run0.bind (run row28022Orientation.signs 15 0x321032a921a9a287a195a964a893a953a65365918291926195b094b02190))).map Grid.toRows)
private def box28022_4_gram10_run32 : Option (Grid 12) := box28022_4_gram10_run32Rows.map Grid.ofRows
private theorem box28022_4_gram10_run32_eq : (box28022_4_gram10_run0.bind (run row28022Orientation.signs 15 0x321032a921a9a287a195a964a893a953a65365918291926195b094b02190)) = box28022_4_gram10_run32 := by decide +kernel

private theorem box28022_4_gram10_run : box28022_4_gram9_left.bind (run row28022Orientation.signs 47 0x321032a921a9a287a195a964a893a953a65365918291926195b094b0219050919261a95195b0216060b4a964a653b053b04360926591b0915091b4819261b4902160a64063b460b484939083a053b04398b195b150b1b691b091b481b451) = box28022_4_gram10_run32 :=
  run_from_eq row28022Orientation.signs 32 15 0x321032a921a9a287a195a964a893a953a65365918291926195b094b0219050919261a95195b0216060b4a964a653b053b04360926591b0915091b4819261b4902160a64063b460b484939083a053b04398b195b150b1b691b091b481b451 box28022_4_gram10_run0_eq (box28022_4_gram10_run32_eq)

def box28022_4_gram10 : Tree 12 := .close 47 0x321032a921a9a287a195a964a893a953a65365918291926195b094b0219050919261a95195b0216060b4a964a653b053b04360926591b0915091b4819261b4902160a64063b460b484939083a053b04398b195b150b1b691b091b481b451
private theorem box28022_4_gram10_checked : box28022_4_gram10.checkToFrom row28022Orientation.signs (fun _ => false) box28022_4_gram9_left = true :=
  Tree.checkToFrom_close_eq box28022_4_gram10_run (by decide +kernel)

private def box28022_4_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_4_gram9_right.bind (run row28022Orientation.signs 32 0xa062a691a291a091a96192612160a1b561b560b465a4ba64a964a953a65354b1b6916591a951b45195b0a6406340b1956184b49384935493a05395b186916391b091609150919831943191b5b19595b1b051))).map Grid.toRows)
private def box28022_4_gram11_run0 : Option (Grid 12) := box28022_4_gram11_run0Rows.map Grid.ofRows
private theorem box28022_4_gram11_run0_eq : (box28022_4_gram9_right.bind (run row28022Orientation.signs 32 0xa062a691a291a091a96192612160a1b561b560b465a4ba64a964a953a65354b1b6916591a951b45195b0a6406340b1956184b49384935493a05395b186916391b091609150919831943191b5b19595b1b051)) = box28022_4_gram11_run0 := by decide +kernel

private def box28022_4_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_4_gram11_run0.bind (run row28022Orientation.signs 9 0xa062a691a291a091a96192612160a1b561b5))).map Grid.toRows)
private def box28022_4_gram11_run32 : Option (Grid 12) := box28022_4_gram11_run32Rows.map Grid.ofRows
private theorem box28022_4_gram11_run32_eq : (box28022_4_gram11_run0.bind (run row28022Orientation.signs 9 0xa062a691a291a091a96192612160a1b561b5)) = box28022_4_gram11_run32 := by decide +kernel

private theorem box28022_4_gram11_run : box28022_4_gram9_right.bind (run row28022Orientation.signs 41 0xa062a691a291a091a96192612160a1b561b560b465a4ba64a964a953a65354b1b6916591a951b45195b0a6406340b1956184b49384935493a05395b186916391b091609150919831943191b5b19595b1b051) = box28022_4_gram11_run32 :=
  run_from_eq row28022Orientation.signs 32 9 0xa062a691a291a091a96192612160a1b561b560b465a4ba64a964a953a65354b1b6916591a951b45195b0a6406340b1956184b49384935493a05395b186916391b091609150919831943191b5b19595b1b051 box28022_4_gram11_run0_eq (box28022_4_gram11_run32_eq)

def box28022_4_gram11 : Tree 12 := .close 41 0xa062a691a291a091a96192612160a1b561b560b465a4ba64a964a953a65354b1b6916591a951b45195b0a6406340b1956184b49384935493a05395b186916391b091609150919831943191b5b19595b1b051
private theorem box28022_4_gram11_checked : box28022_4_gram11.checkToFrom row28022Orientation.signs (fun _ => false) box28022_4_gram9_right = true :=
  Tree.checkToFrom_close_eq box28022_4_gram11_run (by decide +kernel)

def box28022_4_gram9 : Tree 12 := .split 1 0xb493 1 11 (108620884945477) box28022_4_gram10 box28022_4_gram11
private theorem box28022_4_gram9_checked : box28022_4_gram9.checkToFrom row28022Orientation.signs (fun _ => false) box28022_4_gram8_left = true :=
  Tree.checkToFrom_split_eq box28022_4_gram9_run box28022_4_gram9_left_eq box28022_4_gram9_right_eq box28022_4_gram10_checked box28022_4_gram11_checked

private def box28022_4_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_4_gram8_right.bind (run row28022Orientation.signs 32 0x706270916091978176817190974074ba71ba70ba97b8b7a871a5a1b4a0b46184a864a8b3a6b3b083ba53b6918691b45154a0a14075bab398b195a0b498b3b483ba5395b1b091b451))).map Grid.toRows)
private def box28022_4_gram12_run0 : Option (Grid 12) := box28022_4_gram12_run0Rows.map Grid.ofRows
private theorem box28022_4_gram12_run0_eq : (box28022_4_gram8_right.bind (run row28022Orientation.signs 32 0x706270916091978176817190974074ba71ba70ba97b8b7a871a5a1b4a0b46184a864a8b3a6b3b083ba53b6918691b45154a0a14075bab398b195a0b498b3b483ba5395b1b091b451)) = box28022_4_gram12_run0 := by decide +kernel

private def box28022_4_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_4_gram12_run0.bind (run row28022Orientation.signs 4 0x7062709160919781))).map Grid.toRows)
private def box28022_4_gram12_run32 : Option (Grid 12) := box28022_4_gram12_run32Rows.map Grid.ofRows
private theorem box28022_4_gram12_run32_eq : (box28022_4_gram12_run0.bind (run row28022Orientation.signs 4 0x7062709160919781)) = box28022_4_gram12_run32 := by decide +kernel

private theorem box28022_4_gram12_run : box28022_4_gram8_right.bind (run row28022Orientation.signs 36 0x706270916091978176817190974074ba71ba70ba97b8b7a871a5a1b4a0b46184a864a8b3a6b3b083ba53b6918691b45154a0a14075bab398b195a0b498b3b483ba5395b1b091b451) = box28022_4_gram12_run32 :=
  run_from_eq row28022Orientation.signs 32 4 0x706270916091978176817190974074ba71ba70ba97b8b7a871a5a1b4a0b46184a864a8b3a6b3b083ba53b6918691b45154a0a14075bab398b195a0b498b3b483ba5395b1b091b451 box28022_4_gram12_run0_eq (box28022_4_gram12_run32_eq)

def box28022_4_gram12 : Tree 12 := .close 36 0x706270916091978176817190974074ba71ba70ba97b8b7a871a5a1b4a0b46184a864a8b3a6b3b083ba53b6918691b45154a0a14075bab398b195a0b498b3b483ba5395b1b091b451
private theorem box28022_4_gram12_checked : box28022_4_gram12.checkToFrom row28022Orientation.signs (fun _ => false) box28022_4_gram8_right = true :=
  Tree.checkToFrom_close_eq box28022_4_gram12_run (by decide +kernel)

def box28022_4_gram8 : Tree 12 := .split 6 0xb19595b1b19595b1b195b051 3 11 (-64837470614227) box28022_4_gram9 box28022_4_gram12
private theorem box28022_4_gram8_checked : box28022_4_gram8.checkToFrom row28022Orientation.signs (fun _ => false) box28022_4_gram6_right = true :=
  Tree.checkToFrom_split_eq box28022_4_gram8_run box28022_4_gram8_left_eq box28022_4_gram8_right_eq box28022_4_gram9_checked box28022_4_gram12_checked

def box28022_4_gram6 : Tree 12 := .split 0 0x0 1 11 (80509906179678) box28022_4_gram7 box28022_4_gram8
private theorem box28022_4_gram6_checked : box28022_4_gram6.checkToFrom row28022Orientation.signs (fun _ => false) box28022_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box28022_4_gram6_run box28022_4_gram6_left_eq box28022_4_gram6_right_eq box28022_4_gram7_checked box28022_4_gram8_checked

def box28022_4_gram0 : Tree 12 := .split 11 0x6340712054a3a153a053a04386916391609121608640 3 11 (-111770001300544) box28022_4_gram1 box28022_4_gram6
private theorem box28022_4_gram0_checked : box28022_4_gram0.checkToFrom row28022Orientation.signs (fun _ => false) box28022_4_start = true :=
  Tree.checkToFrom_split_eq box28022_4_gram0_run box28022_4_gram0_left_eq box28022_4_gram0_right_eq box28022_4_gram1_checked box28022_4_gram6_checked

def box28022_4 : CoherenceTree 12 := .box box28022_4_gram0

theorem box28022_4_checked : box28022_4.withAngles row28022Pattern row28022Orientation.signs row28022Cuts
    (fun _ _ => false) (205265626766245, 205635062673177) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row28022Pattern) (s := row28022Orientation.signs) (cuts := row28022Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 205635062673177)) (t := box28022_4_gram0)
    box28022_4_start_eq box28022_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
