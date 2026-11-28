module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part126.Row28022Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part126.Row28022Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 28022 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box28022_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row28022Pattern row28022Cuts (204526754952379, 204896190859312)))).map Grid.toRows)
private def box28022_2_start : Option (Grid 12) := box28022_2_startRows.map Grid.ofRows
private theorem box28022_2_start_eq : (some (angleStart row28022Pattern row28022Cuts (204526754952379, 204896190859312))) = box28022_2_start := by decide +kernel

private def box28022_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_2_start.bind (run row28022Orientation.signs 13 0xa640634060929261216054a3a153a04360928691609192618640))).map Grid.toRows)
private def box28022_2_gram0_run0 : Option (Grid 12) := box28022_2_gram0_run0Rows.map Grid.ofRows
private theorem box28022_2_gram0_run0_eq : (box28022_2_start.bind (run row28022Orientation.signs 13 0xa640634060929261216054a3a153a04360928691609192618640)) = box28022_2_gram0_run0 := by decide +kernel

private theorem box28022_2_gram0_run : box28022_2_start.bind (run row28022Orientation.signs 13 0xa640634060929261216054a3a153a04360928691609192618640) = box28022_2_gram0_run0 :=
  box28022_2_gram0_run0_eq

private def box28022_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_2_gram0_run0 0 0 3 11 (-110324860391599) false).map Grid.toRows)
private def box28022_2_gram0_left : Option (Grid 12) := box28022_2_gram0_leftRows.map Grid.ofRows
private theorem box28022_2_gram0_left_eq : splitChild? row28022Orientation.signs box28022_2_gram0_run0 0 0 3 11 (-110324860391599) false = box28022_2_gram0_left := by decide +kernel

private def box28022_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_2_gram0_run0 0 0 3 11 (-110324860391599) true).map Grid.toRows)
private def box28022_2_gram0_right : Option (Grid 12) := box28022_2_gram0_rightRows.map Grid.ofRows
private theorem box28022_2_gram0_right_eq : splitChild? row28022Orientation.signs box28022_2_gram0_run0 0 0 3 11 (-110324860391599) true = box28022_2_gram0_right := by decide +kernel

private def box28022_2_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_2_gram0_left.bind (run row28022Orientation.signs 1 0xb493))).map Grid.toRows)
private def box28022_2_gram1_run0 : Option (Grid 12) := box28022_2_gram1_run0Rows.map Grid.ofRows
private theorem box28022_2_gram1_run0_eq : (box28022_2_gram0_left.bind (run row28022Orientation.signs 1 0xb493)) = box28022_2_gram1_run0 := by decide +kernel

private theorem box28022_2_gram1_run : box28022_2_gram0_left.bind (run row28022Orientation.signs 1 0xb493) = box28022_2_gram1_run0 :=
  box28022_2_gram1_run0_eq

private def box28022_2_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_2_gram1_run0 0 0 1 11 (79295128895735) false).map Grid.toRows)
private def box28022_2_gram1_left : Option (Grid 12) := box28022_2_gram1_leftRows.map Grid.ofRows
private theorem box28022_2_gram1_left_eq : splitChild? row28022Orientation.signs box28022_2_gram1_run0 0 0 1 11 (79295128895735) false = box28022_2_gram1_left := by decide +kernel

private def box28022_2_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_2_gram1_run0 0 0 1 11 (79295128895735) true).map Grid.toRows)
private def box28022_2_gram1_right : Option (Grid 12) := box28022_2_gram1_rightRows.map Grid.ofRows
private theorem box28022_2_gram1_right_eq : splitChild? row28022Orientation.signs box28022_2_gram1_run0 0 0 1 11 (79295128895735) true = box28022_2_gram1_right := by decide +kernel

private def box28022_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_2_gram1_left.bind (run row28022Orientation.signs 17 0x9861862121909260823080b96184b0849084608484938193918398b186b1b691b091))).map Grid.toRows)
private def box28022_2_gram2_run0 : Option (Grid 12) := box28022_2_gram2_run0Rows.map Grid.ofRows
private theorem box28022_2_gram2_run0_eq : (box28022_2_gram1_left.bind (run row28022Orientation.signs 17 0x9861862121909260823080b96184b0849084608484938193918398b186b1b691b091)) = box28022_2_gram2_run0 := by decide +kernel

private theorem box28022_2_gram2_run : box28022_2_gram1_left.bind (run row28022Orientation.signs 17 0x9861862121909260823080b96184b0849084608484938193918398b186b1b691b091) = box28022_2_gram2_run0 :=
  box28022_2_gram2_run0_eq

def box28022_2_gram2 : Tree 12 := .close 17 0x9861862121909260823080b96184b0849084608484938193918398b186b1b691b091
private theorem box28022_2_gram2_checked : box28022_2_gram2.checkToFrom row28022Orientation.signs (fun _ => false) box28022_2_gram1_left = true :=
  Tree.checkToFrom_close_eq box28022_2_gram2_run (by decide +kernel)

private def box28022_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_2_gram1_right.bind (run row28022Orientation.signs 11 0x509195b1b195b04395b1b490b195b04395b1b195b051))).map Grid.toRows)
private def box28022_2_gram3_run0 : Option (Grid 12) := box28022_2_gram3_run0Rows.map Grid.ofRows
private theorem box28022_2_gram3_run0_eq : (box28022_2_gram1_right.bind (run row28022Orientation.signs 11 0x509195b1b195b04395b1b490b195b04395b1b195b051)) = box28022_2_gram3_run0 := by decide +kernel

private theorem box28022_2_gram3_run : box28022_2_gram1_right.bind (run row28022Orientation.signs 11 0x509195b1b195b04395b1b490b195b04395b1b195b051) = box28022_2_gram3_run0 :=
  box28022_2_gram3_run0_eq

private def box28022_2_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_2_gram3_run0 0 0 3 11 (-145100690622437) false).map Grid.toRows)
private def box28022_2_gram3_left : Option (Grid 12) := box28022_2_gram3_leftRows.map Grid.ofRows
private theorem box28022_2_gram3_left_eq : splitChild? row28022Orientation.signs box28022_2_gram3_run0 0 0 3 11 (-145100690622437) false = box28022_2_gram3_left := by decide +kernel

private def box28022_2_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_2_gram3_run0 0 0 3 11 (-145100690622437) true).map Grid.toRows)
private def box28022_2_gram3_right : Option (Grid 12) := box28022_2_gram3_rightRows.map Grid.ofRows
private theorem box28022_2_gram3_right_eq : splitChild? row28022Orientation.signs box28022_2_gram3_run0 0 0 3 11 (-145100690622437) true = box28022_2_gram3_right := by decide +kernel

private def box28022_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_2_gram3_left.bind (run row28022Orientation.signs 1 0xb031))).map Grid.toRows)
private def box28022_2_gram4_run0 : Option (Grid 12) := box28022_2_gram4_run0Rows.map Grid.ofRows
private theorem box28022_2_gram4_run0_eq : (box28022_2_gram3_left.bind (run row28022Orientation.signs 1 0xb031)) = box28022_2_gram4_run0 := by decide +kernel

private theorem box28022_2_gram4_run : box28022_2_gram3_left.bind (run row28022Orientation.signs 1 0xb031) = box28022_2_gram4_run0 :=
  box28022_2_gram4_run0_eq

def box28022_2_gram4 : Tree 12 := .close 1 0xb031
private theorem box28022_2_gram4_checked : box28022_2_gram4.checkToFrom row28022Orientation.signs (fun _ => false) box28022_2_gram3_left = true :=
  Tree.checkToFrom_close_eq box28022_2_gram4_run (by decide +kernel)

private def box28022_2_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_2_gram3_right.bind (run row28022Orientation.signs 32 0x921021a9a287a964a8939483a6539143659182916381926195b02190a940a64094306184a9648493819391839083a053b04386915091948195b098b3b493b083b043b490))).map Grid.toRows)
private def box28022_2_gram5_run0 : Option (Grid 12) := box28022_2_gram5_run0Rows.map Grid.ofRows
private theorem box28022_2_gram5_run0_eq : (box28022_2_gram3_right.bind (run row28022Orientation.signs 32 0x921021a9a287a964a8939483a6539143659182916381926195b02190a940a64094306184a9648493819391839083a053b04386915091948195b098b3b493b083b043b490)) = box28022_2_gram5_run0 := by decide +kernel

private def box28022_2_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_2_gram5_run0.bind (run row28022Orientation.signs 2 0x921021a9))).map Grid.toRows)
private def box28022_2_gram5_run32 : Option (Grid 12) := box28022_2_gram5_run32Rows.map Grid.ofRows
private theorem box28022_2_gram5_run32_eq : (box28022_2_gram5_run0.bind (run row28022Orientation.signs 2 0x921021a9)) = box28022_2_gram5_run32 := by decide +kernel

private theorem box28022_2_gram5_run : box28022_2_gram3_right.bind (run row28022Orientation.signs 34 0x921021a9a287a964a8939483a6539143659182916381926195b02190a940a64094306184a9648493819391839083a053b04386915091948195b098b3b493b083b043b490) = box28022_2_gram5_run32 :=
  run_from_eq row28022Orientation.signs 32 2 0x921021a9a287a964a8939483a6539143659182916381926195b02190a940a64094306184a9648493819391839083a053b04386915091948195b098b3b493b083b043b490 box28022_2_gram5_run0_eq (box28022_2_gram5_run32_eq)

def box28022_2_gram5 : Tree 12 := .close 34 0x921021a9a287a964a8939483a6539143659182916381926195b02190a940a64094306184a9648493819391839083a053b04386915091948195b098b3b493b083b043b490
private theorem box28022_2_gram5_checked : box28022_2_gram5.checkToFrom row28022Orientation.signs (fun _ => false) box28022_2_gram3_right = true :=
  Tree.checkToFrom_close_eq box28022_2_gram5_run (by decide +kernel)

def box28022_2_gram3 : Tree 12 := .split 11 0x509195b1b195b04395b1b490b195b04395b1b195b051 3 11 (-145100690622437) box28022_2_gram4 box28022_2_gram5
private theorem box28022_2_gram3_checked : box28022_2_gram3.checkToFrom row28022Orientation.signs (fun _ => false) box28022_2_gram1_right = true :=
  Tree.checkToFrom_split_eq box28022_2_gram3_run box28022_2_gram3_left_eq box28022_2_gram3_right_eq box28022_2_gram4_checked box28022_2_gram5_checked

def box28022_2_gram1 : Tree 12 := .split 1 0xb493 1 11 (79295128895735) box28022_2_gram2 box28022_2_gram3
private theorem box28022_2_gram1_checked : box28022_2_gram1.checkToFrom row28022Orientation.signs (fun _ => false) box28022_2_gram0_left = true :=
  Tree.checkToFrom_split_eq box28022_2_gram1_run box28022_2_gram1_left_eq box28022_2_gram1_right_eq box28022_2_gram2_checked box28022_2_gram3_checked

private theorem box28022_2_gram6_run : box28022_2_gram0_right.bind (run row28022Orientation.signs 0 0x0) = box28022_2_gram0_right :=
  run_from_zero row28022Orientation.signs 0 box28022_2_gram0_right

private def box28022_2_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_2_gram0_right 0 0 1 11 (79295128895735) false).map Grid.toRows)
private def box28022_2_gram6_left : Option (Grid 12) := box28022_2_gram6_leftRows.map Grid.ofRows
private theorem box28022_2_gram6_left_eq : splitChild? row28022Orientation.signs box28022_2_gram0_right 0 0 1 11 (79295128895735) false = box28022_2_gram6_left := by decide +kernel

private def box28022_2_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_2_gram0_right 0 0 1 11 (79295128895735) true).map Grid.toRows)
private def box28022_2_gram6_right : Option (Grid 12) := box28022_2_gram6_rightRows.map Grid.ofRows
private theorem box28022_2_gram6_right_eq : splitChild? row28022Orientation.signs box28022_2_gram0_right 0 0 1 11 (79295128895735) true = box28022_2_gram6_right := by decide +kernel

private def box28022_2_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_2_gram6_left.bind (run row28022Orientation.signs 2 0xb98398b1))).map Grid.toRows)
private def box28022_2_gram7_run0 : Option (Grid 12) := box28022_2_gram7_run0Rows.map Grid.ofRows
private theorem box28022_2_gram7_run0_eq : (box28022_2_gram6_left.bind (run row28022Orientation.signs 2 0xb98398b1)) = box28022_2_gram7_run0 := by decide +kernel

private theorem box28022_2_gram7_run : box28022_2_gram6_left.bind (run row28022Orientation.signs 2 0xb98398b1) = box28022_2_gram7_run0 :=
  box28022_2_gram7_run0_eq

def box28022_2_gram7 : Tree 12 := .close 2 0xb98398b1
private theorem box28022_2_gram7_checked : box28022_2_gram7.checkToFrom row28022Orientation.signs (fun _ => false) box28022_2_gram6_left = true :=
  Tree.checkToFrom_close_eq box28022_2_gram7_run (by decide +kernel)

private def box28022_2_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_2_gram6_right.bind (run row28022Orientation.signs 12 0x95b1b0915091b451b19595b1b691b19595b1b19595b1b195))).map Grid.toRows)
private def box28022_2_gram8_run0 : Option (Grid 12) := box28022_2_gram8_run0Rows.map Grid.ofRows
private theorem box28022_2_gram8_run0_eq : (box28022_2_gram6_right.bind (run row28022Orientation.signs 12 0x95b1b0915091b451b19595b1b691b19595b1b19595b1b195)) = box28022_2_gram8_run0 := by decide +kernel

private theorem box28022_2_gram8_run : box28022_2_gram6_right.bind (run row28022Orientation.signs 12 0x95b1b0915091b451b19595b1b691b19595b1b19595b1b195) = box28022_2_gram8_run0 :=
  box28022_2_gram8_run0_eq

private def box28022_2_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_2_gram8_run0 0 0 3 11 (-63039195157743) false).map Grid.toRows)
private def box28022_2_gram8_left : Option (Grid 12) := box28022_2_gram8_leftRows.map Grid.ofRows
private theorem box28022_2_gram8_left_eq : splitChild? row28022Orientation.signs box28022_2_gram8_run0 0 0 3 11 (-63039195157743) false = box28022_2_gram8_left := by decide +kernel

private def box28022_2_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_2_gram8_run0 0 0 3 11 (-63039195157743) true).map Grid.toRows)
private def box28022_2_gram8_right : Option (Grid 12) := box28022_2_gram8_rightRows.map Grid.ofRows
private theorem box28022_2_gram8_right_eq : splitChild? row28022Orientation.signs box28022_2_gram8_run0 0 0 3 11 (-63039195157743) true = box28022_2_gram8_right := by decide +kernel

private def box28022_2_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_2_gram8_left.bind (run row28022Orientation.signs 3 0x98b3b493b083))).map Grid.toRows)
private def box28022_2_gram9_run0 : Option (Grid 12) := box28022_2_gram9_run0Rows.map Grid.ofRows
private theorem box28022_2_gram9_run0_eq : (box28022_2_gram8_left.bind (run row28022Orientation.signs 3 0x98b3b493b083)) = box28022_2_gram9_run0 := by decide +kernel

private theorem box28022_2_gram9_run : box28022_2_gram8_left.bind (run row28022Orientation.signs 3 0x98b3b493b083) = box28022_2_gram9_run0 :=
  box28022_2_gram9_run0_eq

private def box28022_2_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_2_gram9_run0 0 0 1 11 (107985575277631) false).map Grid.toRows)
private def box28022_2_gram9_left : Option (Grid 12) := box28022_2_gram9_leftRows.map Grid.ofRows
private theorem box28022_2_gram9_left_eq : splitChild? row28022Orientation.signs box28022_2_gram9_run0 0 0 1 11 (107985575277631) false = box28022_2_gram9_left := by decide +kernel

private def box28022_2_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_2_gram9_run0 0 0 1 11 (107985575277631) true).map Grid.toRows)
private def box28022_2_gram9_right : Option (Grid 12) := box28022_2_gram9_rightRows.map Grid.ofRows
private theorem box28022_2_gram9_right_eq : splitChild? row28022Orientation.signs box28022_2_gram9_run0 0 0 1 11 (107985575277631) true = box28022_2_gram9_right := by decide +kernel

private def box28022_2_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_2_gram9_left.bind (run row28022Orientation.signs 32 0x21a9a287a8b5a1b5ba64a9649483a65365b165918291b4819261854195b094b054b06590b49021909260a640943063b963b460b484939083b04398b150b1b691b091b481b451))).map Grid.toRows)
private def box28022_2_gram10_run0 : Option (Grid 12) := box28022_2_gram10_run0Rows.map Grid.ofRows
private theorem box28022_2_gram10_run0_eq : (box28022_2_gram9_left.bind (run row28022Orientation.signs 32 0x21a9a287a8b5a1b5ba64a9649483a65365b165918291b4819261854195b094b054b06590b49021909260a640943063b963b460b484939083b04398b150b1b691b091b481b451)) = box28022_2_gram10_run0 := by decide +kernel

private def box28022_2_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_2_gram10_run0.bind (run row28022Orientation.signs 3 0x21a9a287a8b5))).map Grid.toRows)
private def box28022_2_gram10_run32 : Option (Grid 12) := box28022_2_gram10_run32Rows.map Grid.ofRows
private theorem box28022_2_gram10_run32_eq : (box28022_2_gram10_run0.bind (run row28022Orientation.signs 3 0x21a9a287a8b5)) = box28022_2_gram10_run32 := by decide +kernel

private theorem box28022_2_gram10_run : box28022_2_gram9_left.bind (run row28022Orientation.signs 35 0x21a9a287a8b5a1b5ba64a9649483a65365b165918291b4819261854195b094b054b06590b49021909260a640943063b963b460b484939083b04398b150b1b691b091b481b451) = box28022_2_gram10_run32 :=
  run_from_eq row28022Orientation.signs 32 3 0x21a9a287a8b5a1b5ba64a9649483a65365b165918291b4819261854195b094b054b06590b49021909260a640943063b963b460b484939083b04398b150b1b691b091b481b451 box28022_2_gram10_run0_eq (box28022_2_gram10_run32_eq)

def box28022_2_gram10 : Tree 12 := .close 35 0x21a9a287a8b5a1b5ba64a9649483a65365b165918291b4819261854195b094b054b06590b49021909260a640943063b963b460b484939083b04398b150b1b691b091b481b451
private theorem box28022_2_gram10_checked : box28022_2_gram10.checkToFrom row28022Orientation.signs (fun _ => false) box28022_2_gram9_left = true :=
  Tree.checkToFrom_close_eq box28022_2_gram10_run (by decide +kernel)

private def box28022_2_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_2_gram9_right.bind (run row28022Orientation.signs 32 0x612021a9a287a1b560b4ba64a964a864a953a653b691659182919261a951b4512160a6406340b19560b4b49384935493a05395b1b69186916391b0916091b4519831943154b091b5b19595b150b1b451b051))).map Grid.toRows)
private def box28022_2_gram11_run0 : Option (Grid 12) := box28022_2_gram11_run0Rows.map Grid.ofRows
private theorem box28022_2_gram11_run0_eq : (box28022_2_gram9_right.bind (run row28022Orientation.signs 32 0x612021a9a287a1b560b4ba64a964a864a953a653b691659182919261a951b4512160a6406340b19560b4b49384935493a05395b1b69186916391b0916091b4519831943154b091b5b19595b150b1b451b051)) = box28022_2_gram11_run0 := by decide +kernel

private def box28022_2_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_2_gram11_run0.bind (run row28022Orientation.signs 9 0x612021a9a287a1b560b4ba64a964a864a953))).map Grid.toRows)
private def box28022_2_gram11_run32 : Option (Grid 12) := box28022_2_gram11_run32Rows.map Grid.ofRows
private theorem box28022_2_gram11_run32_eq : (box28022_2_gram11_run0.bind (run row28022Orientation.signs 9 0x612021a9a287a1b560b4ba64a964a864a953)) = box28022_2_gram11_run32 := by decide +kernel

private theorem box28022_2_gram11_run : box28022_2_gram9_right.bind (run row28022Orientation.signs 41 0x612021a9a287a1b560b4ba64a964a864a953a653b691659182919261a951b4512160a6406340b19560b4b49384935493a05395b1b69186916391b0916091b4519831943154b091b5b19595b150b1b451b051) = box28022_2_gram11_run32 :=
  run_from_eq row28022Orientation.signs 32 9 0x612021a9a287a1b560b4ba64a964a864a953a653b691659182919261a951b4512160a6406340b19560b4b49384935493a05395b1b69186916391b0916091b4519831943154b091b5b19595b150b1b451b051 box28022_2_gram11_run0_eq (box28022_2_gram11_run32_eq)

def box28022_2_gram11 : Tree 12 := .close 41 0x612021a9a287a1b560b4ba64a964a864a953a653b691659182919261a951b4512160a6406340b19560b4b49384935493a05395b1b69186916391b0916091b4519831943154b091b5b19595b150b1b451b051
private theorem box28022_2_gram11_checked : box28022_2_gram11.checkToFrom row28022Orientation.signs (fun _ => false) box28022_2_gram9_right = true :=
  Tree.checkToFrom_close_eq box28022_2_gram11_run (by decide +kernel)

def box28022_2_gram9 : Tree 12 := .split 3 0x98b3b493b083 1 11 (107985575277631) box28022_2_gram10 box28022_2_gram11
private theorem box28022_2_gram9_checked : box28022_2_gram9.checkToFrom row28022Orientation.signs (fun _ => false) box28022_2_gram8_left = true :=
  Tree.checkToFrom_split_eq box28022_2_gram9_run box28022_2_gram9_left_eq box28022_2_gram9_right_eq box28022_2_gram10_checked box28022_2_gram11_checked

private def box28022_2_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_2_gram8_right.bind (run row28022Orientation.signs 28 0x543154a053b995b8a087a864a8b398b3a6b385b380b350b3b05386918541b041504154a085b963b9b398a0b4b6a498b3a6b3b093b483ba53))).map Grid.toRows)
private def box28022_2_gram12_run0 : Option (Grid 12) := box28022_2_gram12_run0Rows.map Grid.ofRows
private theorem box28022_2_gram12_run0_eq : (box28022_2_gram8_right.bind (run row28022Orientation.signs 28 0x543154a053b995b8a087a864a8b398b3a6b385b380b350b3b05386918541b041504154a085b963b9b398a0b4b6a498b3a6b3b093b483ba53)) = box28022_2_gram12_run0 := by decide +kernel

private theorem box28022_2_gram12_run : box28022_2_gram8_right.bind (run row28022Orientation.signs 28 0x543154a053b995b8a087a864a8b398b3a6b385b380b350b3b05386918541b041504154a085b963b9b398a0b4b6a498b3a6b3b093b483ba53) = box28022_2_gram12_run0 :=
  box28022_2_gram12_run0_eq

def box28022_2_gram12 : Tree 12 := .close 28 0x543154a053b995b8a087a864a8b398b3a6b385b380b350b3b05386918541b041504154a085b963b9b398a0b4b6a498b3a6b3b093b483ba53
private theorem box28022_2_gram12_checked : box28022_2_gram12.checkToFrom row28022Orientation.signs (fun _ => false) box28022_2_gram8_right = true :=
  Tree.checkToFrom_close_eq box28022_2_gram12_run (by decide +kernel)

def box28022_2_gram8 : Tree 12 := .split 12 0x95b1b0915091b451b19595b1b691b19595b1b19595b1b195 3 11 (-63039195157743) box28022_2_gram9 box28022_2_gram12
private theorem box28022_2_gram8_checked : box28022_2_gram8.checkToFrom row28022Orientation.signs (fun _ => false) box28022_2_gram6_right = true :=
  Tree.checkToFrom_split_eq box28022_2_gram8_run box28022_2_gram8_left_eq box28022_2_gram8_right_eq box28022_2_gram9_checked box28022_2_gram12_checked

def box28022_2_gram6 : Tree 12 := .split 0 0x0 1 11 (79295128895735) box28022_2_gram7 box28022_2_gram8
private theorem box28022_2_gram6_checked : box28022_2_gram6.checkToFrom row28022Orientation.signs (fun _ => false) box28022_2_gram0_right = true :=
  Tree.checkToFrom_split_eq box28022_2_gram6_run box28022_2_gram6_left_eq box28022_2_gram6_right_eq box28022_2_gram7_checked box28022_2_gram8_checked

def box28022_2_gram0 : Tree 12 := .split 13 0xa640634060929261216054a3a153a04360928691609192618640 3 11 (-110324860391599) box28022_2_gram1 box28022_2_gram6
private theorem box28022_2_gram0_checked : box28022_2_gram0.checkToFrom row28022Orientation.signs (fun _ => false) box28022_2_start = true :=
  Tree.checkToFrom_split_eq box28022_2_gram0_run box28022_2_gram0_left_eq box28022_2_gram0_right_eq box28022_2_gram1_checked box28022_2_gram6_checked

def box28022_2 : CoherenceTree 12 := .box box28022_2_gram0

theorem box28022_2_checked : box28022_2.withAngles row28022Pattern row28022Orientation.signs row28022Cuts
    (fun _ _ => false) (204526754952379, 204896190859312) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row28022Pattern) (s := row28022Orientation.signs) (cuts := row28022Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 204896190859312)) (t := box28022_2_gram0)
    box28022_2_start_eq box28022_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
