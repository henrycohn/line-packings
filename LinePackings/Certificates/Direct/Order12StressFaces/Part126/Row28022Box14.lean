module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part126.Row28022Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part126.Row28022Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 28022 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box28022_14_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row28022Pattern row28022Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
private def box28022_14_start : Option (Grid 12) := box28022_14_startRows.map Grid.ofRows
private theorem box28022_14_start_eq : (some (angleStart row28022Pattern row28022Cuts (208959985835573, 209329421742506))) = box28022_14_start := by decide +kernel

private def box28022_14_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_14_start.bind (run row28022Orientation.signs 7 0xa953a153a053a043869186406340))).map Grid.toRows)
private def box28022_14_gram0_run0 : Option (Grid 12) := box28022_14_gram0_run0Rows.map Grid.ofRows
private theorem box28022_14_gram0_run0_eq : (box28022_14_start.bind (run row28022Orientation.signs 7 0xa953a153a053a043869186406340)) = box28022_14_gram0_run0 := by decide +kernel

private theorem box28022_14_gram0_run : box28022_14_start.bind (run row28022Orientation.signs 7 0xa953a153a053a043869186406340) = box28022_14_gram0_run0 :=
  box28022_14_gram0_run0_eq

private def box28022_14_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_14_gram0_run0 0 0 3 11 (-119053892000608) false).map Grid.toRows)
private def box28022_14_gram0_left : Option (Grid 12) := box28022_14_gram0_leftRows.map Grid.ofRows
private theorem box28022_14_gram0_left_eq : splitChild? row28022Orientation.signs box28022_14_gram0_run0 0 0 3 11 (-119053892000608) false = box28022_14_gram0_left := by decide +kernel

private def box28022_14_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_14_gram0_run0 0 0 3 11 (-119053892000608) true).map Grid.toRows)
private def box28022_14_gram0_right : Option (Grid 12) := box28022_14_gram0_rightRows.map Grid.ofRows
private theorem box28022_14_gram0_right_eq : splitChild? row28022Orientation.signs box28022_14_gram0_run0 0 0 3 11 (-119053892000608) true = box28022_14_gram0_right := by decide +kernel

private def box28022_14_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_14_gram0_left.bind (run row28022Orientation.signs 1 0xb493))).map Grid.toRows)
private def box28022_14_gram1_run0 : Option (Grid 12) := box28022_14_gram1_run0Rows.map Grid.ofRows
private theorem box28022_14_gram1_run0_eq : (box28022_14_gram0_left.bind (run row28022Orientation.signs 1 0xb493)) = box28022_14_gram1_run0 := by decide +kernel

private theorem box28022_14_gram1_run : box28022_14_gram0_left.bind (run row28022Orientation.signs 1 0xb493) = box28022_14_gram1_run0 :=
  box28022_14_gram1_run0_eq

private def box28022_14_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_14_gram1_run0 0 0 1 11 (78627560752732) false).map Grid.toRows)
private def box28022_14_gram1_left : Option (Grid 12) := box28022_14_gram1_leftRows.map Grid.ofRows
private theorem box28022_14_gram1_left_eq : splitChild? row28022Orientation.signs box28022_14_gram1_run0 0 0 1 11 (78627560752732) false = box28022_14_gram1_left := by decide +kernel

private def box28022_14_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_14_gram1_run0 0 0 1 11 (78627560752732) true).map Grid.toRows)
private def box28022_14_gram1_right : Option (Grid 12) := box28022_14_gram1_rightRows.map Grid.ofRows
private theorem box28022_14_gram1_right_eq : splitChild? row28022Orientation.signs box28022_14_gram1_run0 0 0 1 11 (78627560752732) true = box28022_14_gram1_right := by decide +kernel

private def box28022_14_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_14_gram1_left.bind (run row28022Orientation.signs 32 0x21a9a287a1b5b184a964a642a29182919261a84142b0b4902190ba20a287a893a1928291b091b281b26192618261b1902190a2876184b084a964a89381939143869192618261b490b29021909260a940a64060b46184b08481938093948391838043b69186916091b481b49094306184b084849381939183908398b186b1b691b091))).map Grid.toRows)
private def box28022_14_gram2_run0 : Option (Grid 12) := box28022_14_gram2_run0Rows.map Grid.ofRows
private theorem box28022_14_gram2_run0_eq : (box28022_14_gram1_left.bind (run row28022Orientation.signs 32 0x21a9a287a1b5b184a964a642a29182919261a84142b0b4902190ba20a287a893a1928291b091b281b26192618261b1902190a2876184b084a964a89381939143869192618261b490b29021909260a940a64060b46184b08481938093948391838043b69186916091b481b49094306184b084849381939183908398b186b1b691b091)) = box28022_14_gram2_run0 := by decide +kernel

private def box28022_14_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_14_gram2_run0.bind (run row28022Orientation.signs 32 0x21a9a287a1b5b184a964a642a29182919261a84142b0b4902190ba20a287a893a1928291b091b281b26192618261b1902190a2876184b084a964a893819391438691))).map Grid.toRows)
private def box28022_14_gram2_run32 : Option (Grid 12) := box28022_14_gram2_run32Rows.map Grid.ofRows
private theorem box28022_14_gram2_run32_eq : (box28022_14_gram2_run0.bind (run row28022Orientation.signs 32 0x21a9a287a1b5b184a964a642a29182919261a84142b0b4902190ba20a287a893a1928291b091b281b26192618261b1902190a2876184b084a964a893819391438691)) = box28022_14_gram2_run32 := by decide +kernel

private def box28022_14_gram2_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_14_gram2_run32.bind (run row28022Orientation.signs 1 0x21a9))).map Grid.toRows)
private def box28022_14_gram2_run64 : Option (Grid 12) := box28022_14_gram2_run64Rows.map Grid.ofRows
private theorem box28022_14_gram2_run64_eq : (box28022_14_gram2_run32.bind (run row28022Orientation.signs 1 0x21a9)) = box28022_14_gram2_run64 := by decide +kernel

private theorem box28022_14_gram2_run : box28022_14_gram1_left.bind (run row28022Orientation.signs 65 0x21a9a287a1b5b184a964a642a29182919261a84142b0b4902190ba20a287a893a1928291b091b281b26192618261b1902190a2876184b084a964a89381939143869192618261b490b29021909260a940a64060b46184b08481938093948391838043b69186916091b481b49094306184b084849381939183908398b186b1b691b091) = box28022_14_gram2_run64 :=
  run_from_eq row28022Orientation.signs 32 33 0x21a9a287a1b5b184a964a642a29182919261a84142b0b4902190ba20a287a893a1928291b091b281b26192618261b1902190a2876184b084a964a89381939143869192618261b490b29021909260a940a64060b46184b08481938093948391838043b69186916091b481b49094306184b084849381939183908398b186b1b691b091 box28022_14_gram2_run0_eq (run_from_eq row28022Orientation.signs 32 1 0x21a9a287a1b5b184a964a642a29182919261a84142b0b4902190ba20a287a893a1928291b091b281b26192618261b1902190a2876184b084a964a893819391438691 box28022_14_gram2_run32_eq (box28022_14_gram2_run64_eq))

def box28022_14_gram2 : Tree 12 := .close 65 0x21a9a287a1b5b184a964a642a29182919261a84142b0b4902190ba20a287a893a1928291b091b281b26192618261b1902190a2876184b084a964a89381939143869192618261b490b29021909260a940a64060b46184b08481938093948391838043b69186916091b481b49094306184b084849381939183908398b186b1b691b091
private theorem box28022_14_gram2_checked : box28022_14_gram2.checkToFrom row28022Orientation.signs (fun _ => false) box28022_14_gram1_left = true :=
  Tree.checkToFrom_close_eq box28022_14_gram2_run (by decide +kernel)

private theorem box28022_14_gram3_run : box28022_14_gram1_right.bind (run row28022Orientation.signs 0 0x0) = box28022_14_gram1_right :=
  run_from_zero row28022Orientation.signs 0 box28022_14_gram1_right

private def box28022_14_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_14_gram1_right 0 0 3 11 (-149235918379934) false).map Grid.toRows)
private def box28022_14_gram3_left : Option (Grid 12) := box28022_14_gram3_leftRows.map Grid.ofRows
private theorem box28022_14_gram3_left_eq : splitChild? row28022Orientation.signs box28022_14_gram1_right 0 0 3 11 (-149235918379934) false = box28022_14_gram3_left := by decide +kernel

private def box28022_14_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_14_gram1_right 0 0 3 11 (-149235918379934) true).map Grid.toRows)
private def box28022_14_gram3_right : Option (Grid 12) := box28022_14_gram3_rightRows.map Grid.ofRows
private theorem box28022_14_gram3_right_eq : splitChild? row28022Orientation.signs box28022_14_gram1_right 0 0 3 11 (-149235918379934) true = box28022_14_gram3_right := by decide +kernel

private def box28022_14_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_14_gram3_left.bind (run row28022Orientation.signs 1 0xb031))).map Grid.toRows)
private def box28022_14_gram4_run0 : Option (Grid 12) := box28022_14_gram4_run0Rows.map Grid.ofRows
private theorem box28022_14_gram4_run0_eq : (box28022_14_gram3_left.bind (run row28022Orientation.signs 1 0xb031)) = box28022_14_gram4_run0 := by decide +kernel

private theorem box28022_14_gram4_run : box28022_14_gram3_left.bind (run row28022Orientation.signs 1 0xb031) = box28022_14_gram4_run0 :=
  box28022_14_gram4_run0_eq

def box28022_14_gram4 : Tree 12 := .close 1 0xb031
private theorem box28022_14_gram4_checked : box28022_14_gram4.checkToFrom row28022Orientation.signs (fun _ => false) box28022_14_gram3_left = true :=
  Tree.checkToFrom_close_eq box28022_14_gram4_run (by decide +kernel)

private def box28022_14_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_14_gram3_right.bind (run row28022Orientation.signs 13 0x61848193914386916394948391438043943084938193908398b3))).map Grid.toRows)
private def box28022_14_gram5_run0 : Option (Grid 12) := box28022_14_gram5_run0Rows.map Grid.ofRows
private theorem box28022_14_gram5_run0_eq : (box28022_14_gram3_right.bind (run row28022Orientation.signs 13 0x61848193914386916394948391438043943084938193908398b3)) = box28022_14_gram5_run0 := by decide +kernel

private theorem box28022_14_gram5_run : box28022_14_gram3_right.bind (run row28022Orientation.signs 13 0x61848193914386916394948391438043943084938193908398b3) = box28022_14_gram5_run0 :=
  box28022_14_gram5_run0_eq

private def box28022_14_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_14_gram5_run0 0 0 1 11 (98546427125571) false).map Grid.toRows)
private def box28022_14_gram5_left : Option (Grid 12) := box28022_14_gram5_leftRows.map Grid.ofRows
private theorem box28022_14_gram5_left_eq : splitChild? row28022Orientation.signs box28022_14_gram5_run0 0 0 1 11 (98546427125571) false = box28022_14_gram5_left := by decide +kernel

private def box28022_14_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_14_gram5_run0 0 0 1 11 (98546427125571) true).map Grid.toRows)
private def box28022_14_gram5_right : Option (Grid 12) := box28022_14_gram5_rightRows.map Grid.ofRows
private theorem box28022_14_gram5_right_eq : splitChild? row28022Orientation.signs box28022_14_gram5_run0 0 0 1 11 (98546427125571) true = box28022_14_gram5_right := by decide +kernel

private def box28022_14_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_14_gram5_left.bind (run row28022Orientation.signs 9 0xa65365a4a653541065b16591509195b1b691))).map Grid.toRows)
private def box28022_14_gram6_run0 : Option (Grid 12) := box28022_14_gram6_run0Rows.map Grid.ofRows
private theorem box28022_14_gram6_run0_eq : (box28022_14_gram5_left.bind (run row28022Orientation.signs 9 0xa65365a4a653541065b16591509195b1b691)) = box28022_14_gram6_run0 := by decide +kernel

private theorem box28022_14_gram6_run : box28022_14_gram5_left.bind (run row28022Orientation.signs 9 0xa65365a4a653541065b16591509195b1b691) = box28022_14_gram6_run0 :=
  box28022_14_gram6_run0_eq

private def box28022_14_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_14_gram6_run0 0 0 3 11 (-134144905190271) false).map Grid.toRows)
private def box28022_14_gram6_left : Option (Grid 12) := box28022_14_gram6_leftRows.map Grid.ofRows
private theorem box28022_14_gram6_left_eq : splitChild? row28022Orientation.signs box28022_14_gram6_run0 0 0 3 11 (-134144905190271) false = box28022_14_gram6_left := by decide +kernel

private def box28022_14_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_14_gram6_run0 0 0 3 11 (-134144905190271) true).map Grid.toRows)
private def box28022_14_gram6_right : Option (Grid 12) := box28022_14_gram6_rightRows.map Grid.ofRows
private theorem box28022_14_gram6_right_eq : splitChild? row28022Orientation.signs box28022_14_gram6_run0 0 0 3 11 (-134144905190271) true = box28022_14_gram6_right := by decide +kernel

private def box28022_14_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_14_gram6_left.bind (run row28022Orientation.signs 1 0xb031))).map Grid.toRows)
private def box28022_14_gram7_run0 : Option (Grid 12) := box28022_14_gram7_run0Rows.map Grid.ofRows
private theorem box28022_14_gram7_run0_eq : (box28022_14_gram6_left.bind (run row28022Orientation.signs 1 0xb031)) = box28022_14_gram7_run0 := by decide +kernel

private theorem box28022_14_gram7_run : box28022_14_gram6_left.bind (run row28022Orientation.signs 1 0xb031) = box28022_14_gram7_run0 :=
  box28022_14_gram7_run0_eq

def box28022_14_gram7 : Tree 12 := .close 1 0xb031
private theorem box28022_14_gram7_checked : box28022_14_gram7.checkToFrom row28022Orientation.signs (fun _ => false) box28022_14_gram6_left = true :=
  Tree.checkToFrom_close_eq box28022_14_gram7_run (by decide +kernel)

private def box28022_14_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_14_gram6_right.bind (run row28022Orientation.signs 32 0x9062609192a0a2876184a893a953a0628691a291a0916091926195b02160a287a1b56184ba93a893a1939183a953a65395b165b150b1b6918691639160915341823065a463946184a96484938193b0938093948391839083b04354b1869198b3b493b083))).map Grid.toRows)
private def box28022_14_gram8_run0 : Option (Grid 12) := box28022_14_gram8_run0Rows.map Grid.ofRows
private theorem box28022_14_gram8_run0_eq : (box28022_14_gram6_right.bind (run row28022Orientation.signs 32 0x9062609192a0a2876184a893a953a0628691a291a0916091926195b02160a287a1b56184ba93a893a1939183a953a65395b165b150b1b6918691639160915341823065a463946184a96484938193b0938093948391839083b04354b1869198b3b493b083)) = box28022_14_gram8_run0 := by decide +kernel

private def box28022_14_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_14_gram8_run0.bind (run row28022Orientation.signs 18 0x9062609192a0a2876184a893a953a0628691a291a0916091926195b02160a287a1b56184))).map Grid.toRows)
private def box28022_14_gram8_run32 : Option (Grid 12) := box28022_14_gram8_run32Rows.map Grid.ofRows
private theorem box28022_14_gram8_run32_eq : (box28022_14_gram8_run0.bind (run row28022Orientation.signs 18 0x9062609192a0a2876184a893a953a0628691a291a0916091926195b02160a287a1b56184)) = box28022_14_gram8_run32 := by decide +kernel

private theorem box28022_14_gram8_run : box28022_14_gram6_right.bind (run row28022Orientation.signs 50 0x9062609192a0a2876184a893a953a0628691a291a0916091926195b02160a287a1b56184ba93a893a1939183a953a65395b165b150b1b6918691639160915341823065a463946184a96484938193b0938093948391839083b04354b1869198b3b493b083) = box28022_14_gram8_run32 :=
  run_from_eq row28022Orientation.signs 32 18 0x9062609192a0a2876184a893a953a0628691a291a0916091926195b02160a287a1b56184ba93a893a1939183a953a65395b165b150b1b6918691639160915341823065a463946184a96484938193b0938093948391839083b04354b1869198b3b493b083 box28022_14_gram8_run0_eq (box28022_14_gram8_run32_eq)

def box28022_14_gram8 : Tree 12 := .close 50 0x9062609192a0a2876184a893a953a0628691a291a0916091926195b02160a287a1b56184ba93a893a1939183a953a65395b165b150b1b6918691639160915341823065a463946184a96484938193b0938093948391839083b04354b1869198b3b493b083
private theorem box28022_14_gram8_checked : box28022_14_gram8.checkToFrom row28022Orientation.signs (fun _ => false) box28022_14_gram6_right = true :=
  Tree.checkToFrom_close_eq box28022_14_gram8_run (by decide +kernel)

def box28022_14_gram6 : Tree 12 := .split 9 0xa65365a4a653541065b16591509195b1b691 3 11 (-134144905190271) box28022_14_gram7 box28022_14_gram8
private theorem box28022_14_gram6_checked : box28022_14_gram6.checkToFrom row28022Orientation.signs (fun _ => false) box28022_14_gram5_left = true :=
  Tree.checkToFrom_split_eq box28022_14_gram6_run box28022_14_gram6_left_eq box28022_14_gram6_right_eq box28022_14_gram7_checked box28022_14_gram8_checked

private def box28022_14_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_14_gram5_right.bind (run row28022Orientation.signs 1 0xb031))).map Grid.toRows)
private def box28022_14_gram9_run0 : Option (Grid 12) := box28022_14_gram9_run0Rows.map Grid.ofRows
private theorem box28022_14_gram9_run0_eq : (box28022_14_gram5_right.bind (run row28022Orientation.signs 1 0xb031)) = box28022_14_gram9_run0 := by decide +kernel

private theorem box28022_14_gram9_run : box28022_14_gram5_right.bind (run row28022Orientation.signs 1 0xb031) = box28022_14_gram9_run0 :=
  box28022_14_gram9_run0_eq

def box28022_14_gram9 : Tree 12 := .close 1 0xb031
private theorem box28022_14_gram9_checked : box28022_14_gram9.checkToFrom row28022Orientation.signs (fun _ => false) box28022_14_gram5_right = true :=
  Tree.checkToFrom_close_eq box28022_14_gram9_run (by decide +kernel)

def box28022_14_gram5 : Tree 12 := .split 13 0x61848193914386916394948391438043943084938193908398b3 1 11 (98546427125571) box28022_14_gram6 box28022_14_gram9
private theorem box28022_14_gram5_checked : box28022_14_gram5.checkToFrom row28022Orientation.signs (fun _ => false) box28022_14_gram3_right = true :=
  Tree.checkToFrom_split_eq box28022_14_gram5_run box28022_14_gram5_left_eq box28022_14_gram5_right_eq box28022_14_gram6_checked box28022_14_gram9_checked

def box28022_14_gram3 : Tree 12 := .split 0 0x0 3 11 (-149235918379934) box28022_14_gram4 box28022_14_gram5
private theorem box28022_14_gram3_checked : box28022_14_gram3.checkToFrom row28022Orientation.signs (fun _ => false) box28022_14_gram1_right = true :=
  Tree.checkToFrom_split_eq box28022_14_gram3_run box28022_14_gram3_left_eq box28022_14_gram3_right_eq box28022_14_gram4_checked box28022_14_gram5_checked

def box28022_14_gram1 : Tree 12 := .split 1 0xb493 1 11 (78627560752732) box28022_14_gram2 box28022_14_gram3
private theorem box28022_14_gram1_checked : box28022_14_gram1.checkToFrom row28022Orientation.signs (fun _ => false) box28022_14_gram0_left = true :=
  Tree.checkToFrom_split_eq box28022_14_gram1_run box28022_14_gram1_left_eq box28022_14_gram1_right_eq box28022_14_gram2_checked box28022_14_gram3_checked

private def box28022_14_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_14_gram0_right.bind (run row28022Orientation.signs 1 0xb493))).map Grid.toRows)
private def box28022_14_gram10_run0 : Option (Grid 12) := box28022_14_gram10_run0Rows.map Grid.ofRows
private theorem box28022_14_gram10_run0_eq : (box28022_14_gram0_right.bind (run row28022Orientation.signs 1 0xb493)) = box28022_14_gram10_run0 := by decide +kernel

private theorem box28022_14_gram10_run : box28022_14_gram0_right.bind (run row28022Orientation.signs 1 0xb493) = box28022_14_gram10_run0 :=
  box28022_14_gram10_run0_eq

private def box28022_14_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_14_gram10_run0 0 0 1 11 (86383492911157) false).map Grid.toRows)
private def box28022_14_gram10_left : Option (Grid 12) := box28022_14_gram10_leftRows.map Grid.ofRows
private theorem box28022_14_gram10_left_eq : splitChild? row28022Orientation.signs box28022_14_gram10_run0 0 0 1 11 (86383492911157) false = box28022_14_gram10_left := by decide +kernel

private def box28022_14_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_14_gram10_run0 0 0 1 11 (86383492911157) true).map Grid.toRows)
private def box28022_14_gram10_right : Option (Grid 12) := box28022_14_gram10_rightRows.map Grid.ofRows
private theorem box28022_14_gram10_right_eq : splitChild? row28022Orientation.signs box28022_14_gram10_run0 0 0 1 11 (86383492911157) true = box28022_14_gram10_right := by decide +kernel

private def box28022_14_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_14_gram10_left.bind (run row28022Orientation.signs 7 0xb091b4908493b093908398b1b091))).map Grid.toRows)
private def box28022_14_gram11_run0 : Option (Grid 12) := box28022_14_gram11_run0Rows.map Grid.ofRows
private theorem box28022_14_gram11_run0_eq : (box28022_14_gram10_left.bind (run row28022Orientation.signs 7 0xb091b4908493b093908398b1b091)) = box28022_14_gram11_run0 := by decide +kernel

private theorem box28022_14_gram11_run : box28022_14_gram10_left.bind (run row28022Orientation.signs 7 0xb091b4908493b093908398b1b091) = box28022_14_gram11_run0 :=
  box28022_14_gram11_run0_eq

private def box28022_14_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_14_gram11_run0 0 0 3 11 (-83958419140346) false).map Grid.toRows)
private def box28022_14_gram11_left : Option (Grid 12) := box28022_14_gram11_leftRows.map Grid.ofRows
private theorem box28022_14_gram11_left_eq : splitChild? row28022Orientation.signs box28022_14_gram11_run0 0 0 3 11 (-83958419140346) false = box28022_14_gram11_left := by decide +kernel

private def box28022_14_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_14_gram11_run0 0 0 3 11 (-83958419140346) true).map Grid.toRows)
private def box28022_14_gram11_right : Option (Grid 12) := box28022_14_gram11_rightRows.map Grid.ofRows
private theorem box28022_14_gram11_right_eq : splitChild? row28022Orientation.signs box28022_14_gram11_run0 0 0 3 11 (-83958419140346) true = box28022_14_gram11_right := by decide +kernel

private def box28022_14_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_14_gram11_left.bind (run row28022Orientation.signs 4 0xb043b481b410b083))).map Grid.toRows)
private def box28022_14_gram12_run0 : Option (Grid 12) := box28022_14_gram12_run0Rows.map Grid.ofRows
private theorem box28022_14_gram12_run0_eq : (box28022_14_gram11_left.bind (run row28022Orientation.signs 4 0xb043b481b410b083)) = box28022_14_gram12_run0 := by decide +kernel

private theorem box28022_14_gram12_run : box28022_14_gram11_left.bind (run row28022Orientation.signs 4 0xb043b481b410b083) = box28022_14_gram12_run0 :=
  box28022_14_gram12_run0_eq

private def box28022_14_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_14_gram12_run0 0 0 1 11 (61973900237255) false).map Grid.toRows)
private def box28022_14_gram12_left : Option (Grid 12) := box28022_14_gram12_leftRows.map Grid.ofRows
private theorem box28022_14_gram12_left_eq : splitChild? row28022Orientation.signs box28022_14_gram12_run0 0 0 1 11 (61973900237255) false = box28022_14_gram12_left := by decide +kernel

private def box28022_14_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_14_gram12_run0 0 0 1 11 (61973900237255) true).map Grid.toRows)
private def box28022_14_gram12_right : Option (Grid 12) := box28022_14_gram12_rightRows.map Grid.ofRows
private theorem box28022_14_gram12_right_eq : splitChild? row28022Orientation.signs box28022_14_gram12_run0 0 0 1 11 (61973900237255) true = box28022_14_gram12_right := by decide +kernel

private def box28022_14_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_14_gram12_left.bind (run row28022Orientation.signs 1 0xb031))).map Grid.toRows)
private def box28022_14_gram13_run0 : Option (Grid 12) := box28022_14_gram13_run0Rows.map Grid.ofRows
private theorem box28022_14_gram13_run0_eq : (box28022_14_gram12_left.bind (run row28022Orientation.signs 1 0xb031)) = box28022_14_gram13_run0 := by decide +kernel

private theorem box28022_14_gram13_run : box28022_14_gram12_left.bind (run row28022Orientation.signs 1 0xb031) = box28022_14_gram13_run0 :=
  box28022_14_gram13_run0_eq

def box28022_14_gram13 : Tree 12 := .close 1 0xb031
private theorem box28022_14_gram13_checked : box28022_14_gram13.checkToFrom row28022Orientation.signs (fun _ => false) box28022_14_gram12_left = true :=
  Tree.checkToFrom_close_eq box28022_14_gram13_run (by decide +kernel)

private def box28022_14_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_14_gram12_right.bind (run row28022Orientation.signs 2 0x659195b1))).map Grid.toRows)
private def box28022_14_gram14_run0 : Option (Grid 12) := box28022_14_gram14_run0Rows.map Grid.ofRows
private theorem box28022_14_gram14_run0_eq : (box28022_14_gram12_right.bind (run row28022Orientation.signs 2 0x659195b1)) = box28022_14_gram14_run0 := by decide +kernel

private theorem box28022_14_gram14_run : box28022_14_gram12_right.bind (run row28022Orientation.signs 2 0x659195b1) = box28022_14_gram14_run0 :=
  box28022_14_gram14_run0_eq

private def box28022_14_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_14_gram14_run0 0 0 3 11 (-101506155570477) false).map Grid.toRows)
private def box28022_14_gram14_left : Option (Grid 12) := box28022_14_gram14_leftRows.map Grid.ofRows
private theorem box28022_14_gram14_left_eq : splitChild? row28022Orientation.signs box28022_14_gram14_run0 0 0 3 11 (-101506155570477) false = box28022_14_gram14_left := by decide +kernel

private def box28022_14_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_14_gram14_run0 0 0 3 11 (-101506155570477) true).map Grid.toRows)
private def box28022_14_gram14_right : Option (Grid 12) := box28022_14_gram14_rightRows.map Grid.ofRows
private theorem box28022_14_gram14_right_eq : splitChild? row28022Orientation.signs box28022_14_gram14_run0 0 0 3 11 (-101506155570477) true = box28022_14_gram14_right := by decide +kernel

private def box28022_14_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_14_gram14_left.bind (run row28022Orientation.signs 12 0x63b4b691b091609154b0618491438691509198b394b3b493))).map Grid.toRows)
private def box28022_14_gram15_run0 : Option (Grid 12) := box28022_14_gram15_run0Rows.map Grid.ofRows
private theorem box28022_14_gram15_run0_eq : (box28022_14_gram14_left.bind (run row28022Orientation.signs 12 0x63b4b691b091609154b0618491438691509198b394b3b493)) = box28022_14_gram15_run0 := by decide +kernel

private theorem box28022_14_gram15_run : box28022_14_gram14_left.bind (run row28022Orientation.signs 12 0x63b4b691b091609154b0618491438691509198b394b3b493) = box28022_14_gram15_run0 :=
  box28022_14_gram15_run0_eq

private def box28022_14_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_14_gram15_run0 0 0 1 11 (74178696574206) false).map Grid.toRows)
private def box28022_14_gram15_left : Option (Grid 12) := box28022_14_gram15_leftRows.map Grid.ofRows
private theorem box28022_14_gram15_left_eq : splitChild? row28022Orientation.signs box28022_14_gram15_run0 0 0 1 11 (74178696574206) false = box28022_14_gram15_left := by decide +kernel

private def box28022_14_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_14_gram15_run0 0 0 1 11 (74178696574206) true).map Grid.toRows)
private def box28022_14_gram15_right : Option (Grid 12) := box28022_14_gram15_rightRows.map Grid.ofRows
private theorem box28022_14_gram15_right_eq : splitChild? row28022Orientation.signs box28022_14_gram15_run0 0 0 1 11 (74178696574206) true = box28022_14_gram15_right := by decide +kernel

private def box28022_14_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_14_gram15_left.bind (run row28022Orientation.signs 1 0xb031))).map Grid.toRows)
private def box28022_14_gram16_run0 : Option (Grid 12) := box28022_14_gram16_run0Rows.map Grid.ofRows
private theorem box28022_14_gram16_run0_eq : (box28022_14_gram15_left.bind (run row28022Orientation.signs 1 0xb031)) = box28022_14_gram16_run0 := by decide +kernel

private theorem box28022_14_gram16_run : box28022_14_gram15_left.bind (run row28022Orientation.signs 1 0xb031) = box28022_14_gram16_run0 :=
  box28022_14_gram16_run0_eq

def box28022_14_gram16 : Tree 12 := .close 1 0xb031
private theorem box28022_14_gram16_checked : box28022_14_gram16.checkToFrom row28022Orientation.signs (fun _ => false) box28022_14_gram15_left = true :=
  Tree.checkToFrom_close_eq box28022_14_gram16_run (by decide +kernel)

private def box28022_14_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_14_gram15_right.bind (run row28022Orientation.signs 7 0x534163b965a4a65365b154b1b691))).map Grid.toRows)
private def box28022_14_gram17_run0 : Option (Grid 12) := box28022_14_gram17_run0Rows.map Grid.ofRows
private theorem box28022_14_gram17_run0_eq : (box28022_14_gram15_right.bind (run row28022Orientation.signs 7 0x534163b965a4a65365b154b1b691)) = box28022_14_gram17_run0 := by decide +kernel

private theorem box28022_14_gram17_run : box28022_14_gram15_right.bind (run row28022Orientation.signs 7 0x534163b965a4a65365b154b1b691) = box28022_14_gram17_run0 :=
  box28022_14_gram17_run0_eq

private def box28022_14_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_14_gram17_run0 0 0 3 11 (-110280023785543) false).map Grid.toRows)
private def box28022_14_gram17_left : Option (Grid 12) := box28022_14_gram17_leftRows.map Grid.ofRows
private theorem box28022_14_gram17_left_eq : splitChild? row28022Orientation.signs box28022_14_gram17_run0 0 0 3 11 (-110280023785543) false = box28022_14_gram17_left := by decide +kernel

private def box28022_14_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_14_gram17_run0 0 0 3 11 (-110280023785543) true).map Grid.toRows)
private def box28022_14_gram17_right : Option (Grid 12) := box28022_14_gram17_rightRows.map Grid.ofRows
private theorem box28022_14_gram17_right_eq : splitChild? row28022Orientation.signs box28022_14_gram17_run0 0 0 3 11 (-110280023785543) true = box28022_14_gram17_right := by decide +kernel

private def box28022_14_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_14_gram17_left.bind (run row28022Orientation.signs 20 0xa287a2648264a8938493a953a6538691829195b042b0b2902190926063b460b4a96498b3b493b083))).map Grid.toRows)
private def box28022_14_gram18_run0 : Option (Grid 12) := box28022_14_gram18_run0Rows.map Grid.ofRows
private theorem box28022_14_gram18_run0_eq : (box28022_14_gram17_left.bind (run row28022Orientation.signs 20 0xa287a2648264a8938493a953a6538691829195b042b0b2902190926063b460b4a96498b3b493b083)) = box28022_14_gram18_run0 := by decide +kernel

private theorem box28022_14_gram18_run : box28022_14_gram17_left.bind (run row28022Orientation.signs 20 0xa287a2648264a8938493a953a6538691829195b042b0b2902190926063b460b4a96498b3b493b083) = box28022_14_gram18_run0 :=
  box28022_14_gram18_run0_eq

def box28022_14_gram18 : Tree 12 := .close 20 0xa287a2648264a8938493a953a6538691829195b042b0b2902190926063b460b4a96498b3b493b083
private theorem box28022_14_gram18_checked : box28022_14_gram18.checkToFrom row28022Orientation.signs (fun _ => false) box28022_14_gram17_left = true :=
  Tree.checkToFrom_close_eq box28022_14_gram18_run (by decide +kernel)

private def box28022_14_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_14_gram17_right.bind (run row28022Orientation.signs 3 0xb041b431b031))).map Grid.toRows)
private def box28022_14_gram19_run0 : Option (Grid 12) := box28022_14_gram19_run0Rows.map Grid.ofRows
private theorem box28022_14_gram19_run0_eq : (box28022_14_gram17_right.bind (run row28022Orientation.signs 3 0xb041b431b031)) = box28022_14_gram19_run0 := by decide +kernel

private theorem box28022_14_gram19_run : box28022_14_gram17_right.bind (run row28022Orientation.signs 3 0xb041b431b031) = box28022_14_gram19_run0 :=
  box28022_14_gram19_run0_eq

def box28022_14_gram19 : Tree 12 := .close 3 0xb041b431b031
private theorem box28022_14_gram19_checked : box28022_14_gram19.checkToFrom row28022Orientation.signs (fun _ => false) box28022_14_gram17_right = true :=
  Tree.checkToFrom_close_eq box28022_14_gram19_run (by decide +kernel)

def box28022_14_gram17 : Tree 12 := .split 7 0x534163b965a4a65365b154b1b691 3 11 (-110280023785543) box28022_14_gram18 box28022_14_gram19
private theorem box28022_14_gram17_checked : box28022_14_gram17.checkToFrom row28022Orientation.signs (fun _ => false) box28022_14_gram15_right = true :=
  Tree.checkToFrom_split_eq box28022_14_gram17_run box28022_14_gram17_left_eq box28022_14_gram17_right_eq box28022_14_gram18_checked box28022_14_gram19_checked

def box28022_14_gram15 : Tree 12 := .split 12 0x63b4b691b091609154b0618491438691509198b394b3b493 1 11 (74178696574206) box28022_14_gram16 box28022_14_gram17
private theorem box28022_14_gram15_checked : box28022_14_gram15.checkToFrom row28022Orientation.signs (fun _ => false) box28022_14_gram14_left = true :=
  Tree.checkToFrom_split_eq box28022_14_gram15_run box28022_14_gram15_left_eq box28022_14_gram15_right_eq box28022_14_gram16_checked box28022_14_gram17_checked

private def box28022_14_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_14_gram14_right.bind (run row28022Orientation.signs 1 0xb031))).map Grid.toRows)
private def box28022_14_gram20_run0 : Option (Grid 12) := box28022_14_gram20_run0Rows.map Grid.ofRows
private theorem box28022_14_gram20_run0_eq : (box28022_14_gram14_right.bind (run row28022Orientation.signs 1 0xb031)) = box28022_14_gram20_run0 := by decide +kernel

private theorem box28022_14_gram20_run : box28022_14_gram14_right.bind (run row28022Orientation.signs 1 0xb031) = box28022_14_gram20_run0 :=
  box28022_14_gram20_run0_eq

def box28022_14_gram20 : Tree 12 := .close 1 0xb031
private theorem box28022_14_gram20_checked : box28022_14_gram20.checkToFrom row28022Orientation.signs (fun _ => false) box28022_14_gram14_right = true :=
  Tree.checkToFrom_close_eq box28022_14_gram20_run (by decide +kernel)

def box28022_14_gram14 : Tree 12 := .split 2 0x659195b1 3 11 (-101506155570477) box28022_14_gram15 box28022_14_gram20
private theorem box28022_14_gram14_checked : box28022_14_gram14.checkToFrom row28022Orientation.signs (fun _ => false) box28022_14_gram12_right = true :=
  Tree.checkToFrom_split_eq box28022_14_gram14_run box28022_14_gram14_left_eq box28022_14_gram14_right_eq box28022_14_gram15_checked box28022_14_gram20_checked

def box28022_14_gram12 : Tree 12 := .split 4 0xb043b481b410b083 1 11 (61973900237255) box28022_14_gram13 box28022_14_gram14
private theorem box28022_14_gram12_checked : box28022_14_gram12.checkToFrom row28022Orientation.signs (fun _ => false) box28022_14_gram11_left = true :=
  Tree.checkToFrom_split_eq box28022_14_gram12_run box28022_14_gram12_left_eq box28022_14_gram12_right_eq box28022_14_gram13_checked box28022_14_gram14_checked

private def box28022_14_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_14_gram11_right.bind (run row28022Orientation.signs 4 0xb841b431b430b130))).map Grid.toRows)
private def box28022_14_gram21_run0 : Option (Grid 12) := box28022_14_gram21_run0Rows.map Grid.ofRows
private theorem box28022_14_gram21_run0_eq : (box28022_14_gram11_right.bind (run row28022Orientation.signs 4 0xb841b431b430b130)) = box28022_14_gram21_run0 := by decide +kernel

private theorem box28022_14_gram21_run : box28022_14_gram11_right.bind (run row28022Orientation.signs 4 0xb841b431b430b130) = box28022_14_gram21_run0 :=
  box28022_14_gram21_run0_eq

def box28022_14_gram21 : Tree 12 := .close 4 0xb841b431b430b130
private theorem box28022_14_gram21_checked : box28022_14_gram21.checkToFrom row28022Orientation.signs (fun _ => false) box28022_14_gram11_right = true :=
  Tree.checkToFrom_close_eq box28022_14_gram21_run (by decide +kernel)

def box28022_14_gram11 : Tree 12 := .split 7 0xb091b4908493b093908398b1b091 3 11 (-83958419140346) box28022_14_gram12 box28022_14_gram21
private theorem box28022_14_gram11_checked : box28022_14_gram11.checkToFrom row28022Orientation.signs (fun _ => false) box28022_14_gram10_left = true :=
  Tree.checkToFrom_split_eq box28022_14_gram11_run box28022_14_gram11_left_eq box28022_14_gram11_right_eq box28022_14_gram12_checked box28022_14_gram21_checked

private def box28022_14_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_14_gram10_right.bind (run row28022Orientation.signs 1 0xb195))).map Grid.toRows)
private def box28022_14_gram22_run0 : Option (Grid 12) := box28022_14_gram22_run0Rows.map Grid.ofRows
private theorem box28022_14_gram22_run0_eq : (box28022_14_gram10_right.bind (run row28022Orientation.signs 1 0xb195)) = box28022_14_gram22_run0 := by decide +kernel

private theorem box28022_14_gram22_run : box28022_14_gram10_right.bind (run row28022Orientation.signs 1 0xb195) = box28022_14_gram22_run0 :=
  box28022_14_gram22_run0_eq

private def box28022_14_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_14_gram22_run0 0 0 3 11 (-73916127129659) false).map Grid.toRows)
private def box28022_14_gram22_left : Option (Grid 12) := box28022_14_gram22_leftRows.map Grid.ofRows
private theorem box28022_14_gram22_left_eq : splitChild? row28022Orientation.signs box28022_14_gram22_run0 0 0 3 11 (-73916127129659) false = box28022_14_gram22_left := by decide +kernel

private def box28022_14_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_14_gram22_run0 0 0 3 11 (-73916127129659) true).map Grid.toRows)
private def box28022_14_gram22_right : Option (Grid 12) := box28022_14_gram22_rightRows.map Grid.ofRows
private theorem box28022_14_gram22_right_eq : splitChild? row28022Orientation.signs box28022_14_gram22_run0 0 0 3 11 (-73916127129659) true = box28022_14_gram22_right := by decide +kernel

private theorem box28022_14_gram23_run : box28022_14_gram22_left.bind (run row28022Orientation.signs 0 0x0) = box28022_14_gram22_left :=
  run_from_zero row28022Orientation.signs 0 box28022_14_gram22_left

private def box28022_14_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_14_gram22_left 0 0 1 11 (110896905828060) false).map Grid.toRows)
private def box28022_14_gram23_left : Option (Grid 12) := box28022_14_gram23_leftRows.map Grid.ofRows
private theorem box28022_14_gram23_left_eq : splitChild? row28022Orientation.signs box28022_14_gram22_left 0 0 1 11 (110896905828060) false = box28022_14_gram23_left := by decide +kernel

private def box28022_14_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_14_gram22_left 0 0 1 11 (110896905828060) true).map Grid.toRows)
private def box28022_14_gram23_right : Option (Grid 12) := box28022_14_gram23_rightRows.map Grid.ofRows
private theorem box28022_14_gram23_right_eq : splitChild? row28022Orientation.signs box28022_14_gram22_left 0 0 1 11 (110896905828060) true = box28022_14_gram23_right := by decide +kernel

private def box28022_14_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_14_gram23_left.bind (run row28022Orientation.signs 4 0x54106591509195b1))).map Grid.toRows)
private def box28022_14_gram24_run0 : Option (Grid 12) := box28022_14_gram24_run0Rows.map Grid.ofRows
private theorem box28022_14_gram24_run0_eq : (box28022_14_gram23_left.bind (run row28022Orientation.signs 4 0x54106591509195b1)) = box28022_14_gram24_run0 := by decide +kernel

private theorem box28022_14_gram24_run : box28022_14_gram23_left.bind (run row28022Orientation.signs 4 0x54106591509195b1) = box28022_14_gram24_run0 :=
  box28022_14_gram24_run0_eq

private def box28022_14_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_14_gram24_run0 0 0 3 11 (-96485009565134) false).map Grid.toRows)
private def box28022_14_gram24_left : Option (Grid 12) := box28022_14_gram24_leftRows.map Grid.ofRows
private theorem box28022_14_gram24_left_eq : splitChild? row28022Orientation.signs box28022_14_gram24_run0 0 0 3 11 (-96485009565134) false = box28022_14_gram24_left := by decide +kernel

private def box28022_14_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_14_gram24_run0 0 0 3 11 (-96485009565134) true).map Grid.toRows)
private def box28022_14_gram24_right : Option (Grid 12) := box28022_14_gram24_rightRows.map Grid.ofRows
private theorem box28022_14_gram24_right_eq : splitChild? row28022Orientation.signs box28022_14_gram24_run0 0 0 3 11 (-96485009565134) true = box28022_14_gram24_right := by decide +kernel

private def box28022_14_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_14_gram24_left.bind (run row28022Orientation.signs 3 0xb043b493b083))).map Grid.toRows)
private def box28022_14_gram25_run0 : Option (Grid 12) := box28022_14_gram25_run0Rows.map Grid.ofRows
private theorem box28022_14_gram25_run0_eq : (box28022_14_gram24_left.bind (run row28022Orientation.signs 3 0xb043b493b083)) = box28022_14_gram25_run0 := by decide +kernel

private theorem box28022_14_gram25_run : box28022_14_gram24_left.bind (run row28022Orientation.signs 3 0xb043b493b083) = box28022_14_gram25_run0 :=
  box28022_14_gram25_run0_eq

private def box28022_14_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_14_gram25_run0 0 0 1 11 (98640199369608) false).map Grid.toRows)
private def box28022_14_gram25_left : Option (Grid 12) := box28022_14_gram25_leftRows.map Grid.ofRows
private theorem box28022_14_gram25_left_eq : splitChild? row28022Orientation.signs box28022_14_gram25_run0 0 0 1 11 (98640199369608) false = box28022_14_gram25_left := by decide +kernel

private def box28022_14_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_14_gram25_run0 0 0 1 11 (98640199369608) true).map Grid.toRows)
private def box28022_14_gram25_right : Option (Grid 12) := box28022_14_gram25_rightRows.map Grid.ofRows
private theorem box28022_14_gram25_right_eq : splitChild? row28022Orientation.signs box28022_14_gram25_run0 0 0 1 11 (98640199369608) true = box28022_14_gram25_right := by decide +kernel

private def box28022_14_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_14_gram25_left.bind (run row28022Orientation.signs 10 0x65a454b1a6405410a05365b150b1b691b091b481))).map Grid.toRows)
private def box28022_14_gram26_run0 : Option (Grid 12) := box28022_14_gram26_run0Rows.map Grid.ofRows
private theorem box28022_14_gram26_run0_eq : (box28022_14_gram25_left.bind (run row28022Orientation.signs 10 0x65a454b1a6405410a05365b150b1b691b091b481)) = box28022_14_gram26_run0 := by decide +kernel

private theorem box28022_14_gram26_run : box28022_14_gram25_left.bind (run row28022Orientation.signs 10 0x65a454b1a6405410a05365b150b1b691b091b481) = box28022_14_gram26_run0 :=
  box28022_14_gram26_run0_eq

private def box28022_14_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_14_gram26_run0 0 0 3 11 (-107769450782871) false).map Grid.toRows)
private def box28022_14_gram26_left : Option (Grid 12) := box28022_14_gram26_leftRows.map Grid.ofRows
private theorem box28022_14_gram26_left_eq : splitChild? row28022Orientation.signs box28022_14_gram26_run0 0 0 3 11 (-107769450782871) false = box28022_14_gram26_left := by decide +kernel

private def box28022_14_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_14_gram26_run0 0 0 3 11 (-107769450782871) true).map Grid.toRows)
private def box28022_14_gram26_right : Option (Grid 12) := box28022_14_gram26_rightRows.map Grid.ofRows
private theorem box28022_14_gram26_right_eq : splitChild? row28022Orientation.signs box28022_14_gram26_run0 0 0 3 11 (-107769450782871) true = box28022_14_gram26_right := by decide +kernel

private def box28022_14_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_14_gram26_left.bind (run row28022Orientation.signs 32 0x612021a9a28760919261826121906184a893a95395b1869192612160a1b56184ba938193a953a153914395b18691609153416184a96484938193948391839083a65354b1869163b498b394b3b493))).map Grid.toRows)
private def box28022_14_gram27_run0 : Option (Grid 12) := box28022_14_gram27_run0Rows.map Grid.ofRows
private theorem box28022_14_gram27_run0_eq : (box28022_14_gram26_left.bind (run row28022Orientation.signs 32 0x612021a9a28760919261826121906184a893a95395b1869192612160a1b56184ba938193a953a153914395b18691609153416184a96484938193948391839083a65354b1869163b498b394b3b493)) = box28022_14_gram27_run0 := by decide +kernel

private def box28022_14_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_14_gram27_run0.bind (run row28022Orientation.signs 7 0x612021a9a2876091926182612190))).map Grid.toRows)
private def box28022_14_gram27_run32 : Option (Grid 12) := box28022_14_gram27_run32Rows.map Grid.ofRows
private theorem box28022_14_gram27_run32_eq : (box28022_14_gram27_run0.bind (run row28022Orientation.signs 7 0x612021a9a2876091926182612190)) = box28022_14_gram27_run32 := by decide +kernel

private theorem box28022_14_gram27_run : box28022_14_gram26_left.bind (run row28022Orientation.signs 39 0x612021a9a28760919261826121906184a893a95395b1869192612160a1b56184ba938193a953a153914395b18691609153416184a96484938193948391839083a65354b1869163b498b394b3b493) = box28022_14_gram27_run32 :=
  run_from_eq row28022Orientation.signs 32 7 0x612021a9a28760919261826121906184a893a95395b1869192612160a1b56184ba938193a953a153914395b18691609153416184a96484938193948391839083a65354b1869163b498b394b3b493 box28022_14_gram27_run0_eq (box28022_14_gram27_run32_eq)

def box28022_14_gram27 : Tree 12 := .close 39 0x612021a9a28760919261826121906184a893a95395b1869192612160a1b56184ba938193a953a153914395b18691609153416184a96484938193948391839083a65354b1869163b498b394b3b493
private theorem box28022_14_gram27_checked : box28022_14_gram27.checkToFrom row28022Orientation.signs (fun _ => false) box28022_14_gram26_left = true :=
  Tree.checkToFrom_close_eq box28022_14_gram27_run (by decide +kernel)

private def box28022_14_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_14_gram26_right.bind (run row28022Orientation.signs 6 0x91438493948363b498b3b493))).map Grid.toRows)
private def box28022_14_gram28_run0 : Option (Grid 12) := box28022_14_gram28_run0Rows.map Grid.ofRows
private theorem box28022_14_gram28_run0_eq : (box28022_14_gram26_right.bind (run row28022Orientation.signs 6 0x91438493948363b498b3b493)) = box28022_14_gram28_run0 := by decide +kernel

private theorem box28022_14_gram28_run : box28022_14_gram26_right.bind (run row28022Orientation.signs 6 0x91438493948363b498b3b493) = box28022_14_gram28_run0 :=
  box28022_14_gram28_run0_eq

private def box28022_14_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_14_gram28_run0 0 0 1 11 (92511846140382) false).map Grid.toRows)
private def box28022_14_gram28_left : Option (Grid 12) := box28022_14_gram28_leftRows.map Grid.ofRows
private theorem box28022_14_gram28_left_eq : splitChild? row28022Orientation.signs box28022_14_gram28_run0 0 0 1 11 (92511846140382) false = box28022_14_gram28_left := by decide +kernel

private def box28022_14_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_14_gram28_run0 0 0 1 11 (92511846140382) true).map Grid.toRows)
private def box28022_14_gram28_right : Option (Grid 12) := box28022_14_gram28_rightRows.map Grid.ofRows
private theorem box28022_14_gram28_right_eq : splitChild? row28022Orientation.signs box28022_14_gram28_run0 0 0 1 11 (92511846140382) true = box28022_14_gram28_right := by decide +kernel

private def box28022_14_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_14_gram28_left.bind (run row28022Orientation.signs 17 0xb69186916184a953a65395b18691b091609191435341a96494b3a653b04354b1b481))).map Grid.toRows)
private def box28022_14_gram29_run0 : Option (Grid 12) := box28022_14_gram29_run0Rows.map Grid.ofRows
private theorem box28022_14_gram29_run0_eq : (box28022_14_gram28_left.bind (run row28022Orientation.signs 17 0xb69186916184a953a65395b18691b091609191435341a96494b3a653b04354b1b481)) = box28022_14_gram29_run0 := by decide +kernel

private theorem box28022_14_gram29_run : box28022_14_gram28_left.bind (run row28022Orientation.signs 17 0xb69186916184a953a65395b18691b091609191435341a96494b3a653b04354b1b481) = box28022_14_gram29_run0 :=
  box28022_14_gram29_run0_eq

private def box28022_14_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_14_gram29_run0 0 0 3 11 (-102127230174003) false).map Grid.toRows)
private def box28022_14_gram29_left : Option (Grid 12) := box28022_14_gram29_leftRows.map Grid.ofRows
private theorem box28022_14_gram29_left_eq : splitChild? row28022Orientation.signs box28022_14_gram29_run0 0 0 3 11 (-102127230174003) false = box28022_14_gram29_left := by decide +kernel

private def box28022_14_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_14_gram29_run0 0 0 3 11 (-102127230174003) true).map Grid.toRows)
private def box28022_14_gram29_right : Option (Grid 12) := box28022_14_gram29_rightRows.map Grid.ofRows
private theorem box28022_14_gram29_right_eq : splitChild? row28022Orientation.signs box28022_14_gram29_run0 0 0 3 11 (-102127230174003) true = box28022_14_gram29_right := by decide +kernel

private def box28022_14_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_14_gram29_left.bind (run row28022Orientation.signs 27 0x9062928182618621219021a982a7a2876184a89384938193908391438691a291926182612160a1b560b4ba64a96498b394b3b493b083))).map Grid.toRows)
private def box28022_14_gram30_run0 : Option (Grid 12) := box28022_14_gram30_run0Rows.map Grid.ofRows
private theorem box28022_14_gram30_run0_eq : (box28022_14_gram29_left.bind (run row28022Orientation.signs 27 0x9062928182618621219021a982a7a2876184a89384938193908391438691a291926182612160a1b560b4ba64a96498b394b3b493b083)) = box28022_14_gram30_run0 := by decide +kernel

private theorem box28022_14_gram30_run : box28022_14_gram29_left.bind (run row28022Orientation.signs 27 0x9062928182618621219021a982a7a2876184a89384938193908391438691a291926182612160a1b560b4ba64a96498b394b3b493b083) = box28022_14_gram30_run0 :=
  box28022_14_gram30_run0_eq

def box28022_14_gram30 : Tree 12 := .close 27 0x9062928182618621219021a982a7a2876184a89384938193908391438691a291926182612160a1b560b4ba64a96498b394b3b493b083
private theorem box28022_14_gram30_checked : box28022_14_gram30.checkToFrom row28022Orientation.signs (fun _ => false) box28022_14_gram29_left = true :=
  Tree.checkToFrom_close_eq box28022_14_gram30_run (by decide +kernel)

private def box28022_14_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_14_gram29_right.bind (run row28022Orientation.signs 1 0xb031))).map Grid.toRows)
private def box28022_14_gram31_run0 : Option (Grid 12) := box28022_14_gram31_run0Rows.map Grid.ofRows
private theorem box28022_14_gram31_run0_eq : (box28022_14_gram29_right.bind (run row28022Orientation.signs 1 0xb031)) = box28022_14_gram31_run0 := by decide +kernel

private theorem box28022_14_gram31_run : box28022_14_gram29_right.bind (run row28022Orientation.signs 1 0xb031) = box28022_14_gram31_run0 :=
  box28022_14_gram31_run0_eq

def box28022_14_gram31 : Tree 12 := .close 1 0xb031
private theorem box28022_14_gram31_checked : box28022_14_gram31.checkToFrom row28022Orientation.signs (fun _ => false) box28022_14_gram29_right = true :=
  Tree.checkToFrom_close_eq box28022_14_gram31_run (by decide +kernel)

def box28022_14_gram29 : Tree 12 := .split 17 0xb69186916184a953a65395b18691b091609191435341a96494b3a653b04354b1b481 3 11 (-102127230174003) box28022_14_gram30 box28022_14_gram31
private theorem box28022_14_gram29_checked : box28022_14_gram29.checkToFrom row28022Orientation.signs (fun _ => false) box28022_14_gram28_left = true :=
  Tree.checkToFrom_split_eq box28022_14_gram29_run box28022_14_gram29_left_eq box28022_14_gram29_right_eq box28022_14_gram30_checked box28022_14_gram31_checked

private def box28022_14_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_14_gram28_right.bind (run row28022Orientation.signs 17 0xb651618465b1b6918691609161848691618495b18691534191b565a4a65365b154b1))).map Grid.toRows)
private def box28022_14_gram32_run0 : Option (Grid 12) := box28022_14_gram32_run0Rows.map Grid.ofRows
private theorem box28022_14_gram32_run0_eq : (box28022_14_gram28_right.bind (run row28022Orientation.signs 17 0xb651618465b1b6918691609161848691618495b18691534191b565a4a65365b154b1)) = box28022_14_gram32_run0 := by decide +kernel

private theorem box28022_14_gram32_run : box28022_14_gram28_right.bind (run row28022Orientation.signs 17 0xb651618465b1b6918691609161848691618495b18691534191b565a4a65365b154b1) = box28022_14_gram32_run0 :=
  box28022_14_gram32_run0_eq

private def box28022_14_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_14_gram32_run0 0 0 3 11 (-102127230174003) false).map Grid.toRows)
private def box28022_14_gram32_left : Option (Grid 12) := box28022_14_gram32_leftRows.map Grid.ofRows
private theorem box28022_14_gram32_left_eq : splitChild? row28022Orientation.signs box28022_14_gram32_run0 0 0 3 11 (-102127230174003) false = box28022_14_gram32_left := by decide +kernel

private def box28022_14_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_14_gram32_run0 0 0 3 11 (-102127230174003) true).map Grid.toRows)
private def box28022_14_gram32_right : Option (Grid 12) := box28022_14_gram32_rightRows.map Grid.ofRows
private theorem box28022_14_gram32_right_eq : splitChild? row28022Orientation.signs box28022_14_gram32_run0 0 0 3 11 (-102127230174003) true = box28022_14_gram32_right := by decide +kernel

private def box28022_14_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_14_gram32_left.bind (run row28022Orientation.signs 32 0x926121906120921021a9a287a195a864a953a653a153914395b165b1b6918691a29160919261826153412160a19565a461846084a96484938193809394839083a653914354b1869163b998b394b3b493b483))).map Grid.toRows)
private def box28022_14_gram33_run0 : Option (Grid 12) := box28022_14_gram33_run0Rows.map Grid.ofRows
private theorem box28022_14_gram33_run0_eq : (box28022_14_gram32_left.bind (run row28022Orientation.signs 32 0x926121906120921021a9a287a195a864a953a653a153914395b165b1b6918691a29160919261826153412160a19565a461846084a96484938193809394839083a653914354b1869163b998b394b3b493b483)) = box28022_14_gram33_run0 := by decide +kernel

private def box28022_14_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_14_gram33_run0.bind (run row28022Orientation.signs 9 0x926121906120921021a9a287a195a864a953))).map Grid.toRows)
private def box28022_14_gram33_run32 : Option (Grid 12) := box28022_14_gram33_run32Rows.map Grid.ofRows
private theorem box28022_14_gram33_run32_eq : (box28022_14_gram33_run0.bind (run row28022Orientation.signs 9 0x926121906120921021a9a287a195a864a953)) = box28022_14_gram33_run32 := by decide +kernel

private theorem box28022_14_gram33_run : box28022_14_gram32_left.bind (run row28022Orientation.signs 41 0x926121906120921021a9a287a195a864a953a653a153914395b165b1b6918691a29160919261826153412160a19565a461846084a96484938193809394839083a653914354b1869163b998b394b3b493b483) = box28022_14_gram33_run32 :=
  run_from_eq row28022Orientation.signs 32 9 0x926121906120921021a9a287a195a864a953a653a153914395b165b1b6918691a29160919261826153412160a19565a461846084a96484938193809394839083a653914354b1869163b998b394b3b493b483 box28022_14_gram33_run0_eq (box28022_14_gram33_run32_eq)

def box28022_14_gram33 : Tree 12 := .close 41 0x926121906120921021a9a287a195a864a953a653a153914395b165b1b6918691a29160919261826153412160a19565a461846084a96484938193809394839083a653914354b1869163b998b394b3b493b483
private theorem box28022_14_gram33_checked : box28022_14_gram33.checkToFrom row28022Orientation.signs (fun _ => false) box28022_14_gram32_left = true :=
  Tree.checkToFrom_close_eq box28022_14_gram33_run (by decide +kernel)

private def box28022_14_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_14_gram32_right.bind (run row28022Orientation.signs 30 0x50a4a062a291609192612190a287a195a864a953a65395b165b192618261504161849083914354b18691216063b963b460b4a96498b394b3b493b083))).map Grid.toRows)
private def box28022_14_gram34_run0 : Option (Grid 12) := box28022_14_gram34_run0Rows.map Grid.ofRows
private theorem box28022_14_gram34_run0_eq : (box28022_14_gram32_right.bind (run row28022Orientation.signs 30 0x50a4a062a291609192612190a287a195a864a953a65395b165b192618261504161849083914354b18691216063b963b460b4a96498b394b3b493b083)) = box28022_14_gram34_run0 := by decide +kernel

private theorem box28022_14_gram34_run : box28022_14_gram32_right.bind (run row28022Orientation.signs 30 0x50a4a062a291609192612190a287a195a864a953a65395b165b192618261504161849083914354b18691216063b963b460b4a96498b394b3b493b083) = box28022_14_gram34_run0 :=
  box28022_14_gram34_run0_eq

def box28022_14_gram34 : Tree 12 := .close 30 0x50a4a062a291609192612190a287a195a864a953a65395b165b192618261504161849083914354b18691216063b963b460b4a96498b394b3b493b083
private theorem box28022_14_gram34_checked : box28022_14_gram34.checkToFrom row28022Orientation.signs (fun _ => false) box28022_14_gram32_right = true :=
  Tree.checkToFrom_close_eq box28022_14_gram34_run (by decide +kernel)

def box28022_14_gram32 : Tree 12 := .split 17 0xb651618465b1b6918691609161848691618495b18691534191b565a4a65365b154b1 3 11 (-102127230174003) box28022_14_gram33 box28022_14_gram34
private theorem box28022_14_gram32_checked : box28022_14_gram32.checkToFrom row28022Orientation.signs (fun _ => false) box28022_14_gram28_right = true :=
  Tree.checkToFrom_split_eq box28022_14_gram32_run box28022_14_gram32_left_eq box28022_14_gram32_right_eq box28022_14_gram33_checked box28022_14_gram34_checked

def box28022_14_gram28 : Tree 12 := .split 6 0x91438493948363b498b3b493 1 11 (92511846140382) box28022_14_gram29 box28022_14_gram32
private theorem box28022_14_gram28_checked : box28022_14_gram28.checkToFrom row28022Orientation.signs (fun _ => false) box28022_14_gram26_right = true :=
  Tree.checkToFrom_split_eq box28022_14_gram28_run box28022_14_gram28_left_eq box28022_14_gram28_right_eq box28022_14_gram29_checked box28022_14_gram32_checked

def box28022_14_gram26 : Tree 12 := .split 10 0x65a454b1a6405410a05365b150b1b691b091b481 3 11 (-107769450782871) box28022_14_gram27 box28022_14_gram28
private theorem box28022_14_gram26_checked : box28022_14_gram26.checkToFrom row28022Orientation.signs (fun _ => false) box28022_14_gram25_left = true :=
  Tree.checkToFrom_split_eq box28022_14_gram26_run box28022_14_gram26_left_eq box28022_14_gram26_right_eq box28022_14_gram27_checked box28022_14_gram28_checked

private def box28022_14_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_14_gram25_right.bind (run row28022Orientation.signs 9 0xb691b4519431a640541091b5a05350b1b051))).map Grid.toRows)
private def box28022_14_gram35_run0 : Option (Grid 12) := box28022_14_gram35_run0Rows.map Grid.ofRows
private theorem box28022_14_gram35_run0_eq : (box28022_14_gram25_right.bind (run row28022Orientation.signs 9 0xb691b4519431a640541091b5a05350b1b051)) = box28022_14_gram35_run0 := by decide +kernel

private theorem box28022_14_gram35_run : box28022_14_gram25_right.bind (run row28022Orientation.signs 9 0xb691b4519431a640541091b5a05350b1b051) = box28022_14_gram35_run0 :=
  box28022_14_gram35_run0_eq

private def box28022_14_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_14_gram35_run0 0 0 3 11 (-107769450782871) false).map Grid.toRows)
private def box28022_14_gram35_left : Option (Grid 12) := box28022_14_gram35_leftRows.map Grid.ofRows
private theorem box28022_14_gram35_left_eq : splitChild? row28022Orientation.signs box28022_14_gram35_run0 0 0 3 11 (-107769450782871) false = box28022_14_gram35_left := by decide +kernel

private def box28022_14_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_14_gram35_run0 0 0 3 11 (-107769450782871) true).map Grid.toRows)
private def box28022_14_gram35_right : Option (Grid 12) := box28022_14_gram35_rightRows.map Grid.ofRows
private theorem box28022_14_gram35_right_eq : splitChild? row28022Orientation.signs box28022_14_gram35_run0 0 0 3 11 (-107769450782871) true = box28022_14_gram35_right := by decide +kernel

private def box28022_14_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_14_gram35_left.bind (run row28022Orientation.signs 1 0xb031))).map Grid.toRows)
private def box28022_14_gram36_run0 : Option (Grid 12) := box28022_14_gram36_run0Rows.map Grid.ofRows
private theorem box28022_14_gram36_run0_eq : (box28022_14_gram35_left.bind (run row28022Orientation.signs 1 0xb031)) = box28022_14_gram36_run0 := by decide +kernel

private theorem box28022_14_gram36_run : box28022_14_gram35_left.bind (run row28022Orientation.signs 1 0xb031) = box28022_14_gram36_run0 :=
  box28022_14_gram36_run0_eq

def box28022_14_gram36 : Tree 12 := .close 1 0xb031
private theorem box28022_14_gram36_checked : box28022_14_gram36.checkToFrom row28022Orientation.signs (fun _ => false) box28022_14_gram35_left = true :=
  Tree.checkToFrom_close_eq box28022_14_gram36_run (by decide +kernel)

private def box28022_14_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_14_gram35_right.bind (run row28022Orientation.signs 32 0x50a4a06254b1a2916091509192612190a287a1956184a964a893b4938493a953a65395b165b1b6918691926182619431216063b46184a96484938193a653a153914365b1b6918691639160915341943165a461848493819394839083914354b1869163b498b394b3b493))).map Grid.toRows)
private def box28022_14_gram37_run0 : Option (Grid 12) := box28022_14_gram37_run0Rows.map Grid.ofRows
private theorem box28022_14_gram37_run0_eq : (box28022_14_gram35_right.bind (run row28022Orientation.signs 32 0x50a4a06254b1a2916091509192612190a287a1956184a964a893b4938493a953a65395b165b1b6918691926182619431216063b46184a96484938193a653a153914365b1b6918691639160915341943165a461848493819394839083914354b1869163b498b394b3b493)) = box28022_14_gram37_run0 := by decide +kernel

private def box28022_14_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_14_gram37_run0.bind (run row28022Orientation.signs 21 0x50a4a06254b1a2916091509192612190a287a1956184a964a893b4938493a953a65395b165b1b6918691))).map Grid.toRows)
private def box28022_14_gram37_run32 : Option (Grid 12) := box28022_14_gram37_run32Rows.map Grid.ofRows
private theorem box28022_14_gram37_run32_eq : (box28022_14_gram37_run0.bind (run row28022Orientation.signs 21 0x50a4a06254b1a2916091509192612190a287a1956184a964a893b4938493a953a65395b165b1b6918691)) = box28022_14_gram37_run32 := by decide +kernel

private theorem box28022_14_gram37_run : box28022_14_gram35_right.bind (run row28022Orientation.signs 53 0x50a4a06254b1a2916091509192612190a287a1956184a964a893b4938493a953a65395b165b1b6918691926182619431216063b46184a96484938193a653a153914365b1b6918691639160915341943165a461848493819394839083914354b1869163b498b394b3b493) = box28022_14_gram37_run32 :=
  run_from_eq row28022Orientation.signs 32 21 0x50a4a06254b1a2916091509192612190a287a1956184a964a893b4938493a953a65395b165b1b6918691926182619431216063b46184a96484938193a653a153914365b1b6918691639160915341943165a461848493819394839083914354b1869163b498b394b3b493 box28022_14_gram37_run0_eq (box28022_14_gram37_run32_eq)

def box28022_14_gram37 : Tree 12 := .close 53 0x50a4a06254b1a2916091509192612190a287a1956184a964a893b4938493a953a65395b165b1b6918691926182619431216063b46184a96484938193a653a153914365b1b6918691639160915341943165a461848493819394839083914354b1869163b498b394b3b493
private theorem box28022_14_gram37_checked : box28022_14_gram37.checkToFrom row28022Orientation.signs (fun _ => false) box28022_14_gram35_right = true :=
  Tree.checkToFrom_close_eq box28022_14_gram37_run (by decide +kernel)

def box28022_14_gram35 : Tree 12 := .split 9 0xb691b4519431a640541091b5a05350b1b051 3 11 (-107769450782871) box28022_14_gram36 box28022_14_gram37
private theorem box28022_14_gram35_checked : box28022_14_gram35.checkToFrom row28022Orientation.signs (fun _ => false) box28022_14_gram25_right = true :=
  Tree.checkToFrom_split_eq box28022_14_gram35_run box28022_14_gram35_left_eq box28022_14_gram35_right_eq box28022_14_gram36_checked box28022_14_gram37_checked

def box28022_14_gram25 : Tree 12 := .split 3 0xb043b493b083 1 11 (98640199369608) box28022_14_gram26 box28022_14_gram35
private theorem box28022_14_gram25_checked : box28022_14_gram25.checkToFrom row28022Orientation.signs (fun _ => false) box28022_14_gram24_left = true :=
  Tree.checkToFrom_split_eq box28022_14_gram25_run box28022_14_gram25_left_eq box28022_14_gram25_right_eq box28022_14_gram26_checked box28022_14_gram35_checked

private def box28022_14_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_14_gram24_right.bind (run row28022Orientation.signs 1 0xb083))).map Grid.toRows)
private def box28022_14_gram38_run0 : Option (Grid 12) := box28022_14_gram38_run0Rows.map Grid.ofRows
private theorem box28022_14_gram38_run0_eq : (box28022_14_gram24_right.bind (run row28022Orientation.signs 1 0xb083)) = box28022_14_gram38_run0 := by decide +kernel

private theorem box28022_14_gram38_run : box28022_14_gram24_right.bind (run row28022Orientation.signs 1 0xb083) = box28022_14_gram38_run0 :=
  box28022_14_gram38_run0_eq

private def box28022_14_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_14_gram38_run0 0 0 1 11 (98640199369608) false).map Grid.toRows)
private def box28022_14_gram38_left : Option (Grid 12) := box28022_14_gram38_leftRows.map Grid.ofRows
private theorem box28022_14_gram38_left_eq : splitChild? row28022Orientation.signs box28022_14_gram38_run0 0 0 1 11 (98640199369608) false = box28022_14_gram38_left := by decide +kernel

private def box28022_14_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_14_gram38_run0 0 0 1 11 (98640199369608) true).map Grid.toRows)
private def box28022_14_gram38_right : Option (Grid 12) := box28022_14_gram38_rightRows.map Grid.ofRows
private theorem box28022_14_gram38_right_eq : splitChild? row28022Orientation.signs box28022_14_gram38_run0 0 0 1 11 (98640199369608) true = box28022_14_gram38_right := by decide +kernel

private def box28022_14_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_14_gram38_left.bind (run row28022Orientation.signs 11 0xb0535341504154b1b4305410b04350b1b091b481b451))).map Grid.toRows)
private def box28022_14_gram39_run0 : Option (Grid 12) := box28022_14_gram39_run0Rows.map Grid.ofRows
private theorem box28022_14_gram39_run0_eq : (box28022_14_gram38_left.bind (run row28022Orientation.signs 11 0xb0535341504154b1b4305410b04350b1b091b481b451)) = box28022_14_gram39_run0 := by decide +kernel

private theorem box28022_14_gram39_run : box28022_14_gram38_left.bind (run row28022Orientation.signs 11 0xb0535341504154b1b4305410b04350b1b091b481b451) = box28022_14_gram39_run0 :=
  box28022_14_gram39_run0_eq

private def box28022_14_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_14_gram39_run0 0 0 3 11 (-85200568347397) false).map Grid.toRows)
private def box28022_14_gram39_left : Option (Grid 12) := box28022_14_gram39_leftRows.map Grid.ofRows
private theorem box28022_14_gram39_left_eq : splitChild? row28022Orientation.signs box28022_14_gram39_run0 0 0 3 11 (-85200568347397) false = box28022_14_gram39_left := by decide +kernel

private def box28022_14_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_14_gram39_run0 0 0 3 11 (-85200568347397) true).map Grid.toRows)
private def box28022_14_gram39_right : Option (Grid 12) := box28022_14_gram39_rightRows.map Grid.ofRows
private theorem box28022_14_gram39_right_eq : splitChild? row28022Orientation.signs box28022_14_gram39_run0 0 0 3 11 (-85200568347397) true = box28022_14_gram39_right := by decide +kernel

private def box28022_14_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_14_gram39_left.bind (run row28022Orientation.signs 2 0x90b1b031))).map Grid.toRows)
private def box28022_14_gram40_run0 : Option (Grid 12) := box28022_14_gram40_run0Rows.map Grid.ofRows
private theorem box28022_14_gram40_run0_eq : (box28022_14_gram39_left.bind (run row28022Orientation.signs 2 0x90b1b031)) = box28022_14_gram40_run0 := by decide +kernel

private theorem box28022_14_gram40_run : box28022_14_gram39_left.bind (run row28022Orientation.signs 2 0x90b1b031) = box28022_14_gram40_run0 :=
  box28022_14_gram40_run0_eq

def box28022_14_gram40 : Tree 12 := .close 2 0x90b1b031
private theorem box28022_14_gram40_checked : box28022_14_gram40.checkToFrom row28022Orientation.signs (fun _ => false) box28022_14_gram39_left = true :=
  Tree.checkToFrom_close_eq box28022_14_gram40_run (by decide +kernel)

private def box28022_14_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_14_gram39_right.bind (run row28022Orientation.signs 1 0xb031))).map Grid.toRows)
private def box28022_14_gram41_run0 : Option (Grid 12) := box28022_14_gram41_run0Rows.map Grid.ofRows
private theorem box28022_14_gram41_run0_eq : (box28022_14_gram39_right.bind (run row28022Orientation.signs 1 0xb031)) = box28022_14_gram41_run0 := by decide +kernel

private theorem box28022_14_gram41_run : box28022_14_gram39_right.bind (run row28022Orientation.signs 1 0xb031) = box28022_14_gram41_run0 :=
  box28022_14_gram41_run0_eq

def box28022_14_gram41 : Tree 12 := .close 1 0xb031
private theorem box28022_14_gram41_checked : box28022_14_gram41.checkToFrom row28022Orientation.signs (fun _ => false) box28022_14_gram39_right = true :=
  Tree.checkToFrom_close_eq box28022_14_gram41_run (by decide +kernel)

def box28022_14_gram39 : Tree 12 := .split 11 0xb0535341504154b1b4305410b04350b1b091b481b451 3 11 (-85200568347397) box28022_14_gram40 box28022_14_gram41
private theorem box28022_14_gram39_checked : box28022_14_gram39.checkToFrom row28022Orientation.signs (fun _ => false) box28022_14_gram38_left = true :=
  Tree.checkToFrom_split_eq box28022_14_gram39_run box28022_14_gram39_left_eq box28022_14_gram39_right_eq box28022_14_gram40_checked box28022_14_gram41_checked

private def box28022_14_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_14_gram38_right.bind (run row28022Orientation.signs 12 0xb451a140541063b9a053b691b0915091a64091b5a05395b1))).map Grid.toRows)
private def box28022_14_gram42_run0 : Option (Grid 12) := box28022_14_gram42_run0Rows.map Grid.ofRows
private theorem box28022_14_gram42_run0_eq : (box28022_14_gram38_right.bind (run row28022Orientation.signs 12 0xb451a140541063b9a053b691b0915091a64091b5a05395b1)) = box28022_14_gram42_run0 := by decide +kernel

private theorem box28022_14_gram42_run : box28022_14_gram38_right.bind (run row28022Orientation.signs 12 0xb451a140541063b9a053b691b0915091a64091b5a05395b1) = box28022_14_gram42_run0 :=
  box28022_14_gram42_run0_eq

private def box28022_14_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_14_gram42_run0 0 0 3 11 (-85200568347397) false).map Grid.toRows)
private def box28022_14_gram42_left : Option (Grid 12) := box28022_14_gram42_leftRows.map Grid.ofRows
private theorem box28022_14_gram42_left_eq : splitChild? row28022Orientation.signs box28022_14_gram42_run0 0 0 3 11 (-85200568347397) false = box28022_14_gram42_left := by decide +kernel

private def box28022_14_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_14_gram42_run0 0 0 3 11 (-85200568347397) true).map Grid.toRows)
private def box28022_14_gram42_right : Option (Grid 12) := box28022_14_gram42_rightRows.map Grid.ofRows
private theorem box28022_14_gram42_right_eq : splitChild? row28022Orientation.signs box28022_14_gram42_run0 0 0 3 11 (-85200568347397) true = box28022_14_gram42_right := by decide +kernel

private def box28022_14_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_14_gram42_left.bind (run row28022Orientation.signs 32 0x8691534165a46184a9b3ba53b05354b18691ba51a1956184a964b4938493a65395b165b160915341943165a461848493a653914354b1869163b498b394b3b493))).map Grid.toRows)
private def box28022_14_gram43_run0 : Option (Grid 12) := box28022_14_gram43_run0Rows.map Grid.ofRows
private theorem box28022_14_gram43_run0_eq : (box28022_14_gram42_left.bind (run row28022Orientation.signs 32 0x8691534165a46184a9b3ba53b05354b18691ba51a1956184a964b4938493a65395b165b160915341943165a461848493a653914354b1869163b498b394b3b493)) = box28022_14_gram43_run0 := by decide +kernel

private theorem box28022_14_gram43_run : box28022_14_gram42_left.bind (run row28022Orientation.signs 32 0x8691534165a46184a9b3ba53b05354b18691ba51a1956184a964b4938493a65395b165b160915341943165a461848493a653914354b1869163b498b394b3b493) = box28022_14_gram43_run0 :=
  box28022_14_gram43_run0_eq

private def box28022_14_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_14_gram43_run0 0 0 1 11 (104768552598834) false).map Grid.toRows)
private def box28022_14_gram43_left : Option (Grid 12) := box28022_14_gram43_leftRows.map Grid.ofRows
private theorem box28022_14_gram43_left_eq : splitChild? row28022Orientation.signs box28022_14_gram43_run0 0 0 1 11 (104768552598834) false = box28022_14_gram43_left := by decide +kernel

private def box28022_14_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_14_gram43_run0 0 0 1 11 (104768552598834) true).map Grid.toRows)
private def box28022_14_gram43_right : Option (Grid 12) := box28022_14_gram43_rightRows.map Grid.ofRows
private theorem box28022_14_gram43_right_eq : splitChild? row28022Orientation.signs box28022_14_gram43_run0 0 0 1 11 (104768552598834) true = box28022_14_gram43_right := by decide +kernel

private def box28022_14_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_14_gram43_left.bind (run row28022Orientation.signs 32 0x826186212160612021a982a7a28760b4a9b3ba53b053a29150919261826153412160a1b5a16560b465a4a964a86494b3a653b05395b165b154b150b1b691b091b451))).map Grid.toRows)
private def box28022_14_gram44_run0 : Option (Grid 12) := box28022_14_gram44_run0Rows.map Grid.ofRows
private theorem box28022_14_gram44_run0_eq : (box28022_14_gram43_left.bind (run row28022Orientation.signs 32 0x826186212160612021a982a7a28760b4a9b3ba53b053a29150919261826153412160a1b5a16560b465a4a964a86494b3a653b05395b165b154b150b1b691b091b451)) = box28022_14_gram44_run0 := by decide +kernel

private def box28022_14_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_14_gram44_run0.bind (run row28022Orientation.signs 1 0x8261))).map Grid.toRows)
private def box28022_14_gram44_run32 : Option (Grid 12) := box28022_14_gram44_run32Rows.map Grid.ofRows
private theorem box28022_14_gram44_run32_eq : (box28022_14_gram44_run0.bind (run row28022Orientation.signs 1 0x8261)) = box28022_14_gram44_run32 := by decide +kernel

private theorem box28022_14_gram44_run : box28022_14_gram43_left.bind (run row28022Orientation.signs 33 0x826186212160612021a982a7a28760b4a9b3ba53b053a29150919261826153412160a1b5a16560b465a4a964a86494b3a653b05395b165b154b150b1b691b091b451) = box28022_14_gram44_run32 :=
  run_from_eq row28022Orientation.signs 32 1 0x826186212160612021a982a7a28760b4a9b3ba53b053a29150919261826153412160a1b5a16560b465a4a964a86494b3a653b05395b165b154b150b1b691b091b451 box28022_14_gram44_run0_eq (box28022_14_gram44_run32_eq)

def box28022_14_gram44 : Tree 12 := .close 33 0x826186212160612021a982a7a28760b4a9b3ba53b053a29150919261826153412160a1b5a16560b465a4a964a86494b3a653b05395b165b154b150b1b691b091b451
private theorem box28022_14_gram44_checked : box28022_14_gram44.checkToFrom row28022Orientation.signs (fun _ => false) box28022_14_gram43_left = true :=
  Tree.checkToFrom_close_eq box28022_14_gram44_run (by decide +kernel)

private def box28022_14_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_14_gram43_right.bind (run row28022Orientation.signs 29 0x86212160612021a982a7a287a1b560b4ba64a964a864b4938493a95395b1b691a6918691a2916091926182619431216091b560b4b691b451b051))).map Grid.toRows)
private def box28022_14_gram45_run0 : Option (Grid 12) := box28022_14_gram45_run0Rows.map Grid.ofRows
private theorem box28022_14_gram45_run0_eq : (box28022_14_gram43_right.bind (run row28022Orientation.signs 29 0x86212160612021a982a7a287a1b560b4ba64a964a864b4938493a95395b1b691a6918691a2916091926182619431216091b560b4b691b451b051)) = box28022_14_gram45_run0 := by decide +kernel

private theorem box28022_14_gram45_run : box28022_14_gram43_right.bind (run row28022Orientation.signs 29 0x86212160612021a982a7a287a1b560b4ba64a964a864b4938493a95395b1b691a6918691a2916091926182619431216091b560b4b691b451b051) = box28022_14_gram45_run0 :=
  box28022_14_gram45_run0_eq

def box28022_14_gram45 : Tree 12 := .close 29 0x86212160612021a982a7a287a1b560b4ba64a964a864b4938493a95395b1b691a6918691a2916091926182619431216091b560b4b691b451b051
private theorem box28022_14_gram45_checked : box28022_14_gram45.checkToFrom row28022Orientation.signs (fun _ => false) box28022_14_gram43_right = true :=
  Tree.checkToFrom_close_eq box28022_14_gram45_run (by decide +kernel)

def box28022_14_gram43 : Tree 12 := .split 32 0x8691534165a46184a9b3ba53b05354b18691ba51a1956184a964b4938493a65395b165b160915341943165a461848493a653914354b1869163b498b394b3b493 1 11 (104768552598834) box28022_14_gram44 box28022_14_gram45
private theorem box28022_14_gram43_checked : box28022_14_gram43.checkToFrom row28022Orientation.signs (fun _ => false) box28022_14_gram42_left = true :=
  Tree.checkToFrom_split_eq box28022_14_gram43_run box28022_14_gram43_left_eq box28022_14_gram43_right_eq box28022_14_gram44_checked box28022_14_gram45_checked

private def box28022_14_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_14_gram42_right.bind (run row28022Orientation.signs 2 0xb053b031))).map Grid.toRows)
private def box28022_14_gram46_run0 : Option (Grid 12) := box28022_14_gram46_run0Rows.map Grid.ofRows
private theorem box28022_14_gram46_run0_eq : (box28022_14_gram42_right.bind (run row28022Orientation.signs 2 0xb053b031)) = box28022_14_gram46_run0 := by decide +kernel

private theorem box28022_14_gram46_run : box28022_14_gram42_right.bind (run row28022Orientation.signs 2 0xb053b031) = box28022_14_gram46_run0 :=
  box28022_14_gram46_run0_eq

def box28022_14_gram46 : Tree 12 := .close 2 0xb053b031
private theorem box28022_14_gram46_checked : box28022_14_gram46.checkToFrom row28022Orientation.signs (fun _ => false) box28022_14_gram42_right = true :=
  Tree.checkToFrom_close_eq box28022_14_gram46_run (by decide +kernel)

def box28022_14_gram42 : Tree 12 := .split 12 0xb451a140541063b9a053b691b0915091a64091b5a05395b1 3 11 (-85200568347397) box28022_14_gram43 box28022_14_gram46
private theorem box28022_14_gram42_checked : box28022_14_gram42.checkToFrom row28022Orientation.signs (fun _ => false) box28022_14_gram38_right = true :=
  Tree.checkToFrom_split_eq box28022_14_gram42_run box28022_14_gram42_left_eq box28022_14_gram42_right_eq box28022_14_gram43_checked box28022_14_gram46_checked

def box28022_14_gram38 : Tree 12 := .split 1 0xb083 1 11 (98640199369608) box28022_14_gram39 box28022_14_gram42
private theorem box28022_14_gram38_checked : box28022_14_gram38.checkToFrom row28022Orientation.signs (fun _ => false) box28022_14_gram24_right = true :=
  Tree.checkToFrom_split_eq box28022_14_gram38_run box28022_14_gram38_left_eq box28022_14_gram38_right_eq box28022_14_gram39_checked box28022_14_gram42_checked

def box28022_14_gram24 : Tree 12 := .split 4 0x54106591509195b1 3 11 (-96485009565134) box28022_14_gram25 box28022_14_gram38
private theorem box28022_14_gram24_checked : box28022_14_gram24.checkToFrom row28022Orientation.signs (fun _ => false) box28022_14_gram23_left = true :=
  Tree.checkToFrom_split_eq box28022_14_gram24_run box28022_14_gram24_left_eq box28022_14_gram24_right_eq box28022_14_gram25_checked box28022_14_gram38_checked

private def box28022_14_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_14_gram23_right.bind (run row28022Orientation.signs 32 0x612021a9a287a19560b4a964a864a654a953a65395b165b154b1b69186916591b0919261a951b45121608230b19563946184b493849354938093904395b1869160919831943191b5b19595b1b051))).map Grid.toRows)
private def box28022_14_gram47_run0 : Option (Grid 12) := box28022_14_gram47_run0Rows.map Grid.ofRows
private theorem box28022_14_gram47_run0_eq : (box28022_14_gram23_right.bind (run row28022Orientation.signs 32 0x612021a9a287a19560b4a964a864a654a953a65395b165b154b1b69186916591b0919261a951b45121608230b19563946184b493849354938093904395b1869160919831943191b5b19595b1b051)) = box28022_14_gram47_run0 := by decide +kernel

private def box28022_14_gram47_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_14_gram47_run0.bind (run row28022Orientation.signs 7 0x612021a9a287a19560b4a964a864))).map Grid.toRows)
private def box28022_14_gram47_run32 : Option (Grid 12) := box28022_14_gram47_run32Rows.map Grid.ofRows
private theorem box28022_14_gram47_run32_eq : (box28022_14_gram47_run0.bind (run row28022Orientation.signs 7 0x612021a9a287a19560b4a964a864)) = box28022_14_gram47_run32 := by decide +kernel

private theorem box28022_14_gram47_run : box28022_14_gram23_right.bind (run row28022Orientation.signs 39 0x612021a9a287a19560b4a964a864a654a953a65395b165b154b1b69186916591b0919261a951b45121608230b19563946184b493849354938093904395b1869160919831943191b5b19595b1b051) = box28022_14_gram47_run32 :=
  run_from_eq row28022Orientation.signs 32 7 0x612021a9a287a19560b4a964a864a654a953a65395b165b154b1b69186916591b0919261a951b45121608230b19563946184b493849354938093904395b1869160919831943191b5b19595b1b051 box28022_14_gram47_run0_eq (box28022_14_gram47_run32_eq)

def box28022_14_gram47 : Tree 12 := .close 39 0x612021a9a287a19560b4a964a864a654a953a65395b165b154b1b69186916591b0919261a951b45121608230b19563946184b493849354938093904395b1869160919831943191b5b19595b1b051
private theorem box28022_14_gram47_checked : box28022_14_gram47.checkToFrom row28022Orientation.signs (fun _ => false) box28022_14_gram23_right = true :=
  Tree.checkToFrom_close_eq box28022_14_gram47_run (by decide +kernel)

def box28022_14_gram23 : Tree 12 := .split 0 0x0 1 11 (110896905828060) box28022_14_gram24 box28022_14_gram47
private theorem box28022_14_gram23_checked : box28022_14_gram23.checkToFrom row28022Orientation.signs (fun _ => false) box28022_14_gram22_left = true :=
  Tree.checkToFrom_split_eq box28022_14_gram23_run box28022_14_gram23_left_eq box28022_14_gram23_right_eq box28022_14_gram24_checked box28022_14_gram47_checked

private def box28022_14_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_14_gram22_right.bind (run row28022Orientation.signs 9 0x98b3b39898b3b39898b3b39898b3b39898b3))).map Grid.toRows)
private def box28022_14_gram48_run0 : Option (Grid 12) := box28022_14_gram48_run0Rows.map Grid.ofRows
private theorem box28022_14_gram48_run0_eq : (box28022_14_gram22_right.bind (run row28022Orientation.signs 9 0x98b3b39898b3b39898b3b39898b3b39898b3)) = box28022_14_gram48_run0 := by decide +kernel

private theorem box28022_14_gram48_run : box28022_14_gram22_right.bind (run row28022Orientation.signs 9 0x98b3b39898b3b39898b3b39898b3b39898b3) = box28022_14_gram48_run0 :=
  box28022_14_gram48_run0_eq

def box28022_14_gram48 : Tree 12 := .close 9 0x98b3b39898b3b39898b3b39898b3b39898b3
private theorem box28022_14_gram48_checked : box28022_14_gram48.checkToFrom row28022Orientation.signs (fun _ => false) box28022_14_gram22_right = true :=
  Tree.checkToFrom_close_eq box28022_14_gram48_run (by decide +kernel)

def box28022_14_gram22 : Tree 12 := .split 1 0xb195 3 11 (-73916127129659) box28022_14_gram23 box28022_14_gram48
private theorem box28022_14_gram22_checked : box28022_14_gram22.checkToFrom row28022Orientation.signs (fun _ => false) box28022_14_gram10_right = true :=
  Tree.checkToFrom_split_eq box28022_14_gram22_run box28022_14_gram22_left_eq box28022_14_gram22_right_eq box28022_14_gram23_checked box28022_14_gram48_checked

def box28022_14_gram10 : Tree 12 := .split 1 0xb493 1 11 (86383492911157) box28022_14_gram11 box28022_14_gram22
private theorem box28022_14_gram10_checked : box28022_14_gram10.checkToFrom row28022Orientation.signs (fun _ => false) box28022_14_gram0_right = true :=
  Tree.checkToFrom_split_eq box28022_14_gram10_run box28022_14_gram10_left_eq box28022_14_gram10_right_eq box28022_14_gram11_checked box28022_14_gram22_checked

def box28022_14_gram0 : Tree 12 := .split 7 0xa953a153a053a043869186406340 3 11 (-119053892000608) box28022_14_gram1 box28022_14_gram10
private theorem box28022_14_gram0_checked : box28022_14_gram0.checkToFrom row28022Orientation.signs (fun _ => false) box28022_14_start = true :=
  Tree.checkToFrom_split_eq box28022_14_gram0_run box28022_14_gram0_left_eq box28022_14_gram0_right_eq box28022_14_gram1_checked box28022_14_gram10_checked

def box28022_14 : CoherenceTree 12 := .box box28022_14_gram0

theorem box28022_14_checked : box28022_14.withAngles row28022Pattern row28022Orientation.signs row28022Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row28022Pattern) (s := row28022Orientation.signs) (cuts := row28022Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box28022_14_gram0)
    box28022_14_start_eq box28022_14_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
