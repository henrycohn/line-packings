module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box02.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box02.Bounds

/-! # Gram checks for row 27919 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27919_2_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_2_gram27_right.bind (run row27919Orientation.signs 3 0x854171545471))).map Grid.toRows)
private def box27919_2_gram97_run0 : Option (Grid 12) := box27919_2_gram97_run0Rows.map Grid.ofRows
private theorem box27919_2_gram97_run0_eq : (box27919_2_gram27_right.bind (run row27919Orientation.signs 3 0x854171545471)) = box27919_2_gram97_run0 := by decide +kernel

private theorem box27919_2_gram97_run : box27919_2_gram27_right.bind (run row27919Orientation.signs 3 0x854171545471) = box27919_2_gram97_run0 :=
  box27919_2_gram97_run0_eq

private def box27919_2_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_2_gram97_run0 0 0 3 7 (63039195157742) false).map Grid.toRows)
private def box27919_2_gram97_left : Option (Grid 12) := box27919_2_gram97_leftRows.map Grid.ofRows
private theorem box27919_2_gram97_left_eq : splitChild? row27919Orientation.signs box27919_2_gram97_run0 0 0 3 7 (63039195157742) false = box27919_2_gram97_left := by decide +kernel

private def box27919_2_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_2_gram97_run0 0 0 3 7 (63039195157742) true).map Grid.toRows)
private def box27919_2_gram97_right : Option (Grid 12) := box27919_2_gram97_rightRows.map Grid.ofRows
private theorem box27919_2_gram97_right_eq : splitChild? row27919Orientation.signs box27919_2_gram97_run0 0 0 3 7 (63039195157742) true = box27919_2_gram97_right := by decide +kernel

private def box27919_2_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_2_gram97_left.bind (run row27919Orientation.signs 21 0x945032507154905354715341504140317154547143719740715454717031945043757154547150717031))).map Grid.toRows)
private def box27919_2_gram98_run0 : Option (Grid 12) := box27919_2_gram98_run0Rows.map Grid.ofRows
private theorem box27919_2_gram98_run0_eq : (box27919_2_gram97_left.bind (run row27919Orientation.signs 21 0x945032507154905354715341504140317154547143719740715454717031945043757154547150717031)) = box27919_2_gram98_run0 := by decide +kernel

private theorem box27919_2_gram98_run : box27919_2_gram97_left.bind (run row27919Orientation.signs 21 0x945032507154905354715341504140317154547143719740715454717031945043757154547150717031) = box27919_2_gram98_run0 :=
  box27919_2_gram98_run0_eq

private def box27919_2_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_2_gram98_run0 0 0 3 7 (39396362540814) false).map Grid.toRows)
private def box27919_2_gram98_left : Option (Grid 12) := box27919_2_gram98_leftRows.map Grid.ofRows
private theorem box27919_2_gram98_left_eq : splitChild? row27919Orientation.signs box27919_2_gram98_run0 0 0 3 7 (39396362540814) false = box27919_2_gram98_left := by decide +kernel

private def box27919_2_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_2_gram98_run0 0 0 3 7 (39396362540814) true).map Grid.toRows)
private def box27919_2_gram98_right : Option (Grid 12) := box27919_2_gram98_rightRows.map Grid.ofRows
private theorem box27919_2_gram98_right_eq : splitChild? row27919Orientation.signs box27919_2_gram98_run0 0 0 3 7 (39396362540814) true = box27919_2_gram98_right := by decide +kernel

private def box27919_2_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_2_gram98_left.bind (run row27919Orientation.signs 9 0x32a5a395a574a791a1945273917397535371))).map Grid.toRows)
private def box27919_2_gram99_run0 : Option (Grid 12) := box27919_2_gram99_run0Rows.map Grid.ofRows
private theorem box27919_2_gram99_run0_eq : (box27919_2_gram98_left.bind (run row27919Orientation.signs 9 0x32a5a395a574a791a1945273917397535371)) = box27919_2_gram99_run0 := by decide +kernel

private theorem box27919_2_gram99_run : box27919_2_gram98_left.bind (run row27919Orientation.signs 9 0x32a5a395a574a791a1945273917397535371) = box27919_2_gram99_run0 :=
  box27919_2_gram99_run0_eq

def box27919_2_gram99 : Tree 12 := .close 9 0x32a5a395a574a791a1945273917397535371
private theorem box27919_2_gram99_checked : box27919_2_gram99.checkToFrom row27919Orientation.signs (fun _ => false) box27919_2_gram98_left = true :=
  Tree.checkToFrom_close_eq box27919_2_gram99_run (by decide +kernel)

private def box27919_2_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_2_gram98_right.bind (run row27919Orientation.signs 13 0x312032a5a395a5745273a7915341a19491732173975353714371))).map Grid.toRows)
private def box27919_2_gram100_run0 : Option (Grid 12) := box27919_2_gram100_run0Rows.map Grid.ofRows
private theorem box27919_2_gram100_run0_eq : (box27919_2_gram98_right.bind (run row27919Orientation.signs 13 0x312032a5a395a5745273a7915341a19491732173975353714371)) = box27919_2_gram100_run0 := by decide +kernel

private theorem box27919_2_gram100_run : box27919_2_gram98_right.bind (run row27919Orientation.signs 13 0x312032a5a395a5745273a7915341a19491732173975353714371) = box27919_2_gram100_run0 :=
  box27919_2_gram100_run0_eq

def box27919_2_gram100 : Tree 12 := .close 13 0x312032a5a395a5745273a7915341a19491732173975353714371
private theorem box27919_2_gram100_checked : box27919_2_gram100.checkToFrom row27919Orientation.signs (fun _ => false) box27919_2_gram98_right = true :=
  Tree.checkToFrom_close_eq box27919_2_gram100_run (by decide +kernel)

def box27919_2_gram98 : Tree 12 := .split 21 0x945032507154905354715341504140317154547143719740715454717031945043757154547150717031 3 7 (39396362540814) box27919_2_gram99 box27919_2_gram100
private theorem box27919_2_gram98_checked : box27919_2_gram98.checkToFrom row27919Orientation.signs (fun _ => false) box27919_2_gram97_left = true :=
  Tree.checkToFrom_split_eq box27919_2_gram98_run box27919_2_gram98_left_eq box27919_2_gram98_right_eq box27919_2_gram99_checked box27919_2_gram100_checked

private def box27919_2_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_2_gram97_right.bind (run row27919Orientation.signs 15 0x715454718271703171545471715454717154547143757154978354715371))).map Grid.toRows)
private def box27919_2_gram101_run0 : Option (Grid 12) := box27919_2_gram101_run0Rows.map Grid.ofRows
private theorem box27919_2_gram101_run0_eq : (box27919_2_gram97_right.bind (run row27919Orientation.signs 15 0x715454718271703171545471715454717154547143757154978354715371)) = box27919_2_gram101_run0 := by decide +kernel

private theorem box27919_2_gram101_run : box27919_2_gram97_right.bind (run row27919Orientation.signs 15 0x715454718271703171545471715454717154547143757154978354715371) = box27919_2_gram101_run0 :=
  box27919_2_gram101_run0_eq

private def box27919_2_gram101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_2_gram101_run0 0 0 3 7 (86682027774670) false).map Grid.toRows)
private def box27919_2_gram101_left : Option (Grid 12) := box27919_2_gram101_leftRows.map Grid.ofRows
private theorem box27919_2_gram101_left_eq : splitChild? row27919Orientation.signs box27919_2_gram101_run0 0 0 3 7 (86682027774670) false = box27919_2_gram101_left := by decide +kernel

private def box27919_2_gram101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_2_gram101_run0 0 0 3 7 (86682027774670) true).map Grid.toRows)
private def box27919_2_gram101_right : Option (Grid 12) := box27919_2_gram101_rightRows.map Grid.ofRows
private theorem box27919_2_gram101_right_eq : splitChild? row27919Orientation.signs box27919_2_gram101_run0 0 0 3 7 (86682027774670) true = box27919_2_gram101_right := by decide +kernel

private def box27919_2_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_2_gram101_left.bind (run row27919Orientation.signs 1 0x5371))).map Grid.toRows)
private def box27919_2_gram102_run0 : Option (Grid 12) := box27919_2_gram102_run0Rows.map Grid.ofRows
private theorem box27919_2_gram102_run0_eq : (box27919_2_gram101_left.bind (run row27919Orientation.signs 1 0x5371)) = box27919_2_gram102_run0 := by decide +kernel

private theorem box27919_2_gram102_run : box27919_2_gram101_left.bind (run row27919Orientation.signs 1 0x5371) = box27919_2_gram102_run0 :=
  box27919_2_gram102_run0_eq

private def box27919_2_gram102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_2_gram102_run0 0 0 3 7 (74860611466206) false).map Grid.toRows)
private def box27919_2_gram102_left : Option (Grid 12) := box27919_2_gram102_leftRows.map Grid.ofRows
private theorem box27919_2_gram102_left_eq : splitChild? row27919Orientation.signs box27919_2_gram102_run0 0 0 3 7 (74860611466206) false = box27919_2_gram102_left := by decide +kernel

private def box27919_2_gram102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_2_gram102_run0 0 0 3 7 (74860611466206) true).map Grid.toRows)
private def box27919_2_gram102_right : Option (Grid 12) := box27919_2_gram102_rightRows.map Grid.ofRows
private theorem box27919_2_gram102_right_eq : splitChild? row27919Orientation.signs box27919_2_gram102_run0 0 0 3 7 (74860611466206) true = box27919_2_gram102_right := by decide +kernel

private def box27919_2_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_2_gram102_left.bind (run row27919Orientation.signs 16 0x32a5a395a5745273a79153413250a19452739173975394534371507170313270))).map Grid.toRows)
private def box27919_2_gram103_run0 : Option (Grid 12) := box27919_2_gram103_run0Rows.map Grid.ofRows
private theorem box27919_2_gram103_run0_eq : (box27919_2_gram102_left.bind (run row27919Orientation.signs 16 0x32a5a395a5745273a79153413250a19452739173975394534371507170313270)) = box27919_2_gram103_run0 := by decide +kernel

private theorem box27919_2_gram103_run : box27919_2_gram102_left.bind (run row27919Orientation.signs 16 0x32a5a395a5745273a79153413250a19452739173975394534371507170313270) = box27919_2_gram103_run0 :=
  box27919_2_gram103_run0_eq

def box27919_2_gram103 : Tree 12 := .close 16 0x32a5a395a5745273a79153413250a19452739173975394534371507170313270
private theorem box27919_2_gram103_checked : box27919_2_gram103.checkToFrom row27919Orientation.signs (fun _ => false) box27919_2_gram102_left = true :=
  Tree.checkToFrom_close_eq box27919_2_gram103_run (by decide +kernel)

private def box27919_2_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_2_gram102_right.bind (run row27919Orientation.signs 12 0x32a5a395a574a7913270a194917397539453537143717031))).map Grid.toRows)
private def box27919_2_gram104_run0 : Option (Grid 12) := box27919_2_gram104_run0Rows.map Grid.ofRows
private theorem box27919_2_gram104_run0_eq : (box27919_2_gram102_right.bind (run row27919Orientation.signs 12 0x32a5a395a574a7913270a194917397539453537143717031)) = box27919_2_gram104_run0 := by decide +kernel

private theorem box27919_2_gram104_run : box27919_2_gram102_right.bind (run row27919Orientation.signs 12 0x32a5a395a574a7913270a194917397539453537143717031) = box27919_2_gram104_run0 :=
  box27919_2_gram104_run0_eq

def box27919_2_gram104 : Tree 12 := .close 12 0x32a5a395a574a7913270a194917397539453537143717031
private theorem box27919_2_gram104_checked : box27919_2_gram104.checkToFrom row27919Orientation.signs (fun _ => false) box27919_2_gram102_right = true :=
  Tree.checkToFrom_close_eq box27919_2_gram104_run (by decide +kernel)

def box27919_2_gram102 : Tree 12 := .split 1 0x5371 3 7 (74860611466206) box27919_2_gram103 box27919_2_gram104
private theorem box27919_2_gram102_checked : box27919_2_gram102.checkToFrom row27919Orientation.signs (fun _ => false) box27919_2_gram101_left = true :=
  Tree.checkToFrom_split_eq box27919_2_gram102_run box27919_2_gram102_left_eq box27919_2_gram102_right_eq box27919_2_gram103_checked box27919_2_gram104_checked

private def box27919_2_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_2_gram101_right.bind (run row27919Orientation.signs 32 0x706276327683708360828062827121806340638464826082806276816481608163716021618282714271218061b5b175658282712180b785857184718271403121806184827381732173807342536072437170313270))).map Grid.toRows)
private def box27919_2_gram105_run0 : Option (Grid 12) := box27919_2_gram105_run0Rows.map Grid.ofRows
private theorem box27919_2_gram105_run0_eq : (box27919_2_gram101_right.bind (run row27919Orientation.signs 32 0x706276327683708360828062827121806340638464826082806276816481608163716021618282714271218061b5b175658282712180b785857184718271403121806184827381732173807342536072437170313270)) = box27919_2_gram105_run0 := by decide +kernel

private def box27919_2_gram105_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_2_gram105_run0.bind (run row27919Orientation.signs 11 0x70627632768370836082806282712180634063846482))).map Grid.toRows)
private def box27919_2_gram105_run32 : Option (Grid 12) := box27919_2_gram105_run32Rows.map Grid.ofRows
private theorem box27919_2_gram105_run32_eq : (box27919_2_gram105_run0.bind (run row27919Orientation.signs 11 0x70627632768370836082806282712180634063846482)) = box27919_2_gram105_run32 := by decide +kernel

private theorem box27919_2_gram105_run : box27919_2_gram101_right.bind (run row27919Orientation.signs 43 0x706276327683708360828062827121806340638464826082806276816481608163716021618282714271218061b5b175658282712180b785857184718271403121806184827381732173807342536072437170313270) = box27919_2_gram105_run32 :=
  run_from_eq row27919Orientation.signs 32 11 0x706276327683708360828062827121806340638464826082806276816481608163716021618282714271218061b5b175658282712180b785857184718271403121806184827381732173807342536072437170313270 box27919_2_gram105_run0_eq (box27919_2_gram105_run32_eq)

def box27919_2_gram105 : Tree 12 := .close 43 0x706276327683708360828062827121806340638464826082806276816481608163716021618282714271218061b5b175658282712180b785857184718271403121806184827381732173807342536072437170313270
private theorem box27919_2_gram105_checked : box27919_2_gram105.checkToFrom row27919Orientation.signs (fun _ => false) box27919_2_gram101_right = true :=
  Tree.checkToFrom_close_eq box27919_2_gram105_run (by decide +kernel)

def box27919_2_gram101 : Tree 12 := .split 15 0x715454718271703171545471715454717154547143757154978354715371 3 7 (86682027774670) box27919_2_gram102 box27919_2_gram105
private theorem box27919_2_gram101_checked : box27919_2_gram101.checkToFrom row27919Orientation.signs (fun _ => false) box27919_2_gram97_right = true :=
  Tree.checkToFrom_split_eq box27919_2_gram101_run box27919_2_gram101_left_eq box27919_2_gram101_right_eq box27919_2_gram102_checked box27919_2_gram105_checked

def box27919_2_gram97 : Tree 12 := .split 3 0x854171545471 3 7 (63039195157742) box27919_2_gram98 box27919_2_gram101
theorem box27919_2_gram97_checked : box27919_2_gram97.checkToFrom row27919Orientation.signs (fun _ => false) box27919_2_gram27_right = true :=
  Tree.checkToFrom_split_eq box27919_2_gram97_run box27919_2_gram97_left_eq box27919_2_gram97_right_eq box27919_2_gram98_checked box27919_2_gram101_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
