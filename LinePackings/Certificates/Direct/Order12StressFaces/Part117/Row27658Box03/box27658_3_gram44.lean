module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box03.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box03.Bounds

/-! # Gram checks for row 27658 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27658_3_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_3_gram24_right.bind (run row27658Orientation.signs 5 0xb083b384435080715071))).map Grid.toRows)
private def box27658_3_gram44_run0 : Option (Grid 12) := box27658_3_gram44_run0Rows.map Grid.ofRows
private theorem box27658_3_gram44_run0_eq : (box27658_3_gram24_right.bind (run row27658Orientation.signs 5 0xb083b384435080715071)) = box27658_3_gram44_run0 := by decide +kernel

private theorem box27658_3_gram44_run : box27658_3_gram24_right.bind (run row27658Orientation.signs 5 0xb083b384435080715071) = box27658_3_gram44_run0 :=
  box27658_3_gram44_run0_eq

private def box27658_3_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_3_gram44_run0 0 0 1 7 (-115953165081649) false).map Grid.toRows)
private def box27658_3_gram44_left : Option (Grid 12) := box27658_3_gram44_leftRows.map Grid.ofRows
private theorem box27658_3_gram44_left_eq : splitChild? row27658Orientation.signs box27658_3_gram44_run0 0 0 1 7 (-115953165081649) false = box27658_3_gram44_left := by decide +kernel

private def box27658_3_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_3_gram44_run0 0 0 1 7 (-115953165081649) true).map Grid.toRows)
private def box27658_3_gram44_right : Option (Grid 12) := box27658_3_gram44_rightRows.map Grid.ofRows
private theorem box27658_3_gram44_right_eq : splitChild? row27658Orientation.signs box27658_3_gram44_run0 0 0 1 7 (-115953165081649) true = box27658_3_gram44_right := by decide +kernel

private def box27658_3_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_3_gram44_left.bind (run row27658Orientation.signs 32 0xa653a352a261534132704350731065baa3b9a9b6b6a54375a165b593957365735273617321737632405153415041703140313270954071307310b384547143715071407170317310))).map Grid.toRows)
private def box27658_3_gram45_run0 : Option (Grid 12) := box27658_3_gram45_run0Rows.map Grid.ofRows
private theorem box27658_3_gram45_run0_eq : (box27658_3_gram44_left.bind (run row27658Orientation.signs 32 0xa653a352a261534132704350731065baa3b9a9b6b6a54375a165b593957365735273617321737632405153415041703140313270954071307310b384547143715071407170317310)) = box27658_3_gram45_run0 := by decide +kernel

private def box27658_3_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_3_gram45_run0.bind (run row27658Orientation.signs 4 0xa653a352a2615341))).map Grid.toRows)
private def box27658_3_gram45_run32 : Option (Grid 12) := box27658_3_gram45_run32Rows.map Grid.ofRows
private theorem box27658_3_gram45_run32_eq : (box27658_3_gram45_run0.bind (run row27658Orientation.signs 4 0xa653a352a2615341)) = box27658_3_gram45_run32 := by decide +kernel

private theorem box27658_3_gram45_run : box27658_3_gram44_left.bind (run row27658Orientation.signs 36 0xa653a352a261534132704350731065baa3b9a9b6b6a54375a165b593957365735273617321737632405153415041703140313270954071307310b384547143715071407170317310) = box27658_3_gram45_run32 :=
  run_from_eq row27658Orientation.signs 32 4 0xa653a352a261534132704350731065baa3b9a9b6b6a54375a165b593957365735273617321737632405153415041703140313270954071307310b384547143715071407170317310 box27658_3_gram45_run0_eq (box27658_3_gram45_run32_eq)

def box27658_3_gram45 : Tree 12 := .close 36 0xa653a352a261534132704350731065baa3b9a9b6b6a54375a165b593957365735273617321737632405153415041703140313270954071307310b384547143715071407170317310
private theorem box27658_3_gram45_checked : box27658_3_gram45.checkToFrom row27658Orientation.signs (fun _ => false) box27658_3_gram44_left = true :=
  Tree.checkToFrom_close_eq box27658_3_gram45_run (by decide +kernel)

private def box27658_3_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_3_gram44_right.bind (run row27658Orientation.signs 15 0xb5409540b384905353414031435095408541504140314350547143715071))).map Grid.toRows)
private def box27658_3_gram46_run0 : Option (Grid 12) := box27658_3_gram46_run0Rows.map Grid.ofRows
private theorem box27658_3_gram46_run0_eq : (box27658_3_gram44_right.bind (run row27658Orientation.signs 15 0xb5409540b384905353414031435095408541504140314350547143715071)) = box27658_3_gram46_run0 := by decide +kernel

private theorem box27658_3_gram46_run : box27658_3_gram44_right.bind (run row27658Orientation.signs 15 0xb5409540b384905353414031435095408541504140314350547143715071) = box27658_3_gram46_run0 :=
  box27658_3_gram46_run0_eq

private def box27658_3_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_3_gram46_run0 0 0 0 7 (99269610860842) false).map Grid.toRows)
private def box27658_3_gram46_left : Option (Grid 12) := box27658_3_gram46_leftRows.map Grid.ofRows
private theorem box27658_3_gram46_left_eq : splitChild? row27658Orientation.signs box27658_3_gram46_run0 0 0 0 7 (99269610860842) false = box27658_3_gram46_left := by decide +kernel

private def box27658_3_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_3_gram46_run0 0 0 0 7 (99269610860842) true).map Grid.toRows)
private def box27658_3_gram46_right : Option (Grid 12) := box27658_3_gram46_rightRows.map Grid.ofRows
private theorem box27658_3_gram46_right_eq : splitChild? row27658Orientation.signs box27658_3_gram46_run0 0 0 0 7 (99269610860842) true = box27658_3_gram46_right := by decide +kernel

private def box27658_3_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_3_gram46_left.bind (run row27658Orientation.signs 12 0x507353414031954061732173507361727632437132707310))).map Grid.toRows)
private def box27658_3_gram47_run0 : Option (Grid 12) := box27658_3_gram47_run0Rows.map Grid.ofRows
private theorem box27658_3_gram47_run0_eq : (box27658_3_gram46_left.bind (run row27658Orientation.signs 12 0x507353414031954061732173507361727632437132707310)) = box27658_3_gram47_run0 := by decide +kernel

private theorem box27658_3_gram47_run : box27658_3_gram46_left.bind (run row27658Orientation.signs 12 0x507353414031954061732173507361727632437132707310) = box27658_3_gram47_run0 :=
  box27658_3_gram47_run0_eq

private def box27658_3_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_3_gram47_run0 0 0 1 7 (-109898800392326) false).map Grid.toRows)
private def box27658_3_gram47_left : Option (Grid 12) := box27658_3_gram47_leftRows.map Grid.ofRows
private theorem box27658_3_gram47_left_eq : splitChild? row27658Orientation.signs box27658_3_gram47_run0 0 0 1 7 (-109898800392326) false = box27658_3_gram47_left := by decide +kernel

private def box27658_3_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_3_gram47_run0 0 0 1 7 (-109898800392326) true).map Grid.toRows)
private def box27658_3_gram47_right : Option (Grid 12) := box27658_3_gram47_rightRows.map Grid.ofRows
private theorem box27658_3_gram47_right_eq : splitChild? row27658Orientation.signs box27658_3_gram47_run0 0 0 1 7 (-109898800392326) true = box27658_3_gram47_right := by decide +kernel

private def box27658_3_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_3_gram47_left.bind (run row27658Orientation.signs 32 0xa26565a3a2536532a351a3b9a9b6b6a5a165b5936573527361325341954065bab584b384b593617321735073905376328571847154714371507140715341437032707310))).map Grid.toRows)
private def box27658_3_gram48_run0 : Option (Grid 12) := box27658_3_gram48_run0Rows.map Grid.ofRows
private theorem box27658_3_gram48_run0_eq : (box27658_3_gram47_left.bind (run row27658Orientation.signs 32 0xa26565a3a2536532a351a3b9a9b6b6a5a165b5936573527361325341954065bab584b384b593617321735073905376328571847154714371507140715341437032707310)) = box27658_3_gram48_run0 := by decide +kernel

private def box27658_3_gram48_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_3_gram48_run0.bind (run row27658Orientation.signs 2 0xa26565a3))).map Grid.toRows)
private def box27658_3_gram48_run32 : Option (Grid 12) := box27658_3_gram48_run32Rows.map Grid.ofRows
private theorem box27658_3_gram48_run32_eq : (box27658_3_gram48_run0.bind (run row27658Orientation.signs 2 0xa26565a3)) = box27658_3_gram48_run32 := by decide +kernel

private theorem box27658_3_gram48_run : box27658_3_gram47_left.bind (run row27658Orientation.signs 34 0xa26565a3a2536532a351a3b9a9b6b6a5a165b5936573527361325341954065bab584b384b593617321735073905376328571847154714371507140715341437032707310) = box27658_3_gram48_run32 :=
  run_from_eq row27658Orientation.signs 32 2 0xa26565a3a2536532a351a3b9a9b6b6a5a165b5936573527361325341954065bab584b384b593617321735073905376328571847154714371507140715341437032707310 box27658_3_gram48_run0_eq (box27658_3_gram48_run32_eq)

def box27658_3_gram48 : Tree 12 := .close 34 0xa26565a3a2536532a351a3b9a9b6b6a5a165b5936573527361325341954065bab584b384b593617321735073905376328571847154714371507140715341437032707310
private theorem box27658_3_gram48_checked : box27658_3_gram48.checkToFrom row27658Orientation.signs (fun _ => false) box27658_3_gram47_left = true :=
  Tree.checkToFrom_close_eq box27658_3_gram48_run (by decide +kernel)

private def box27658_3_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_3_gram47_right.bind (run row27658Orientation.signs 32 0x926565a3a3529270a3b9a9b6b6a5b593a2639053b352a352a321b29065baa3b9a9b6a296b6a5b2a5b593a152a351927097409540a9b6a296b6a5a165b5939053613292709740954065baa9b6b6a52174b593905365324270954065bab084b5935273905342515341504140319540b38490538471547143715071))).map Grid.toRows)
private def box27658_3_gram49_run0 : Option (Grid 12) := box27658_3_gram49_run0Rows.map Grid.ofRows
private theorem box27658_3_gram49_run0_eq : (box27658_3_gram47_right.bind (run row27658Orientation.signs 32 0x926565a3a3529270a3b9a9b6b6a5b593a2639053b352a352a321b29065baa3b9a9b6a296b6a5b2a5b593a152a351927097409540a9b6a296b6a5a165b5939053613292709740954065baa9b6b6a52174b593905365324270954065bab084b5935273905342515341504140319540b38490538471547143715071)) = box27658_3_gram49_run0 := by decide +kernel

private def box27658_3_gram49_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_3_gram49_run0.bind (run row27658Orientation.signs 29 0x926565a3a3529270a3b9a9b6b6a5b593a2639053b352a352a321b29065baa3b9a9b6a296b6a5b2a5b593a152a351927097409540a9b6a296b6a5))).map Grid.toRows)
private def box27658_3_gram49_run32 : Option (Grid 12) := box27658_3_gram49_run32Rows.map Grid.ofRows
private theorem box27658_3_gram49_run32_eq : (box27658_3_gram49_run0.bind (run row27658Orientation.signs 29 0x926565a3a3529270a3b9a9b6b6a5b593a2639053b352a352a321b29065baa3b9a9b6a296b6a5b2a5b593a152a351927097409540a9b6a296b6a5)) = box27658_3_gram49_run32 := by decide +kernel

private theorem box27658_3_gram49_run : box27658_3_gram47_right.bind (run row27658Orientation.signs 61 0x926565a3a3529270a3b9a9b6b6a5b593a2639053b352a352a321b29065baa3b9a9b6a296b6a5b2a5b593a152a351927097409540a9b6a296b6a5a165b5939053613292709740954065baa9b6b6a52174b593905365324270954065bab084b5935273905342515341504140319540b38490538471547143715071) = box27658_3_gram49_run32 :=
  run_from_eq row27658Orientation.signs 32 29 0x926565a3a3529270a3b9a9b6b6a5b593a2639053b352a352a321b29065baa3b9a9b6a296b6a5b2a5b593a152a351927097409540a9b6a296b6a5a165b5939053613292709740954065baa9b6b6a52174b593905365324270954065bab084b5935273905342515341504140319540b38490538471547143715071 box27658_3_gram49_run0_eq (box27658_3_gram49_run32_eq)

def box27658_3_gram49 : Tree 12 := .close 61 0x926565a3a3529270a3b9a9b6b6a5b593a2639053b352a352a321b29065baa3b9a9b6a296b6a5b2a5b593a152a351927097409540a9b6a296b6a5a165b5939053613292709740954065baa9b6b6a52174b593905365324270954065bab084b5935273905342515341504140319540b38490538471547143715071
private theorem box27658_3_gram49_checked : box27658_3_gram49.checkToFrom row27658Orientation.signs (fun _ => false) box27658_3_gram47_right = true :=
  Tree.checkToFrom_close_eq box27658_3_gram49_run (by decide +kernel)

def box27658_3_gram47 : Tree 12 := .split 12 0x507353414031954061732173507361727632437132707310 1 7 (-109898800392326) box27658_3_gram48 box27658_3_gram49
private theorem box27658_3_gram47_checked : box27658_3_gram47.checkToFrom row27658Orientation.signs (fun _ => false) box27658_3_gram46_left = true :=
  Tree.checkToFrom_split_eq box27658_3_gram47_run box27658_3_gram47_left_eq box27658_3_gram47_right_eq box27658_3_gram48_checked box27658_3_gram49_checked

private def box27658_3_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_3_gram46_right.bind (run row27658Orientation.signs 32 0x21b8b287b2a5b1a5a175b5935273b763a763a263a753a752a352a261a351534182709540a3b9a9b6b6a54375a165b384b184b593b1936573527391736173217390539143a152763243718071507140715341437032707310))).map Grid.toRows)
private def box27658_3_gram50_run0 : Option (Grid 12) := box27658_3_gram50_run0Rows.map Grid.ofRows
private theorem box27658_3_gram50_run0_eq : (box27658_3_gram46_right.bind (run row27658Orientation.signs 32 0x21b8b287b2a5b1a5a175b5935273b763a763a263a753a752a352a261a351534182709540a3b9a9b6b6a54375a165b384b184b593b1936573527391736173217390539143a152763243718071507140715341437032707310)) = box27658_3_gram50_run0 := by decide +kernel

private def box27658_3_gram50_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_3_gram50_run0.bind (run row27658Orientation.signs 12 0x21b8b287b2a5b1a5a175b5935273b763a763a263a753a752))).map Grid.toRows)
private def box27658_3_gram50_run32 : Option (Grid 12) := box27658_3_gram50_run32Rows.map Grid.ofRows
private theorem box27658_3_gram50_run32_eq : (box27658_3_gram50_run0.bind (run row27658Orientation.signs 12 0x21b8b287b2a5b1a5a175b5935273b763a763a263a753a752)) = box27658_3_gram50_run32 := by decide +kernel

private theorem box27658_3_gram50_run : box27658_3_gram46_right.bind (run row27658Orientation.signs 44 0x21b8b287b2a5b1a5a175b5935273b763a763a263a753a752a352a261a351534182709540a3b9a9b6b6a54375a165b384b184b593b1936573527391736173217390539143a152763243718071507140715341437032707310) = box27658_3_gram50_run32 :=
  run_from_eq row27658Orientation.signs 32 12 0x21b8b287b2a5b1a5a175b5935273b763a763a263a753a752a352a261a351534182709540a3b9a9b6b6a54375a165b384b184b593b1936573527391736173217390539143a152763243718071507140715341437032707310 box27658_3_gram50_run0_eq (box27658_3_gram50_run32_eq)

def box27658_3_gram50 : Tree 12 := .close 44 0x21b8b287b2a5b1a5a175b5935273b763a763a263a753a752a352a261a351534182709540a3b9a9b6b6a54375a165b384b184b593b1936573527391736173217390539143a152763243718071507140715341437032707310
private theorem box27658_3_gram50_checked : box27658_3_gram50.checkToFrom row27658Orientation.signs (fun _ => false) box27658_3_gram46_right = true :=
  Tree.checkToFrom_close_eq box27658_3_gram50_run (by decide +kernel)

def box27658_3_gram46 : Tree 12 := .split 15 0xb5409540b384905353414031435095408541504140314350547143715071 0 7 (99269610860842) box27658_3_gram47 box27658_3_gram50
private theorem box27658_3_gram46_checked : box27658_3_gram46.checkToFrom row27658Orientation.signs (fun _ => false) box27658_3_gram44_right = true :=
  Tree.checkToFrom_split_eq box27658_3_gram46_run box27658_3_gram46_left_eq box27658_3_gram46_right_eq box27658_3_gram47_checked box27658_3_gram50_checked

def box27658_3_gram44 : Tree 12 := .split 5 0xb083b384435080715071 1 7 (-115953165081649) box27658_3_gram45 box27658_3_gram46
theorem box27658_3_gram44_checked : box27658_3_gram44.checkToFrom row27658Orientation.signs (fun _ => false) box27658_3_gram24_right = true :=
  Tree.checkToFrom_split_eq box27658_3_gram44_run box27658_3_gram44_left_eq box27658_3_gram44_right_eq box27658_3_gram45_checked box27658_3_gram46_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
