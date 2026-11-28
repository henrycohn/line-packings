module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27654Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27654Box11.Bounds

/-! # Gram checks for row 27654 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27654_11_gram2_run : box27654_11_gram1_left.bind (run row27654Orientation.signs 0 0x0) = box27654_11_gram1_left :=
  run_from_zero row27654Orientation.signs 0 box27654_11_gram1_left

private def box27654_11_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_11_gram1_left 0 0 0 7 (75835771240165) false).map Grid.toRows)
private def box27654_11_gram2_left : Option (Grid 12) := box27654_11_gram2_leftRows.map Grid.ofRows
private theorem box27654_11_gram2_left_eq : splitChild? row27654Orientation.signs box27654_11_gram1_left 0 0 0 7 (75835771240165) false = box27654_11_gram2_left := by decide +kernel

private def box27654_11_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_11_gram1_left 0 0 0 7 (75835771240165) true).map Grid.toRows)
private def box27654_11_gram2_right : Option (Grid 12) := box27654_11_gram2_rightRows.map Grid.ofRows
private theorem box27654_11_gram2_right_eq : splitChild? row27654Orientation.signs box27654_11_gram1_left 0 0 0 7 (75835771240165) true = box27654_11_gram2_right := by decide +kernel

private def box27654_11_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_11_gram2_left.bind (run row27654Orientation.signs 20 0x80744081849098708470872081938072879084909180987097409174974197809180983087208072))).map Grid.toRows)
private def box27654_11_gram3_run0 : Option (Grid 12) := box27654_11_gram3_run0Rows.map Grid.ofRows
private theorem box27654_11_gram3_run0_eq : (box27654_11_gram2_left.bind (run row27654Orientation.signs 20 0x80744081849098708470872081938072879084909180987097409174974197809180983087208072)) = box27654_11_gram3_run0 := by decide +kernel

private theorem box27654_11_gram3_run : box27654_11_gram2_left.bind (run row27654Orientation.signs 20 0x80744081849098708470872081938072879084909180987097409174974197809180983087208072) = box27654_11_gram3_run0 :=
  box27654_11_gram3_run0_eq

def box27654_11_gram3 : Tree 12 := .close 20 0x80744081849098708470872081938072879084909180987097409174974197809180983087208072
private theorem box27654_11_gram3_checked : box27654_11_gram3.checkToFrom row27654Orientation.signs (fun _ => false) box27654_11_gram2_left = true :=
  Tree.checkToFrom_close_eq box27654_11_gram3_run (by decide +kernel)

private theorem box27654_11_gram4_run : box27654_11_gram2_right.bind (run row27654Orientation.signs 0 0x0) = box27654_11_gram2_right :=
  run_from_zero row27654Orientation.signs 0 box27654_11_gram2_right

private def box27654_11_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_11_gram2_right 0 0 1 7 (-134453932253855) false).map Grid.toRows)
private def box27654_11_gram4_left : Option (Grid 12) := box27654_11_gram4_leftRows.map Grid.ofRows
private theorem box27654_11_gram4_left_eq : splitChild? row27654Orientation.signs box27654_11_gram2_right 0 0 1 7 (-134453932253855) false = box27654_11_gram4_left := by decide +kernel

private def box27654_11_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_11_gram2_right 0 0 1 7 (-134453932253855) true).map Grid.toRows)
private def box27654_11_gram4_right : Option (Grid 12) := box27654_11_gram4_rightRows.map Grid.ofRows
private theorem box27654_11_gram4_right_eq : splitChild? row27654Orientation.signs box27654_11_gram2_right 0 0 1 7 (-134453932253855) true = box27654_11_gram4_right := by decide +kernel

private def box27654_11_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_11_gram4_left.bind (run row27654Orientation.signs 1 0x7210))).map Grid.toRows)
private def box27654_11_gram5_run0 : Option (Grid 12) := box27654_11_gram5_run0Rows.map Grid.ofRows
private theorem box27654_11_gram5_run0_eq : (box27654_11_gram4_left.bind (run row27654Orientation.signs 1 0x7210)) = box27654_11_gram5_run0 := by decide +kernel

private theorem box27654_11_gram5_run : box27654_11_gram4_left.bind (run row27654Orientation.signs 1 0x7210) = box27654_11_gram5_run0 :=
  box27654_11_gram5_run0_eq

def box27654_11_gram5 : Tree 12 := .close 1 0x7210
private theorem box27654_11_gram5_checked : box27654_11_gram5.checkToFrom row27654Orientation.signs (fun _ => false) box27654_11_gram4_left = true :=
  Tree.checkToFrom_close_eq box27654_11_gram5_run (by decide +kernel)

private def box27654_11_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_11_gram4_right.bind (run row27654Orientation.signs 2 0x95415471))).map Grid.toRows)
private def box27654_11_gram6_run0 : Option (Grid 12) := box27654_11_gram6_run0Rows.map Grid.ofRows
private theorem box27654_11_gram6_run0_eq : (box27654_11_gram4_right.bind (run row27654Orientation.signs 2 0x95415471)) = box27654_11_gram6_run0 := by decide +kernel

private theorem box27654_11_gram6_run : box27654_11_gram4_right.bind (run row27654Orientation.signs 2 0x95415471) = box27654_11_gram6_run0 :=
  box27654_11_gram6_run0_eq

private def box27654_11_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_11_gram6_run0 0 0 0 7 (96821848663475) false).map Grid.toRows)
private def box27654_11_gram6_left : Option (Grid 12) := box27654_11_gram6_leftRows.map Grid.ofRows
private theorem box27654_11_gram6_left_eq : splitChild? row27654Orientation.signs box27654_11_gram6_run0 0 0 0 7 (96821848663475) false = box27654_11_gram6_left := by decide +kernel

private def box27654_11_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_11_gram6_run0 0 0 0 7 (96821848663475) true).map Grid.toRows)
private def box27654_11_gram6_right : Option (Grid 12) := box27654_11_gram6_rightRows.map Grid.ofRows
private theorem box27654_11_gram6_right_eq : splitChild? row27654Orientation.signs box27654_11_gram6_run0 0 0 0 7 (96821848663475) true = box27654_11_gram6_right := by decide +kernel

private def box27654_11_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_11_gram6_left.bind (run row27654Orientation.signs 2 0x91808072))).map Grid.toRows)
private def box27654_11_gram7_run0 : Option (Grid 12) := box27654_11_gram7_run0Rows.map Grid.ofRows
private theorem box27654_11_gram7_run0_eq : (box27654_11_gram6_left.bind (run row27654Orientation.signs 2 0x91808072)) = box27654_11_gram7_run0 := by decide +kernel

private theorem box27654_11_gram7_run : box27654_11_gram6_left.bind (run row27654Orientation.signs 2 0x91808072) = box27654_11_gram7_run0 :=
  box27654_11_gram7_run0_eq

private def box27654_11_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_11_gram7_run0 0 0 1 7 (-116294271945729) false).map Grid.toRows)
private def box27654_11_gram7_left : Option (Grid 12) := box27654_11_gram7_leftRows.map Grid.ofRows
private theorem box27654_11_gram7_left_eq : splitChild? row27654Orientation.signs box27654_11_gram7_run0 0 0 1 7 (-116294271945729) false = box27654_11_gram7_left := by decide +kernel

private def box27654_11_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_11_gram7_run0 0 0 1 7 (-116294271945729) true).map Grid.toRows)
private def box27654_11_gram7_right : Option (Grid 12) := box27654_11_gram7_rightRows.map Grid.ofRows
private theorem box27654_11_gram7_right_eq : splitChild? row27654Orientation.signs box27654_11_gram7_run0 0 0 1 7 (-116294271945729) true = box27654_11_gram7_right := by decide +kernel

private def box27654_11_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_11_gram7_left.bind (run row27654Orientation.signs 32 0xa0949053a4b1a451405195a09580b1709850a1509540854085ba50a9a0b4b0a48493a8b2b542b271b071a451425153418490a1704350954021b7a095b175a0948493b542a45142515041987043509740954042b721b7b287b175a17554715071974187212170))).map Grid.toRows)
private def box27654_11_gram8_run0 : Option (Grid 12) := box27654_11_gram8_run0Rows.map Grid.ofRows
private theorem box27654_11_gram8_run0_eq : (box27654_11_gram7_left.bind (run row27654Orientation.signs 32 0xa0949053a4b1a451405195a09580b1709850a1509540854085ba50a9a0b4b0a48493a8b2b542b271b071a451425153418490a1704350954021b7a095b175a0948493b542a45142515041987043509740954042b721b7b287b175a17554715071974187212170)) = box27654_11_gram8_run0 := by decide +kernel

private def box27654_11_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_11_gram8_run0.bind (run row27654Orientation.signs 19 0xa0949053a4b1a451405195a09580b1709850a1509540854085ba50a9a0b4b0a48493a8b2b542))).map Grid.toRows)
private def box27654_11_gram8_run32 : Option (Grid 12) := box27654_11_gram8_run32Rows.map Grid.ofRows
private theorem box27654_11_gram8_run32_eq : (box27654_11_gram8_run0.bind (run row27654Orientation.signs 19 0xa0949053a4b1a451405195a09580b1709850a1509540854085ba50a9a0b4b0a48493a8b2b542)) = box27654_11_gram8_run32 := by decide +kernel

private theorem box27654_11_gram8_run : box27654_11_gram7_left.bind (run row27654Orientation.signs 51 0xa0949053a4b1a451405195a09580b1709850a1509540854085ba50a9a0b4b0a48493a8b2b542b271b071a451425153418490a1704350954021b7a095b175a0948493b542a45142515041987043509740954042b721b7b287b175a17554715071974187212170) = box27654_11_gram8_run32 :=
  run_from_eq row27654Orientation.signs 32 19 0xa0949053a4b1a451405195a09580b1709850a1509540854085ba50a9a0b4b0a48493a8b2b542b271b071a451425153418490a1704350954021b7a095b175a0948493b542a45142515041987043509740954042b721b7b287b175a17554715071974187212170 box27654_11_gram8_run0_eq (box27654_11_gram8_run32_eq)

def box27654_11_gram8 : Tree 12 := .close 51 0xa0949053a4b1a451405195a09580b1709850a1509540854085ba50a9a0b4b0a48493a8b2b542b271b071a451425153418490a1704350954021b7a095b175a0948493b542a45142515041987043509740954042b721b7b287b175a17554715071974187212170
private theorem box27654_11_gram8_checked : box27654_11_gram8.checkToFrom row27654Orientation.signs (fun _ => false) box27654_11_gram7_left = true :=
  Tree.checkToFrom_close_eq box27654_11_gram8_run (by decide +kernel)

private def box27654_11_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_11_gram7_right.bind (run row27654Orientation.signs 6 0x872121b7b287b17554719741))).map Grid.toRows)
private def box27654_11_gram9_run0 : Option (Grid 12) := box27654_11_gram9_run0Rows.map Grid.ofRows
private theorem box27654_11_gram9_run0_eq : (box27654_11_gram7_right.bind (run row27654Orientation.signs 6 0x872121b7b287b17554719741)) = box27654_11_gram9_run0 := by decide +kernel

private theorem box27654_11_gram9_run : box27654_11_gram7_right.bind (run row27654Orientation.signs 6 0x872121b7b287b17554719741) = box27654_11_gram9_run0 :=
  box27654_11_gram9_run0_eq

private def box27654_11_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_11_gram9_run0 0 0 0 7 (86328809951820) false).map Grid.toRows)
private def box27654_11_gram9_left : Option (Grid 12) := box27654_11_gram9_leftRows.map Grid.ofRows
private theorem box27654_11_gram9_left_eq : splitChild? row27654Orientation.signs box27654_11_gram9_run0 0 0 0 7 (86328809951820) false = box27654_11_gram9_left := by decide +kernel

private def box27654_11_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_11_gram9_run0 0 0 0 7 (86328809951820) true).map Grid.toRows)
private def box27654_11_gram9_right : Option (Grid 12) := box27654_11_gram9_rightRows.map Grid.ofRows
private theorem box27654_11_gram9_right_eq : splitChild? row27654Orientation.signs box27654_11_gram9_run0 0 0 0 7 (86328809951820) true = box27654_11_gram9_right := by decide +kernel

private def box27654_11_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_11_gram9_left.bind (run row27654Orientation.signs 18 0x80b7b08480728471b071847585718541879084909870872085b780728471879098709740))).map Grid.toRows)
private def box27654_11_gram10_run0 : Option (Grid 12) := box27654_11_gram10_run0Rows.map Grid.ofRows
private theorem box27654_11_gram10_run0_eq : (box27654_11_gram9_left.bind (run row27654Orientation.signs 18 0x80b7b08480728471b071847585718541879084909870872085b780728471879098709740)) = box27654_11_gram10_run0 := by decide +kernel

private theorem box27654_11_gram10_run : box27654_11_gram9_left.bind (run row27654Orientation.signs 18 0x80b7b08480728471b071847585718541879084909870872085b780728471879098709740) = box27654_11_gram10_run0 :=
  box27654_11_gram10_run0_eq

def box27654_11_gram10 : Tree 12 := .close 18 0x80b7b08480728471b071847585718541879084909870872085b780728471879098709740
private theorem box27654_11_gram10_checked : box27654_11_gram10.checkToFrom row27654Orientation.signs (fun _ => false) box27654_11_gram9_left = true :=
  Tree.checkToFrom_close_eq box27654_11_gram10_run (by decide +kernel)

private def box27654_11_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_11_gram9_right.bind (run row27654Orientation.signs 11 0x85b7b287925353414350954050718721327021707310))).map Grid.toRows)
private def box27654_11_gram11_run0 : Option (Grid 12) := box27654_11_gram11_run0Rows.map Grid.ofRows
private theorem box27654_11_gram11_run0_eq : (box27654_11_gram9_right.bind (run row27654Orientation.signs 11 0x85b7b287925353414350954050718721327021707310)) = box27654_11_gram11_run0 := by decide +kernel

private theorem box27654_11_gram11_run : box27654_11_gram9_right.bind (run row27654Orientation.signs 11 0x85b7b287925353414350954050718721327021707310) = box27654_11_gram11_run0 :=
  box27654_11_gram11_run0_eq

private def box27654_11_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_11_gram11_run0 0 0 1 7 (-107214441791666) false).map Grid.toRows)
private def box27654_11_gram11_left : Option (Grid 12) := box27654_11_gram11_leftRows.map Grid.ofRows
private theorem box27654_11_gram11_left_eq : splitChild? row27654Orientation.signs box27654_11_gram11_run0 0 0 1 7 (-107214441791666) false = box27654_11_gram11_left := by decide +kernel

private def box27654_11_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_11_gram11_run0 0 0 1 7 (-107214441791666) true).map Grid.toRows)
private def box27654_11_gram11_right : Option (Grid 12) := box27654_11_gram11_rightRows.map Grid.ofRows
private theorem box27654_11_gram11_right_eq : splitChild? row27654Orientation.signs box27654_11_gram11_run0 0 0 1 7 (-107214441791666) true = box27654_11_gram11_right := by decide +kernel

private def box27654_11_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_11_gram11_left.bind (run row27654Orientation.signs 32 0x70b8b09880b7b9a5b084b98380728741b54184909870b170b940b97484939053b0728452843285714371b0714251534143509740954085b742b7b35254715071974187218521327021707310))).map Grid.toRows)
private def box27654_11_gram12_run0 : Option (Grid 12) := box27654_11_gram12_run0Rows.map Grid.ofRows
private theorem box27654_11_gram12_run0_eq : (box27654_11_gram11_left.bind (run row27654Orientation.signs 32 0x70b8b09880b7b9a5b084b98380728741b54184909870b170b940b97484939053b0728452843285714371b0714251534143509740954085b742b7b35254715071974187218521327021707310)) = box27654_11_gram12_run0 := by decide +kernel

private def box27654_11_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_11_gram12_run0.bind (run row27654Orientation.signs 6 0x70b8b09880b7b9a5b084b983))).map Grid.toRows)
private def box27654_11_gram12_run32 : Option (Grid 12) := box27654_11_gram12_run32Rows.map Grid.ofRows
private theorem box27654_11_gram12_run32_eq : (box27654_11_gram12_run0.bind (run row27654Orientation.signs 6 0x70b8b09880b7b9a5b084b983)) = box27654_11_gram12_run32 := by decide +kernel

private theorem box27654_11_gram12_run : box27654_11_gram11_left.bind (run row27654Orientation.signs 38 0x70b8b09880b7b9a5b084b98380728741b54184909870b170b940b97484939053b0728452843285714371b0714251534143509740954085b742b7b35254715071974187218521327021707310) = box27654_11_gram12_run32 :=
  run_from_eq row27654Orientation.signs 32 6 0x70b8b09880b7b9a5b084b98380728741b54184909870b170b940b97484939053b0728452843285714371b0714251534143509740954085b742b7b35254715071974187218521327021707310 box27654_11_gram12_run0_eq (box27654_11_gram12_run32_eq)

def box27654_11_gram12 : Tree 12 := .close 38 0x70b8b09880b7b9a5b084b98380728741b54184909870b170b940b97484939053b0728452843285714371b0714251534143509740954085b742b7b35254715071974187218521327021707310
private theorem box27654_11_gram12_checked : box27654_11_gram12.checkToFrom row27654Orientation.signs (fun _ => false) box27654_11_gram11_left = true :=
  Tree.checkToFrom_close_eq box27654_11_gram12_run (by decide +kernel)

private def box27654_11_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_11_gram11_right.bind (run row27654Orientation.signs 12 0xb07242b784939852a4517341534143509540547150719741))).map Grid.toRows)
private def box27654_11_gram13_run0 : Option (Grid 12) := box27654_11_gram13_run0Rows.map Grid.ofRows
private theorem box27654_11_gram13_run0_eq : (box27654_11_gram11_right.bind (run row27654Orientation.signs 12 0xb07242b784939852a4517341534143509540547150719741)) = box27654_11_gram13_run0 := by decide +kernel

private theorem box27654_11_gram13_run : box27654_11_gram11_right.bind (run row27654Orientation.signs 12 0xb07242b784939852a4517341534143509540547150719741) = box27654_11_gram13_run0 :=
  box27654_11_gram13_run0_eq

private def box27654_11_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_11_gram13_run0 0 0 0 7 (91575329307647) false).map Grid.toRows)
private def box27654_11_gram13_left : Option (Grid 12) := box27654_11_gram13_leftRows.map Grid.ofRows
private theorem box27654_11_gram13_left_eq : splitChild? row27654Orientation.signs box27654_11_gram13_run0 0 0 0 7 (91575329307647) false = box27654_11_gram13_left := by decide +kernel

private def box27654_11_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_11_gram13_run0 0 0 0 7 (91575329307647) true).map Grid.toRows)
private def box27654_11_gram13_right : Option (Grid 12) := box27654_11_gram13_rightRows.map Grid.ofRows
private theorem box27654_11_gram13_right_eq : splitChild? row27654Orientation.signs box27654_11_gram13_run0 0 0 0 7 (91575329307647) true = box27654_11_gram13_right := by decide +kernel

private def box27654_11_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_11_gram13_left.bind (run row27654Orientation.signs 25 0xa095a0b4b084905395828072879084909870927084509740954085b7a0975074859384938072b0714071879098709740b540))).map Grid.toRows)
private def box27654_11_gram14_run0 : Option (Grid 12) := box27654_11_gram14_run0Rows.map Grid.ofRows
private theorem box27654_11_gram14_run0_eq : (box27654_11_gram13_left.bind (run row27654Orientation.signs 25 0xa095a0b4b084905395828072879084909870927084509740954085b7a0975074859384938072b0714071879098709740b540)) = box27654_11_gram14_run0 := by decide +kernel

private theorem box27654_11_gram14_run : box27654_11_gram13_left.bind (run row27654Orientation.signs 25 0xa095a0b4b084905395828072879084909870927084509740954085b7a0975074859384938072b0714071879098709740b540) = box27654_11_gram14_run0 :=
  box27654_11_gram14_run0_eq

def box27654_11_gram14 : Tree 12 := .close 25 0xa095a0b4b084905395828072879084909870927084509740954085b7a0975074859384938072b0714071879098709740b540
private theorem box27654_11_gram14_checked : box27654_11_gram14.checkToFrom row27654Orientation.signs (fun _ => false) box27654_11_gram13_left = true :=
  Tree.checkToFrom_close_eq box27654_11_gram14_run (by decide +kernel)

private def box27654_11_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_11_gram13_right.bind (run row27654Orientation.signs 32 0x90a5a095a0b4b0849053807284718741849095809870872085b780b780b4b0849053b07280728471874184b0849098709740b5409540a097b287847590538072b07185418790849098709740954085bab1759053a8b2b2715341b5409540b17584324371b0715071b54187213270b17021707310))).map Grid.toRows)
private def box27654_11_gram15_run0 : Option (Grid 12) := box27654_11_gram15_run0Rows.map Grid.ofRows
private theorem box27654_11_gram15_run0_eq : (box27654_11_gram13_right.bind (run row27654Orientation.signs 32 0x90a5a095a0b4b0849053807284718741849095809870872085b780b780b4b0849053b07280728471874184b0849098709740b5409540a097b287847590538072b07185418790849098709740954085bab1759053a8b2b2715341b5409540b17584324371b0715071b54187213270b17021707310)) = box27654_11_gram15_run0 := by decide +kernel

private def box27654_11_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_11_gram15_run0.bind (run row27654Orientation.signs 26 0x90a5a095a0b4b0849053807284718741849095809870872085b780b780b4b0849053b07280728471874184b0849098709740b540))).map Grid.toRows)
private def box27654_11_gram15_run32 : Option (Grid 12) := box27654_11_gram15_run32Rows.map Grid.ofRows
private theorem box27654_11_gram15_run32_eq : (box27654_11_gram15_run0.bind (run row27654Orientation.signs 26 0x90a5a095a0b4b0849053807284718741849095809870872085b780b780b4b0849053b07280728471874184b0849098709740b540)) = box27654_11_gram15_run32 := by decide +kernel

private theorem box27654_11_gram15_run : box27654_11_gram13_right.bind (run row27654Orientation.signs 58 0x90a5a095a0b4b0849053807284718741849095809870872085b780b780b4b0849053b07280728471874184b0849098709740b5409540a097b287847590538072b07185418790849098709740954085bab1759053a8b2b2715341b5409540b17584324371b0715071b54187213270b17021707310) = box27654_11_gram15_run32 :=
  run_from_eq row27654Orientation.signs 32 26 0x90a5a095a0b4b0849053807284718741849095809870872085b780b780b4b0849053b07280728471874184b0849098709740b5409540a097b287847590538072b07185418790849098709740954085bab1759053a8b2b2715341b5409540b17584324371b0715071b54187213270b17021707310 box27654_11_gram15_run0_eq (box27654_11_gram15_run32_eq)

def box27654_11_gram15 : Tree 12 := .close 58 0x90a5a095a0b4b0849053807284718741849095809870872085b780b780b4b0849053b07280728471874184b0849098709740b5409540a097b287847590538072b07185418790849098709740954085bab1759053a8b2b2715341b5409540b17584324371b0715071b54187213270b17021707310
private theorem box27654_11_gram15_checked : box27654_11_gram15.checkToFrom row27654Orientation.signs (fun _ => false) box27654_11_gram13_right = true :=
  Tree.checkToFrom_close_eq box27654_11_gram15_run (by decide +kernel)

def box27654_11_gram13 : Tree 12 := .split 12 0xb07242b784939852a4517341534143509540547150719741 0 7 (91575329307647) box27654_11_gram14 box27654_11_gram15
private theorem box27654_11_gram13_checked : box27654_11_gram13.checkToFrom row27654Orientation.signs (fun _ => false) box27654_11_gram11_right = true :=
  Tree.checkToFrom_split_eq box27654_11_gram13_run box27654_11_gram13_left_eq box27654_11_gram13_right_eq box27654_11_gram14_checked box27654_11_gram15_checked

def box27654_11_gram11 : Tree 12 := .split 11 0x85b7b287925353414350954050718721327021707310 1 7 (-107214441791666) box27654_11_gram12 box27654_11_gram13
private theorem box27654_11_gram11_checked : box27654_11_gram11.checkToFrom row27654Orientation.signs (fun _ => false) box27654_11_gram9_right = true :=
  Tree.checkToFrom_split_eq box27654_11_gram11_run box27654_11_gram11_left_eq box27654_11_gram11_right_eq box27654_11_gram12_checked box27654_11_gram13_checked

def box27654_11_gram9 : Tree 12 := .split 6 0x872121b7b287b17554719741 0 7 (86328809951820) box27654_11_gram10 box27654_11_gram11
private theorem box27654_11_gram9_checked : box27654_11_gram9.checkToFrom row27654Orientation.signs (fun _ => false) box27654_11_gram7_right = true :=
  Tree.checkToFrom_split_eq box27654_11_gram9_run box27654_11_gram9_left_eq box27654_11_gram9_right_eq box27654_11_gram10_checked box27654_11_gram11_checked

def box27654_11_gram7 : Tree 12 := .split 2 0x91808072 1 7 (-116294271945729) box27654_11_gram8 box27654_11_gram9
private theorem box27654_11_gram7_checked : box27654_11_gram7.checkToFrom row27654Orientation.signs (fun _ => false) box27654_11_gram6_left = true :=
  Tree.checkToFrom_split_eq box27654_11_gram7_run box27654_11_gram7_left_eq box27654_11_gram7_right_eq box27654_11_gram8_checked box27654_11_gram9_checked

private theorem box27654_11_gram16_run : box27654_11_gram6_right.bind (run row27654Orientation.signs 0 0x0) = box27654_11_gram6_right :=
  run_from_zero row27654Orientation.signs 0 box27654_11_gram6_right

private def box27654_11_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_11_gram6_right 0 0 1 7 (-116294271945729) false).map Grid.toRows)
private def box27654_11_gram16_left : Option (Grid 12) := box27654_11_gram16_leftRows.map Grid.ofRows
private theorem box27654_11_gram16_left_eq : splitChild? row27654Orientation.signs box27654_11_gram6_right 0 0 1 7 (-116294271945729) false = box27654_11_gram16_left := by decide +kernel

private def box27654_11_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_11_gram6_right 0 0 1 7 (-116294271945729) true).map Grid.toRows)
private def box27654_11_gram16_right : Option (Grid 12) := box27654_11_gram16_rightRows.map Grid.ofRows
private theorem box27654_11_gram16_right_eq : splitChild? row27654Orientation.signs box27654_11_gram6_right 0 0 1 7 (-116294271945729) true = box27654_11_gram16_right := by decide +kernel

private def box27654_11_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_11_gram16_left.bind (run row27654Orientation.signs 1 0x7210))).map Grid.toRows)
private def box27654_11_gram17_run0 : Option (Grid 12) := box27654_11_gram17_run0Rows.map Grid.ofRows
private theorem box27654_11_gram17_run0_eq : (box27654_11_gram16_left.bind (run row27654Orientation.signs 1 0x7210)) = box27654_11_gram17_run0 := by decide +kernel

private theorem box27654_11_gram17_run : box27654_11_gram16_left.bind (run row27654Orientation.signs 1 0x7210) = box27654_11_gram17_run0 :=
  box27654_11_gram17_run0_eq

def box27654_11_gram17 : Tree 12 := .close 1 0x7210
private theorem box27654_11_gram17_checked : box27654_11_gram17.checkToFrom row27654Orientation.signs (fun _ => false) box27654_11_gram16_left = true :=
  Tree.checkToFrom_close_eq box27654_11_gram17_run (by decide +kernel)

private def box27654_11_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_11_gram16_right.bind (run row27654Orientation.signs 2 0x43505071))).map Grid.toRows)
private def box27654_11_gram18_run0 : Option (Grid 12) := box27654_11_gram18_run0Rows.map Grid.ofRows
private theorem box27654_11_gram18_run0_eq : (box27654_11_gram16_right.bind (run row27654Orientation.signs 2 0x43505071)) = box27654_11_gram18_run0 := by decide +kernel

private theorem box27654_11_gram18_run : box27654_11_gram16_right.bind (run row27654Orientation.signs 2 0x43505071) = box27654_11_gram18_run0 :=
  box27654_11_gram18_run0_eq

private def box27654_11_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_11_gram18_run0 0 0 0 7 (107314887375130) false).map Grid.toRows)
private def box27654_11_gram18_left : Option (Grid 12) := box27654_11_gram18_leftRows.map Grid.ofRows
private theorem box27654_11_gram18_left_eq : splitChild? row27654Orientation.signs box27654_11_gram18_run0 0 0 0 7 (107314887375130) false = box27654_11_gram18_left := by decide +kernel

private def box27654_11_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_11_gram18_run0 0 0 0 7 (107314887375130) true).map Grid.toRows)
private def box27654_11_gram18_right : Option (Grid 12) := box27654_11_gram18_rightRows.map Grid.ofRows
private theorem box27654_11_gram18_right_eq : splitChild? row27654Orientation.signs box27654_11_gram18_run0 0 0 0 7 (107314887375130) true = box27654_11_gram18_right := by decide +kernel

private def box27654_11_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_11_gram18_left.bind (run row27654Orientation.signs 8 0xb540b07242b7b287b175872121707310))).map Grid.toRows)
private def box27654_11_gram19_run0 : Option (Grid 12) := box27654_11_gram19_run0Rows.map Grid.ofRows
private theorem box27654_11_gram19_run0_eq : (box27654_11_gram18_left.bind (run row27654Orientation.signs 8 0xb540b07242b7b287b175872121707310)) = box27654_11_gram19_run0 := by decide +kernel

private theorem box27654_11_gram19_run : box27654_11_gram18_left.bind (run row27654Orientation.signs 8 0xb540b07242b7b287b175872121707310) = box27654_11_gram19_run0 :=
  box27654_11_gram19_run0_eq

private def box27654_11_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_11_gram19_run0 0 0 1 7 (-107214441791666) false).map Grid.toRows)
private def box27654_11_gram19_left : Option (Grid 12) := box27654_11_gram19_leftRows.map Grid.ofRows
private theorem box27654_11_gram19_left_eq : splitChild? row27654Orientation.signs box27654_11_gram19_run0 0 0 1 7 (-107214441791666) false = box27654_11_gram19_left := by decide +kernel

private def box27654_11_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_11_gram19_run0 0 0 1 7 (-107214441791666) true).map Grid.toRows)
private def box27654_11_gram19_right : Option (Grid 12) := box27654_11_gram19_rightRows.map Grid.ofRows
private theorem box27654_11_gram19_right_eq : splitChild? row27654Orientation.signs box27654_11_gram19_run0 0 0 1 7 (-107214441791666) true = box27654_11_gram19_right := by decide +kernel

private def box27654_11_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_11_gram19_left.bind (run row27654Orientation.signs 1 0x7210))).map Grid.toRows)
private def box27654_11_gram20_run0 : Option (Grid 12) := box27654_11_gram20_run0Rows.map Grid.ofRows
private theorem box27654_11_gram20_run0_eq : (box27654_11_gram19_left.bind (run row27654Orientation.signs 1 0x7210)) = box27654_11_gram20_run0 := by decide +kernel

private theorem box27654_11_gram20_run : box27654_11_gram19_left.bind (run row27654Orientation.signs 1 0x7210) = box27654_11_gram20_run0 :=
  box27654_11_gram20_run0_eq

def box27654_11_gram20 : Tree 12 := .close 1 0x7210
private theorem box27654_11_gram20_checked : box27654_11_gram20.checkToFrom row27654Orientation.signs (fun _ => false) box27654_11_gram19_left = true :=
  Tree.checkToFrom_close_eq box27654_11_gram20_run (by decide +kernel)

private def box27654_11_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_11_gram19_right.bind (run row27654Orientation.signs 32 0x10baa095a0b4b0848053b072a49085b780b7b287a0b4b0848072a45187418471a49584758541954085ba84939053a8b29852b27192709740b5409540b17597539253905385328432b07153413270b5409540b17554714371b07150717341))).map Grid.toRows)
private def box27654_11_gram21_run0 : Option (Grid 12) := box27654_11_gram21_run0Rows.map Grid.ofRows
private theorem box27654_11_gram21_run0_eq : (box27654_11_gram19_right.bind (run row27654Orientation.signs 32 0x10baa095a0b4b0848053b072a49085b780b7b287a0b4b0848072a45187418471a49584758541954085ba84939053a8b29852b27192709740b5409540b17597539253905385328432b07153413270b5409540b17554714371b07150717341)) = box27654_11_gram21_run0 := by decide +kernel

private def box27654_11_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_11_gram21_run0.bind (run row27654Orientation.signs 15 0x10baa095a0b4b0848053b072a49085b780b7b287a0b4b0848072a4518741))).map Grid.toRows)
private def box27654_11_gram21_run32 : Option (Grid 12) := box27654_11_gram21_run32Rows.map Grid.ofRows
private theorem box27654_11_gram21_run32_eq : (box27654_11_gram21_run0.bind (run row27654Orientation.signs 15 0x10baa095a0b4b0848053b072a49085b780b7b287a0b4b0848072a4518741)) = box27654_11_gram21_run32 := by decide +kernel

private theorem box27654_11_gram21_run : box27654_11_gram19_right.bind (run row27654Orientation.signs 47 0x10baa095a0b4b0848053b072a49085b780b7b287a0b4b0848072a45187418471a49584758541954085ba84939053a8b29852b27192709740b5409540b17597539253905385328432b07153413270b5409540b17554714371b07150717341) = box27654_11_gram21_run32 :=
  run_from_eq row27654Orientation.signs 32 15 0x10baa095a0b4b0848053b072a49085b780b7b287a0b4b0848072a45187418471a49584758541954085ba84939053a8b29852b27192709740b5409540b17597539253905385328432b07153413270b5409540b17554714371b07150717341 box27654_11_gram21_run0_eq (box27654_11_gram21_run32_eq)

def box27654_11_gram21 : Tree 12 := .close 47 0x10baa095a0b4b0848053b072a49085b780b7b287a0b4b0848072a45187418471a49584758541954085ba84939053a8b29852b27192709740b5409540b17597539253905385328432b07153413270b5409540b17554714371b07150717341
private theorem box27654_11_gram21_checked : box27654_11_gram21.checkToFrom row27654Orientation.signs (fun _ => false) box27654_11_gram19_right = true :=
  Tree.checkToFrom_close_eq box27654_11_gram21_run (by decide +kernel)

def box27654_11_gram19 : Tree 12 := .split 8 0xb540b07242b7b287b175872121707310 1 7 (-107214441791666) box27654_11_gram20 box27654_11_gram21
private theorem box27654_11_gram19_checked : box27654_11_gram19.checkToFrom row27654Orientation.signs (fun _ => false) box27654_11_gram18_left = true :=
  Tree.checkToFrom_split_eq box27654_11_gram19_run box27654_11_gram19_left_eq box27654_11_gram19_right_eq box27654_11_gram20_checked box27654_11_gram21_checked

private def box27654_11_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_11_gram18_right.bind (run row27654Orientation.signs 1 0x7210))).map Grid.toRows)
private def box27654_11_gram22_run0 : Option (Grid 12) := box27654_11_gram22_run0Rows.map Grid.ofRows
private theorem box27654_11_gram22_run0_eq : (box27654_11_gram18_right.bind (run row27654Orientation.signs 1 0x7210)) = box27654_11_gram22_run0 := by decide +kernel

private theorem box27654_11_gram22_run : box27654_11_gram18_right.bind (run row27654Orientation.signs 1 0x7210) = box27654_11_gram22_run0 :=
  box27654_11_gram22_run0_eq

def box27654_11_gram22 : Tree 12 := .close 1 0x7210
private theorem box27654_11_gram22_checked : box27654_11_gram22.checkToFrom row27654Orientation.signs (fun _ => false) box27654_11_gram18_right = true :=
  Tree.checkToFrom_close_eq box27654_11_gram22_run (by decide +kernel)

def box27654_11_gram18 : Tree 12 := .split 2 0x43505071 0 7 (107314887375130) box27654_11_gram19 box27654_11_gram22
private theorem box27654_11_gram18_checked : box27654_11_gram18.checkToFrom row27654Orientation.signs (fun _ => false) box27654_11_gram16_right = true :=
  Tree.checkToFrom_split_eq box27654_11_gram18_run box27654_11_gram18_left_eq box27654_11_gram18_right_eq box27654_11_gram19_checked box27654_11_gram22_checked

def box27654_11_gram16 : Tree 12 := .split 0 0x0 1 7 (-116294271945729) box27654_11_gram17 box27654_11_gram18
private theorem box27654_11_gram16_checked : box27654_11_gram16.checkToFrom row27654Orientation.signs (fun _ => false) box27654_11_gram6_right = true :=
  Tree.checkToFrom_split_eq box27654_11_gram16_run box27654_11_gram16_left_eq box27654_11_gram16_right_eq box27654_11_gram17_checked box27654_11_gram18_checked

def box27654_11_gram6 : Tree 12 := .split 2 0x95415471 0 7 (96821848663475) box27654_11_gram7 box27654_11_gram16
private theorem box27654_11_gram6_checked : box27654_11_gram6.checkToFrom row27654Orientation.signs (fun _ => false) box27654_11_gram4_right = true :=
  Tree.checkToFrom_split_eq box27654_11_gram6_run box27654_11_gram6_left_eq box27654_11_gram6_right_eq box27654_11_gram7_checked box27654_11_gram16_checked

def box27654_11_gram4 : Tree 12 := .split 0 0x0 1 7 (-134453932253855) box27654_11_gram5 box27654_11_gram6
private theorem box27654_11_gram4_checked : box27654_11_gram4.checkToFrom row27654Orientation.signs (fun _ => false) box27654_11_gram2_right = true :=
  Tree.checkToFrom_split_eq box27654_11_gram4_run box27654_11_gram4_left_eq box27654_11_gram4_right_eq box27654_11_gram5_checked box27654_11_gram6_checked

def box27654_11_gram2 : Tree 12 := .split 0 0x0 0 7 (75835771240165) box27654_11_gram3 box27654_11_gram4
theorem box27654_11_gram2_checked : box27654_11_gram2.checkToFrom row27654Orientation.signs (fun _ => false) box27654_11_gram1_left = true :=
  Tree.checkToFrom_split_eq box27654_11_gram2_run box27654_11_gram2_left_eq box27654_11_gram2_right_eq box27654_11_gram3_checked box27654_11_gram4_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
