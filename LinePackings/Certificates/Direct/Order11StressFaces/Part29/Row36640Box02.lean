module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36640Data

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36640Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 36640 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box36640_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row36640Pattern row36640Cuts (195077464062342, 195507329128337)))).map Grid.toRows)
private def box36640_2_start : Option (Grid 11) := box36640_2_startRows.map Grid.ofRows
private theorem box36640_2_start_eq : (some (angleStart row36640Pattern row36640Cuts (195077464062342, 195507329128337))) = box36640_2_start := by decide +kernel

private def box36640_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_2_start.bind (run row36640Orientation.signs 6 0x879375a99387879354929642))).map Grid.toRows)
private def box36640_2_gram0_run0 : Option (Grid 11) := box36640_2_gram0_run0Rows.map Grid.ofRows
private theorem box36640_2_gram0_run0_eq : (box36640_2_start.bind (run row36640Orientation.signs 6 0x879375a99387879354929642)) = box36640_2_gram0_run0 := by decide +kernel

private theorem box36640_2_gram0_run : box36640_2_start.bind (run row36640Orientation.signs 6 0x879375a99387879354929642) = box36640_2_gram0_run0 :=
  box36640_2_gram0_run0_eq

private def box36640_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_2_gram0_run0 0 0 4 5 (100878046623140) false).map Grid.toRows)
private def box36640_2_gram0_left : Option (Grid 11) := box36640_2_gram0_leftRows.map Grid.ofRows
private theorem box36640_2_gram0_left_eq : splitChild? row36640Orientation.signs box36640_2_gram0_run0 0 0 4 5 (100878046623140) false = box36640_2_gram0_left := by decide +kernel

private def box36640_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_2_gram0_run0 0 0 4 5 (100878046623140) true).map Grid.toRows)
private def box36640_2_gram0_right : Option (Grid 11) := box36640_2_gram0_rightRows.map Grid.ofRows
private theorem box36640_2_gram0_right_eq : splitChild? row36640Orientation.signs box36640_2_gram0_run0 0 0 4 5 (100878046623140) true = box36640_2_gram0_right := by decide +kernel

private theorem box36640_2_gram1_run : box36640_2_gram0_left.bind (run row36640Orientation.signs 0 0x0) = box36640_2_gram0_left :=
  run_from_zero row36640Orientation.signs 0 box36640_2_gram0_left

private def box36640_2_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_2_gram0_left 0 0 5 6 (100878046623140) false).map Grid.toRows)
private def box36640_2_gram1_left : Option (Grid 11) := box36640_2_gram1_leftRows.map Grid.ofRows
private theorem box36640_2_gram1_left_eq : splitChild? row36640Orientation.signs box36640_2_gram0_left 0 0 5 6 (100878046623140) false = box36640_2_gram1_left := by decide +kernel

private def box36640_2_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_2_gram0_left 0 0 5 6 (100878046623140) true).map Grid.toRows)
private def box36640_2_gram1_right : Option (Grid 11) := box36640_2_gram1_rightRows.map Grid.ofRows
private theorem box36640_2_gram1_right_eq : splitChild? row36640Orientation.signs box36640_2_gram0_left 0 0 5 6 (100878046623140) true = box36640_2_gram1_right := by decide +kernel

private def box36640_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_2_gram1_left.bind (run row36640Orientation.signs 1 0xa265))).map Grid.toRows)
private def box36640_2_gram2_run0 : Option (Grid 11) := box36640_2_gram2_run0Rows.map Grid.ofRows
private theorem box36640_2_gram2_run0_eq : (box36640_2_gram1_left.bind (run row36640Orientation.signs 1 0xa265)) = box36640_2_gram2_run0 := by decide +kernel

private theorem box36640_2_gram2_run : box36640_2_gram1_left.bind (run row36640Orientation.signs 1 0xa265) = box36640_2_gram2_run0 :=
  box36640_2_gram2_run0_eq

private def box36640_2_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_2_gram2_run0 0 0 4 5 (53563405370541) false).map Grid.toRows)
private def box36640_2_gram2_left : Option (Grid 11) := box36640_2_gram2_leftRows.map Grid.ofRows
private theorem box36640_2_gram2_left_eq : splitChild? row36640Orientation.signs box36640_2_gram2_run0 0 0 4 5 (53563405370541) false = box36640_2_gram2_left := by decide +kernel

private def box36640_2_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_2_gram2_run0 0 0 4 5 (53563405370541) true).map Grid.toRows)
private def box36640_2_gram2_right : Option (Grid 11) := box36640_2_gram2_rightRows.map Grid.ofRows
private theorem box36640_2_gram2_right_eq : splitChild? row36640Orientation.signs box36640_2_gram2_run0 0 0 4 5 (53563405370541) true = box36640_2_gram2_right := by decide +kernel

private def box36640_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_2_gram2_left.bind (run row36640Orientation.signs 8 0x32109041312032104051502131203210219492549154a452))).map Grid.toRows)
private def box36640_2_gram3_run0 : Option (Grid 11) := box36640_2_gram3_run0Rows.map Grid.ofRows
private theorem box36640_2_gram3_run0_eq : (box36640_2_gram2_left.bind (run row36640Orientation.signs 8 0x32109041312032104051502131203210219492549154a452)) = box36640_2_gram3_run0 := by decide +kernel

private def box36640_2_gram3_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_2_gram3_run0.bind (run row36640Orientation.signs 4 0x3210904131203210))).map Grid.toRows)
private def box36640_2_gram3_run8 : Option (Grid 11) := box36640_2_gram3_run8Rows.map Grid.ofRows
private theorem box36640_2_gram3_run8_eq : (box36640_2_gram3_run0.bind (run row36640Orientation.signs 4 0x3210904131203210)) = box36640_2_gram3_run8 := by decide +kernel

private theorem box36640_2_gram3_run : box36640_2_gram2_left.bind (run row36640Orientation.signs 12 0x32109041312032104051502131203210219492549154a452) = box36640_2_gram3_run8 :=
  run_from_eq row36640Orientation.signs 8 4 0x32109041312032104051502131203210219492549154a452 box36640_2_gram3_run0_eq (box36640_2_gram3_run8_eq)

private def box36640_2_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_2_gram3_run8 0 0 5 6 (53563405370541) false).map Grid.toRows)
private def box36640_2_gram3_left : Option (Grid 11) := box36640_2_gram3_leftRows.map Grid.ofRows
private theorem box36640_2_gram3_left_eq : splitChild? row36640Orientation.signs box36640_2_gram3_run8 0 0 5 6 (53563405370541) false = box36640_2_gram3_left := by decide +kernel

private def box36640_2_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_2_gram3_run8 0 0 5 6 (53563405370541) true).map Grid.toRows)
private def box36640_2_gram3_right : Option (Grid 11) := box36640_2_gram3_rightRows.map Grid.ofRows
private theorem box36640_2_gram3_right_eq : splitChild? row36640Orientation.signs box36640_2_gram3_run8 0 0 5 6 (53563405370541) true = box36640_2_gram3_right := by decide +kernel

private def box36640_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_2_gram3_left.bind (run row36640Orientation.signs 8 0x8097908787a3a78370838073809290a170a1a37171a0312087a982a971a970a9a3983298a0989387a964879390837083a09280929382a452a05282a982a6a265a9649651))).map Grid.toRows)
private def box36640_2_gram4_run0 : Option (Grid 11) := box36640_2_gram4_run0Rows.map Grid.ofRows
private theorem box36640_2_gram4_run0_eq : (box36640_2_gram3_left.bind (run row36640Orientation.signs 8 0x8097908787a3a78370838073809290a170a1a37171a0312087a982a971a970a9a3983298a0989387a964879390837083a09280929382a452a05282a982a6a265a9649651)) = box36640_2_gram4_run0 := by decide +kernel

private def box36640_2_gram4_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_2_gram4_run0.bind (run row36640Orientation.signs 8 0x8097908787a3a78370838073809290a170a1a37171a0312087a982a971a970a9a3983298a0989387a964879390837083a0928092))).map Grid.toRows)
private def box36640_2_gram4_run8 : Option (Grid 11) := box36640_2_gram4_run8Rows.map Grid.ofRows
private theorem box36640_2_gram4_run8_eq : (box36640_2_gram4_run0.bind (run row36640Orientation.signs 8 0x8097908787a3a78370838073809290a170a1a37171a0312087a982a971a970a9a3983298a0989387a964879390837083a0928092)) = box36640_2_gram4_run8 := by decide +kernel

private def box36640_2_gram4_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_2_gram4_run8.bind (run row36640Orientation.signs 8 0x8097908787a3a78370838073809290a170a1a37171a0312087a982a971a970a9a3983298))).map Grid.toRows)
private def box36640_2_gram4_run16 : Option (Grid 11) := box36640_2_gram4_run16Rows.map Grid.ofRows
private theorem box36640_2_gram4_run16_eq : (box36640_2_gram4_run8.bind (run row36640Orientation.signs 8 0x8097908787a3a78370838073809290a170a1a37171a0312087a982a971a970a9a3983298)) = box36640_2_gram4_run16 := by decide +kernel

private def box36640_2_gram4_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_2_gram4_run16.bind (run row36640Orientation.signs 8 0x8097908787a3a78370838073809290a170a1a371))).map Grid.toRows)
private def box36640_2_gram4_run24 : Option (Grid 11) := box36640_2_gram4_run24Rows.map Grid.ofRows
private theorem box36640_2_gram4_run24_eq : (box36640_2_gram4_run16.bind (run row36640Orientation.signs 8 0x8097908787a3a78370838073809290a170a1a371)) = box36640_2_gram4_run24 := by decide +kernel

private def box36640_2_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_2_gram4_run24.bind (run row36640Orientation.signs 2 0x80979087))).map Grid.toRows)
private def box36640_2_gram4_run32 : Option (Grid 11) := box36640_2_gram4_run32Rows.map Grid.ofRows
private theorem box36640_2_gram4_run32_eq : (box36640_2_gram4_run24.bind (run row36640Orientation.signs 2 0x80979087)) = box36640_2_gram4_run32 := by decide +kernel

private theorem box36640_2_gram4_run : box36640_2_gram3_left.bind (run row36640Orientation.signs 34 0x8097908787a3a78370838073809290a170a1a37171a0312087a982a971a970a9a3983298a0989387a964879390837083a09280929382a452a05282a982a6a265a9649651) = box36640_2_gram4_run32 :=
  run_from_eq row36640Orientation.signs 8 26 0x8097908787a3a78370838073809290a170a1a37171a0312087a982a971a970a9a3983298a0989387a964879390837083a09280929382a452a05282a982a6a265a9649651 box36640_2_gram4_run0_eq (run_from_eq row36640Orientation.signs 8 18 0x8097908787a3a78370838073809290a170a1a37171a0312087a982a971a970a9a3983298a0989387a964879390837083a0928092 box36640_2_gram4_run8_eq (run_from_eq row36640Orientation.signs 8 10 0x8097908787a3a78370838073809290a170a1a37171a0312087a982a971a970a9a3983298 box36640_2_gram4_run16_eq (run_from_eq row36640Orientation.signs 8 2 0x8097908787a3a78370838073809290a170a1a371 box36640_2_gram4_run24_eq (box36640_2_gram4_run32_eq))))

def box36640_2_gram4 : Tree 11 := .close 34 0x8097908787a3a78370838073809290a170a1a37171a0312087a982a971a970a9a3983298a0989387a964879390837083a09280929382a452a05282a982a6a265a9649651
private theorem box36640_2_gram4_checked : box36640_2_gram4.checkToFrom row36640Orientation.signs (fun _ => false) box36640_2_gram3_left = true :=
  Tree.checkToFrom_close_eq box36640_2_gram4_run (by decide +kernel)

private def box36640_2_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_2_gram3_right.bind (run row36640Orientation.signs 1 0xa465))).map Grid.toRows)
private def box36640_2_gram5_run0 : Option (Grid 11) := box36640_2_gram5_run0Rows.map Grid.ofRows
private theorem box36640_2_gram5_run0_eq : (box36640_2_gram3_right.bind (run row36640Orientation.signs 1 0xa465)) = box36640_2_gram5_run0 := by decide +kernel

private theorem box36640_2_gram5_run : box36640_2_gram3_right.bind (run row36640Orientation.signs 1 0xa465) = box36640_2_gram5_run0 :=
  box36640_2_gram5_run0_eq

private def box36640_2_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_2_gram5_run0 0 0 5 6 (77220725996840) false).map Grid.toRows)
private def box36640_2_gram5_left : Option (Grid 11) := box36640_2_gram5_leftRows.map Grid.ofRows
private theorem box36640_2_gram5_left_eq : splitChild? row36640Orientation.signs box36640_2_gram5_run0 0 0 5 6 (77220725996840) false = box36640_2_gram5_left := by decide +kernel

private def box36640_2_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_2_gram5_run0 0 0 5 6 (77220725996840) true).map Grid.toRows)
private def box36640_2_gram5_right : Option (Grid 11) := box36640_2_gram5_rightRows.map Grid.ofRows
private theorem box36640_2_gram5_right_eq : splitChild? row36640Orientation.signs box36640_2_gram5_run0 0 0 5 6 (77220725996840) true = box36640_2_gram5_right := by decide +kernel

private def box36640_2_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_2_gram5_left.bind (run row36640Orientation.signs 8 0xa097a087a96487937083807380929382984270a196419041829087a982a971a99387a4656194a96496549254915490835492a0928092a0624051502182a982a642a6a465a2652165a964615260529651))).map Grid.toRows)
private def box36640_2_gram6_run0 : Option (Grid 11) := box36640_2_gram6_run0Rows.map Grid.ofRows
private theorem box36640_2_gram6_run0_eq : (box36640_2_gram5_left.bind (run row36640Orientation.signs 8 0xa097a087a96487937083807380929382984270a196419041829087a982a971a99387a4656194a96496549254915490835492a0928092a0624051502182a982a642a6a465a2652165a964615260529651)) = box36640_2_gram6_run0 := by decide +kernel

private def box36640_2_gram6_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_2_gram6_run0.bind (run row36640Orientation.signs 8 0xa097a087a96487937083807380929382984270a196419041829087a982a971a99387a4656194a96496549254915490835492a0928092a0624051502182a982a6))).map Grid.toRows)
private def box36640_2_gram6_run8 : Option (Grid 11) := box36640_2_gram6_run8Rows.map Grid.ofRows
private theorem box36640_2_gram6_run8_eq : (box36640_2_gram6_run0.bind (run row36640Orientation.signs 8 0xa097a087a96487937083807380929382984270a196419041829087a982a971a99387a4656194a96496549254915490835492a0928092a0624051502182a982a6)) = box36640_2_gram6_run8 := by decide +kernel

private def box36640_2_gram6_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_2_gram6_run8.bind (run row36640Orientation.signs 8 0xa097a087a96487937083807380929382984270a196419041829087a982a971a99387a4656194a9649654925491549083))).map Grid.toRows)
private def box36640_2_gram6_run16 : Option (Grid 11) := box36640_2_gram6_run16Rows.map Grid.ofRows
private theorem box36640_2_gram6_run16_eq : (box36640_2_gram6_run8.bind (run row36640Orientation.signs 8 0xa097a087a96487937083807380929382984270a196419041829087a982a971a99387a4656194a9649654925491549083)) = box36640_2_gram6_run16 := by decide +kernel

private def box36640_2_gram6_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_2_gram6_run16.bind (run row36640Orientation.signs 8 0xa097a087a96487937083807380929382984270a196419041829087a982a971a9))).map Grid.toRows)
private def box36640_2_gram6_run24 : Option (Grid 11) := box36640_2_gram6_run24Rows.map Grid.ofRows
private theorem box36640_2_gram6_run24_eq : (box36640_2_gram6_run16.bind (run row36640Orientation.signs 8 0xa097a087a96487937083807380929382984270a196419041829087a982a971a9)) = box36640_2_gram6_run24 := by decide +kernel

private def box36640_2_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_2_gram6_run24.bind (run row36640Orientation.signs 8 0xa097a087a96487937083807380929382))).map Grid.toRows)
private def box36640_2_gram6_run32 : Option (Grid 11) := box36640_2_gram6_run32Rows.map Grid.ofRows
private theorem box36640_2_gram6_run32_eq : (box36640_2_gram6_run24.bind (run row36640Orientation.signs 8 0xa097a087a96487937083807380929382)) = box36640_2_gram6_run32 := by decide +kernel

private theorem box36640_2_gram6_run : box36640_2_gram5_left.bind (run row36640Orientation.signs 40 0xa097a087a96487937083807380929382984270a196419041829087a982a971a99387a4656194a96496549254915490835492a0928092a0624051502182a982a642a6a465a2652165a964615260529651) = box36640_2_gram6_run32 :=
  run_from_eq row36640Orientation.signs 8 32 0xa097a087a96487937083807380929382984270a196419041829087a982a971a99387a4656194a96496549254915490835492a0928092a0624051502182a982a642a6a465a2652165a964615260529651 box36640_2_gram6_run0_eq (run_from_eq row36640Orientation.signs 8 24 0xa097a087a96487937083807380929382984270a196419041829087a982a971a99387a4656194a96496549254915490835492a0928092a0624051502182a982a6 box36640_2_gram6_run8_eq (run_from_eq row36640Orientation.signs 8 16 0xa097a087a96487937083807380929382984270a196419041829087a982a971a99387a4656194a9649654925491549083 box36640_2_gram6_run16_eq (run_from_eq row36640Orientation.signs 8 8 0xa097a087a96487937083807380929382984270a196419041829087a982a971a9 box36640_2_gram6_run24_eq (box36640_2_gram6_run32_eq))))

def box36640_2_gram6 : Tree 11 := .close 40 0xa097a087a96487937083807380929382984270a196419041829087a982a971a99387a4656194a96496549254915490835492a0928092a0624051502182a982a642a6a465a2652165a964615260529651
private theorem box36640_2_gram6_checked : box36640_2_gram6.checkToFrom row36640Orientation.signs (fun _ => false) box36640_2_gram5_left = true :=
  Tree.checkToFrom_close_eq box36640_2_gram6_run (by decide +kernel)

private def box36640_2_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_2_gram5_right.bind (run row36640Orientation.signs 8 0x9673934263a163719641312032a971a943a8a3989387a1656194a9649654925487a35492a392a452a94242a6a26561529651))).map Grid.toRows)
private def box36640_2_gram7_run0 : Option (Grid 11) := box36640_2_gram7_run0Rows.map Grid.ofRows
private theorem box36640_2_gram7_run0_eq : (box36640_2_gram5_right.bind (run row36640Orientation.signs 8 0x9673934263a163719641312032a971a943a8a3989387a1656194a9649654925487a35492a392a452a94242a6a26561529651)) = box36640_2_gram7_run0 := by decide +kernel

private def box36640_2_gram7_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_2_gram7_run0.bind (run row36640Orientation.signs 8 0x9673934263a163719641312032a971a943a8a3989387a1656194a9649654925487a3))).map Grid.toRows)
private def box36640_2_gram7_run8 : Option (Grid 11) := box36640_2_gram7_run8Rows.map Grid.ofRows
private theorem box36640_2_gram7_run8_eq : (box36640_2_gram7_run0.bind (run row36640Orientation.signs 8 0x9673934263a163719641312032a971a943a8a3989387a1656194a9649654925487a3)) = box36640_2_gram7_run8 := by decide +kernel

private def box36640_2_gram7_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_2_gram7_run8.bind (run row36640Orientation.signs 8 0x9673934263a163719641312032a971a943a8))).map Grid.toRows)
private def box36640_2_gram7_run16 : Option (Grid 11) := box36640_2_gram7_run16Rows.map Grid.ofRows
private theorem box36640_2_gram7_run16_eq : (box36640_2_gram7_run8.bind (run row36640Orientation.signs 8 0x9673934263a163719641312032a971a943a8)) = box36640_2_gram7_run16 := by decide +kernel

private def box36640_2_gram7_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_2_gram7_run16.bind (run row36640Orientation.signs 1 0x9673))).map Grid.toRows)
private def box36640_2_gram7_run24 : Option (Grid 11) := box36640_2_gram7_run24Rows.map Grid.ofRows
private theorem box36640_2_gram7_run24_eq : (box36640_2_gram7_run16.bind (run row36640Orientation.signs 1 0x9673)) = box36640_2_gram7_run24 := by decide +kernel

private theorem box36640_2_gram7_run : box36640_2_gram5_right.bind (run row36640Orientation.signs 25 0x9673934263a163719641312032a971a943a8a3989387a1656194a9649654925487a35492a392a452a94242a6a26561529651) = box36640_2_gram7_run24 :=
  run_from_eq row36640Orientation.signs 8 17 0x9673934263a163719641312032a971a943a8a3989387a1656194a9649654925487a35492a392a452a94242a6a26561529651 box36640_2_gram7_run0_eq (run_from_eq row36640Orientation.signs 8 9 0x9673934263a163719641312032a971a943a8a3989387a1656194a9649654925487a3 box36640_2_gram7_run8_eq (run_from_eq row36640Orientation.signs 8 1 0x9673934263a163719641312032a971a943a8 box36640_2_gram7_run16_eq (box36640_2_gram7_run24_eq)))

def box36640_2_gram7 : Tree 11 := .close 25 0x9673934263a163719641312032a971a943a8a3989387a1656194a9649654925487a35492a392a452a94242a6a26561529651
private theorem box36640_2_gram7_checked : box36640_2_gram7.checkToFrom row36640Orientation.signs (fun _ => false) box36640_2_gram5_right = true :=
  Tree.checkToFrom_close_eq box36640_2_gram7_run (by decide +kernel)

def box36640_2_gram5 : Tree 11 := .split 1 0xa465 5 6 (77220725996840) box36640_2_gram6 box36640_2_gram7
private theorem box36640_2_gram5_checked : box36640_2_gram5.checkToFrom row36640Orientation.signs (fun _ => false) box36640_2_gram3_right = true :=
  Tree.checkToFrom_split_eq box36640_2_gram5_run box36640_2_gram5_left_eq box36640_2_gram5_right_eq box36640_2_gram6_checked box36640_2_gram7_checked

def box36640_2_gram3 : Tree 11 := .split 12 0x32109041312032104051502131203210219492549154a452 5 6 (53563405370541) box36640_2_gram4 box36640_2_gram5
private theorem box36640_2_gram3_checked : box36640_2_gram3.checkToFrom row36640Orientation.signs (fun _ => false) box36640_2_gram2_left = true :=
  Tree.checkToFrom_split_eq box36640_2_gram3_run box36640_2_gram3_left_eq box36640_2_gram3_right_eq box36640_2_gram4_checked box36640_2_gram5_checked

private def box36640_2_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_2_gram2_right.bind (run row36640Orientation.signs 2 0x21949154))).map Grid.toRows)
private def box36640_2_gram8_run0 : Option (Grid 11) := box36640_2_gram8_run0Rows.map Grid.ofRows
private theorem box36640_2_gram8_run0_eq : (box36640_2_gram2_right.bind (run row36640Orientation.signs 2 0x21949154)) = box36640_2_gram8_run0 := by decide +kernel

private theorem box36640_2_gram8_run : box36640_2_gram2_right.bind (run row36640Orientation.signs 2 0x21949154) = box36640_2_gram8_run0 :=
  box36640_2_gram8_run0_eq

private def box36640_2_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_2_gram8_run0 0 0 5 6 (53563405370541) false).map Grid.toRows)
private def box36640_2_gram8_left : Option (Grid 11) := box36640_2_gram8_leftRows.map Grid.ofRows
private theorem box36640_2_gram8_left_eq : splitChild? row36640Orientation.signs box36640_2_gram8_run0 0 0 5 6 (53563405370541) false = box36640_2_gram8_left := by decide +kernel

private def box36640_2_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_2_gram8_run0 0 0 5 6 (53563405370541) true).map Grid.toRows)
private def box36640_2_gram8_right : Option (Grid 11) := box36640_2_gram8_rightRows.map Grid.ofRows
private theorem box36640_2_gram8_right_eq : splitChild? row36640Orientation.signs box36640_2_gram8_run0 0 0 5 6 (53563405370541) true = box36640_2_gram8_right := by decide +kernel

private def box36640_2_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_2_gram8_left.bind (run row36640Orientation.signs 8 0x321031203210a0626052502121a6a2659651))).map Grid.toRows)
private def box36640_2_gram9_run0 : Option (Grid 11) := box36640_2_gram9_run0Rows.map Grid.ofRows
private theorem box36640_2_gram9_run0_eq : (box36640_2_gram8_left.bind (run row36640Orientation.signs 8 0x321031203210a0626052502121a6a2659651)) = box36640_2_gram9_run0 := by decide +kernel

private def box36640_2_gram9_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_2_gram9_run0.bind (run row36640Orientation.signs 1 0x3210))).map Grid.toRows)
private def box36640_2_gram9_run8 : Option (Grid 11) := box36640_2_gram9_run8Rows.map Grid.ofRows
private theorem box36640_2_gram9_run8_eq : (box36640_2_gram9_run0.bind (run row36640Orientation.signs 1 0x3210)) = box36640_2_gram9_run8 := by decide +kernel

private theorem box36640_2_gram9_run : box36640_2_gram8_left.bind (run row36640Orientation.signs 9 0x321031203210a0626052502121a6a2659651) = box36640_2_gram9_run8 :=
  run_from_eq row36640Orientation.signs 8 1 0x321031203210a0626052502121a6a2659651 box36640_2_gram9_run0_eq (box36640_2_gram9_run8_eq)

private def box36640_2_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_2_gram9_run8 0 0 4 5 (77220725996840) false).map Grid.toRows)
private def box36640_2_gram9_left : Option (Grid 11) := box36640_2_gram9_leftRows.map Grid.ofRows
private theorem box36640_2_gram9_left_eq : splitChild? row36640Orientation.signs box36640_2_gram9_run8 0 0 4 5 (77220725996840) false = box36640_2_gram9_left := by decide +kernel

private def box36640_2_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_2_gram9_run8 0 0 4 5 (77220725996840) true).map Grid.toRows)
private def box36640_2_gram9_right : Option (Grid 11) := box36640_2_gram9_rightRows.map Grid.ofRows
private theorem box36640_2_gram9_right_eq : splitChild? row36640Orientation.signs box36640_2_gram9_run8 0 0 4 5 (77220725996840) true = box36640_2_gram9_right := by decide +kernel

private def box36640_2_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_2_gram9_left.bind (run row36640Orientation.signs 8 0x809790878793708380738092938290a170a1905187a982a971a9a96496549154a4524251))).map Grid.toRows)
private def box36640_2_gram10_run0 : Option (Grid 11) := box36640_2_gram10_run0Rows.map Grid.ofRows
private theorem box36640_2_gram10_run0_eq : (box36640_2_gram9_left.bind (run row36640Orientation.signs 8 0x809790878793708380738092938290a170a1905187a982a971a9a96496549154a4524251)) = box36640_2_gram10_run0 := by decide +kernel

private def box36640_2_gram10_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_2_gram10_run0.bind (run row36640Orientation.signs 8 0x809790878793708380738092938290a170a19051))).map Grid.toRows)
private def box36640_2_gram10_run8 : Option (Grid 11) := box36640_2_gram10_run8Rows.map Grid.ofRows
private theorem box36640_2_gram10_run8_eq : (box36640_2_gram10_run0.bind (run row36640Orientation.signs 8 0x809790878793708380738092938290a170a19051)) = box36640_2_gram10_run8 := by decide +kernel

private def box36640_2_gram10_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_2_gram10_run8.bind (run row36640Orientation.signs 2 0x80979087))).map Grid.toRows)
private def box36640_2_gram10_run16 : Option (Grid 11) := box36640_2_gram10_run16Rows.map Grid.ofRows
private theorem box36640_2_gram10_run16_eq : (box36640_2_gram10_run8.bind (run row36640Orientation.signs 2 0x80979087)) = box36640_2_gram10_run16 := by decide +kernel

private theorem box36640_2_gram10_run : box36640_2_gram9_left.bind (run row36640Orientation.signs 18 0x809790878793708380738092938290a170a1905187a982a971a9a96496549154a4524251) = box36640_2_gram10_run16 :=
  run_from_eq row36640Orientation.signs 8 10 0x809790878793708380738092938290a170a1905187a982a971a9a96496549154a4524251 box36640_2_gram10_run0_eq (run_from_eq row36640Orientation.signs 8 2 0x809790878793708380738092938290a170a19051 box36640_2_gram10_run8_eq (box36640_2_gram10_run16_eq))

def box36640_2_gram10 : Tree 11 := .close 18 0x809790878793708380738092938290a170a1905187a982a971a9a96496549154a4524251
private theorem box36640_2_gram10_checked : box36640_2_gram10.checkToFrom row36640Orientation.signs (fun _ => false) box36640_2_gram9_left = true :=
  Tree.checkToFrom_close_eq box36640_2_gram10_run (by decide +kernel)

private def box36640_2_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_2_gram9_right.bind (run row36640Orientation.signs 8 0xa761a73171303120321031a9a3983298938721a6a165879393a170a1a9617130312082a971a9a39882a671946194a96496549154a4524251))).map Grid.toRows)
private def box36640_2_gram11_run0 : Option (Grid 11) := box36640_2_gram11_run0Rows.map Grid.ofRows
private theorem box36640_2_gram11_run0_eq : (box36640_2_gram9_right.bind (run row36640Orientation.signs 8 0xa761a73171303120321031a9a3983298938721a6a165879393a170a1a9617130312082a971a9a39882a671946194a96496549154a4524251)) = box36640_2_gram11_run0 := by decide +kernel

private def box36640_2_gram11_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_2_gram11_run0.bind (run row36640Orientation.signs 8 0xa761a73171303120321031a9a3983298938721a6a165879393a170a1a9617130312082a971a9a398))).map Grid.toRows)
private def box36640_2_gram11_run8 : Option (Grid 11) := box36640_2_gram11_run8Rows.map Grid.ofRows
private theorem box36640_2_gram11_run8_eq : (box36640_2_gram11_run0.bind (run row36640Orientation.signs 8 0xa761a73171303120321031a9a3983298938721a6a165879393a170a1a9617130312082a971a9a398)) = box36640_2_gram11_run8 := by decide +kernel

private def box36640_2_gram11_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_2_gram11_run8.bind (run row36640Orientation.signs 8 0xa761a73171303120321031a9a3983298938721a6a1658793))).map Grid.toRows)
private def box36640_2_gram11_run16 : Option (Grid 11) := box36640_2_gram11_run16Rows.map Grid.ofRows
private theorem box36640_2_gram11_run16_eq : (box36640_2_gram11_run8.bind (run row36640Orientation.signs 8 0xa761a73171303120321031a9a3983298938721a6a1658793)) = box36640_2_gram11_run16 := by decide +kernel

private def box36640_2_gram11_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_2_gram11_run16.bind (run row36640Orientation.signs 4 0xa761a73171303120))).map Grid.toRows)
private def box36640_2_gram11_run24 : Option (Grid 11) := box36640_2_gram11_run24Rows.map Grid.ofRows
private theorem box36640_2_gram11_run24_eq : (box36640_2_gram11_run16.bind (run row36640Orientation.signs 4 0xa761a73171303120)) = box36640_2_gram11_run24 := by decide +kernel

private theorem box36640_2_gram11_run : box36640_2_gram9_right.bind (run row36640Orientation.signs 28 0xa761a73171303120321031a9a3983298938721a6a165879393a170a1a9617130312082a971a9a39882a671946194a96496549154a4524251) = box36640_2_gram11_run24 :=
  run_from_eq row36640Orientation.signs 8 20 0xa761a73171303120321031a9a3983298938721a6a165879393a170a1a9617130312082a971a9a39882a671946194a96496549154a4524251 box36640_2_gram11_run0_eq (run_from_eq row36640Orientation.signs 8 12 0xa761a73171303120321031a9a3983298938721a6a165879393a170a1a9617130312082a971a9a398 box36640_2_gram11_run8_eq (run_from_eq row36640Orientation.signs 8 4 0xa761a73171303120321031a9a3983298938721a6a1658793 box36640_2_gram11_run16_eq (box36640_2_gram11_run24_eq)))

def box36640_2_gram11 : Tree 11 := .close 28 0xa761a73171303120321031a9a3983298938721a6a165879393a170a1a9617130312082a971a9a39882a671946194a96496549154a4524251
private theorem box36640_2_gram11_checked : box36640_2_gram11.checkToFrom row36640Orientation.signs (fun _ => false) box36640_2_gram9_right = true :=
  Tree.checkToFrom_close_eq box36640_2_gram11_run (by decide +kernel)

def box36640_2_gram9 : Tree 11 := .split 9 0x321031203210a0626052502121a6a2659651 4 5 (77220725996840) box36640_2_gram10 box36640_2_gram11
private theorem box36640_2_gram9_checked : box36640_2_gram9.checkToFrom row36640Orientation.signs (fun _ => false) box36640_2_gram8_left = true :=
  Tree.checkToFrom_split_eq box36640_2_gram9_run box36640_2_gram9_left_eq box36640_2_gram9_right_eq box36640_2_gram10_checked box36640_2_gram11_checked

private theorem box36640_2_gram12_run : box36640_2_gram8_right.bind (run row36640Orientation.signs 0 0x0) = box36640_2_gram8_right :=
  run_from_zero row36640Orientation.signs 0 box36640_2_gram8_right

private def box36640_2_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_2_gram8_right 0 0 4 5 (77220725996840) false).map Grid.toRows)
private def box36640_2_gram12_left : Option (Grid 11) := box36640_2_gram12_leftRows.map Grid.ofRows
private theorem box36640_2_gram12_left_eq : splitChild? row36640Orientation.signs box36640_2_gram8_right 0 0 4 5 (77220725996840) false = box36640_2_gram12_left := by decide +kernel

private def box36640_2_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_2_gram8_right 0 0 4 5 (77220725996840) true).map Grid.toRows)
private def box36640_2_gram12_right : Option (Grid 11) := box36640_2_gram12_rightRows.map Grid.ofRows
private theorem box36640_2_gram12_right_eq : splitChild? row36640Orientation.signs box36640_2_gram8_right 0 0 4 5 (77220725996840) true = box36640_2_gram12_right := by decide +kernel

private def box36640_2_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_2_gram12_left.bind (run row36640Orientation.signs 8 0x3210312032103120619496549651a46591542154a4524251))).map Grid.toRows)
private def box36640_2_gram13_run0 : Option (Grid 11) := box36640_2_gram13_run0Rows.map Grid.ofRows
private theorem box36640_2_gram13_run0_eq : (box36640_2_gram12_left.bind (run row36640Orientation.signs 8 0x3210312032103120619496549651a46591542154a4524251)) = box36640_2_gram13_run0 := by decide +kernel

private def box36640_2_gram13_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_2_gram13_run0.bind (run row36640Orientation.signs 4 0x3210312032103120))).map Grid.toRows)
private def box36640_2_gram13_run8 : Option (Grid 11) := box36640_2_gram13_run8Rows.map Grid.ofRows
private theorem box36640_2_gram13_run8_eq : (box36640_2_gram13_run0.bind (run row36640Orientation.signs 4 0x3210312032103120)) = box36640_2_gram13_run8 := by decide +kernel

private theorem box36640_2_gram13_run : box36640_2_gram12_left.bind (run row36640Orientation.signs 12 0x3210312032103120619496549651a46591542154a4524251) = box36640_2_gram13_run8 :=
  run_from_eq row36640Orientation.signs 8 4 0x3210312032103120619496549651a46591542154a4524251 box36640_2_gram13_run0_eq (box36640_2_gram13_run8_eq)

private def box36640_2_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_2_gram13_run8 0 0 5 6 (77220725996840) false).map Grid.toRows)
private def box36640_2_gram13_left : Option (Grid 11) := box36640_2_gram13_leftRows.map Grid.ofRows
private theorem box36640_2_gram13_left_eq : splitChild? row36640Orientation.signs box36640_2_gram13_run8 0 0 5 6 (77220725996840) false = box36640_2_gram13_left := by decide +kernel

private def box36640_2_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_2_gram13_run8 0 0 5 6 (77220725996840) true).map Grid.toRows)
private def box36640_2_gram13_right : Option (Grid 11) := box36640_2_gram13_rightRows.map Grid.ofRows
private theorem box36640_2_gram13_right_eq : splitChild? row36640Orientation.signs box36640_2_gram13_run8 0 0 5 6 (77220725996840) true = box36640_2_gram13_right := by decide +kernel

private def box36640_2_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_2_gram13_left.bind (run row36640Orientation.signs 8 0x21737263716363a1637171303120321072a932a971a931a9a3989387a96487939382a462706260529641502182a972a982a642a6a465a2652165a96496546152))).map Grid.toRows)
private def box36640_2_gram14_run0 : Option (Grid 11) := box36640_2_gram14_run0Rows.map Grid.ofRows
private theorem box36640_2_gram14_run0_eq : (box36640_2_gram13_left.bind (run row36640Orientation.signs 8 0x21737263716363a1637171303120321072a932a971a931a9a3989387a96487939382a462706260529641502182a972a982a642a6a465a2652165a96496546152)) = box36640_2_gram14_run0 := by decide +kernel

private def box36640_2_gram14_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_2_gram14_run0.bind (run row36640Orientation.signs 8 0x21737263716363a1637171303120321072a932a971a931a9a3989387a96487939382a462706260529641502182a972a9))).map Grid.toRows)
private def box36640_2_gram14_run8 : Option (Grid 11) := box36640_2_gram14_run8Rows.map Grid.ofRows
private theorem box36640_2_gram14_run8_eq : (box36640_2_gram14_run0.bind (run row36640Orientation.signs 8 0x21737263716363a1637171303120321072a932a971a931a9a3989387a96487939382a462706260529641502182a972a9)) = box36640_2_gram14_run8 := by decide +kernel

private def box36640_2_gram14_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_2_gram14_run8.bind (run row36640Orientation.signs 8 0x21737263716363a1637171303120321072a932a971a931a9a3989387a9648793))).map Grid.toRows)
private def box36640_2_gram14_run16 : Option (Grid 11) := box36640_2_gram14_run16Rows.map Grid.ofRows
private theorem box36640_2_gram14_run16_eq : (box36640_2_gram14_run8.bind (run row36640Orientation.signs 8 0x21737263716363a1637171303120321072a932a971a931a9a3989387a9648793)) = box36640_2_gram14_run16 := by decide +kernel

private def box36640_2_gram14_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_2_gram14_run16.bind (run row36640Orientation.signs 8 0x21737263716363a16371713031203210))).map Grid.toRows)
private def box36640_2_gram14_run24 : Option (Grid 11) := box36640_2_gram14_run24Rows.map Grid.ofRows
private theorem box36640_2_gram14_run24_eq : (box36640_2_gram14_run16.bind (run row36640Orientation.signs 8 0x21737263716363a16371713031203210)) = box36640_2_gram14_run24 := by decide +kernel

private theorem box36640_2_gram14_run : box36640_2_gram13_left.bind (run row36640Orientation.signs 32 0x21737263716363a1637171303120321072a932a971a931a9a3989387a96487939382a462706260529641502182a972a982a642a6a465a2652165a96496546152) = box36640_2_gram14_run24 :=
  run_from_eq row36640Orientation.signs 8 24 0x21737263716363a1637171303120321072a932a971a931a9a3989387a96487939382a462706260529641502182a972a982a642a6a465a2652165a96496546152 box36640_2_gram14_run0_eq (run_from_eq row36640Orientation.signs 8 16 0x21737263716363a1637171303120321072a932a971a931a9a3989387a96487939382a462706260529641502182a972a9 box36640_2_gram14_run8_eq (run_from_eq row36640Orientation.signs 8 8 0x21737263716363a1637171303120321072a932a971a931a9a3989387a9648793 box36640_2_gram14_run16_eq (box36640_2_gram14_run24_eq)))

def box36640_2_gram14 : Tree 11 := .close 32 0x21737263716363a1637171303120321072a932a971a931a9a3989387a96487939382a462706260529641502182a972a982a642a6a465a2652165a96496546152
private theorem box36640_2_gram14_checked : box36640_2_gram14.checkToFrom row36640Orientation.signs (fun _ => false) box36640_2_gram13_left = true :=
  Tree.checkToFrom_close_eq box36640_2_gram14_run (by decide +kernel)

private def box36640_2_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_2_gram13_right.bind (run row36640Orientation.signs 4 0x6541619496546152))).map Grid.toRows)
private def box36640_2_gram15_run0 : Option (Grid 11) := box36640_2_gram15_run0Rows.map Grid.ofRows
private theorem box36640_2_gram15_run0_eq : (box36640_2_gram13_right.bind (run row36640Orientation.signs 4 0x6541619496546152)) = box36640_2_gram15_run0 := by decide +kernel

private theorem box36640_2_gram15_run : box36640_2_gram13_right.bind (run row36640Orientation.signs 4 0x6541619496546152) = box36640_2_gram15_run0 :=
  box36640_2_gram15_run0_eq

def box36640_2_gram15 : Tree 11 := .close 4 0x6541619496546152
private theorem box36640_2_gram15_checked : box36640_2_gram15.checkToFrom row36640Orientation.signs (fun _ => false) box36640_2_gram13_right = true :=
  Tree.checkToFrom_close_eq box36640_2_gram15_run (by decide +kernel)

def box36640_2_gram13 : Tree 11 := .split 12 0x3210312032103120619496549651a46591542154a4524251 5 6 (77220725996840) box36640_2_gram14 box36640_2_gram15
private theorem box36640_2_gram13_checked : box36640_2_gram13.checkToFrom row36640Orientation.signs (fun _ => false) box36640_2_gram12_left = true :=
  Tree.checkToFrom_split_eq box36640_2_gram13_run box36640_2_gram13_left_eq box36640_2_gram13_right_eq box36640_2_gram14_checked box36640_2_gram15_checked

private def box36640_2_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_2_gram12_right.bind (run row36640Orientation.signs 7 0x3210312032103120825491542154))).map Grid.toRows)
private def box36640_2_gram16_run0 : Option (Grid 11) := box36640_2_gram16_run0Rows.map Grid.ofRows
private theorem box36640_2_gram16_run0_eq : (box36640_2_gram12_right.bind (run row36640Orientation.signs 7 0x3210312032103120825491542154)) = box36640_2_gram16_run0 := by decide +kernel

private theorem box36640_2_gram16_run : box36640_2_gram12_right.bind (run row36640Orientation.signs 7 0x3210312032103120825491542154) = box36640_2_gram16_run0 :=
  box36640_2_gram16_run0_eq

private def box36640_2_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_2_gram16_run0 0 0 5 6 (77220725996840) false).map Grid.toRows)
private def box36640_2_gram16_left : Option (Grid 11) := box36640_2_gram16_leftRows.map Grid.ofRows
private theorem box36640_2_gram16_left_eq : splitChild? row36640Orientation.signs box36640_2_gram16_run0 0 0 5 6 (77220725996840) false = box36640_2_gram16_left := by decide +kernel

private def box36640_2_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_2_gram16_run0 0 0 5 6 (77220725996840) true).map Grid.toRows)
private def box36640_2_gram16_right : Option (Grid 11) := box36640_2_gram16_rightRows.map Grid.ofRows
private theorem box36640_2_gram16_right_eq : splitChild? row36640Orientation.signs box36640_2_gram16_run0 0 0 5 6 (77220725996840) true = box36640_2_gram16_right := by decide +kernel

private def box36640_2_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_2_gram16_left.bind (run row36640Orientation.signs 5 0x65416194965461529651))).map Grid.toRows)
private def box36640_2_gram17_run0 : Option (Grid 11) := box36640_2_gram17_run0Rows.map Grid.ofRows
private theorem box36640_2_gram17_run0_eq : (box36640_2_gram16_left.bind (run row36640Orientation.signs 5 0x65416194965461529651)) = box36640_2_gram17_run0 := by decide +kernel

private theorem box36640_2_gram17_run : box36640_2_gram16_left.bind (run row36640Orientation.signs 5 0x65416194965461529651) = box36640_2_gram17_run0 :=
  box36640_2_gram17_run0_eq

def box36640_2_gram17 : Tree 11 := .close 5 0x65416194965461529651
private theorem box36640_2_gram17_checked : box36640_2_gram17.checkToFrom row36640Orientation.signs (fun _ => false) box36640_2_gram16_left = true :=
  Tree.checkToFrom_close_eq box36640_2_gram17_run (by decide +kernel)

private def box36640_2_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_2_gram16_right.bind (run row36640Orientation.signs 8 0x6391936196413160639761949164965491549382605254619251502182a621a6a265a165619491649654865461529651))).map Grid.toRows)
private def box36640_2_gram18_run0 : Option (Grid 11) := box36640_2_gram18_run0Rows.map Grid.ofRows
private theorem box36640_2_gram18_run0_eq : (box36640_2_gram16_right.bind (run row36640Orientation.signs 8 0x6391936196413160639761949164965491549382605254619251502182a621a6a265a165619491649654865461529651)) = box36640_2_gram18_run0 := by decide +kernel

private def box36640_2_gram18_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_2_gram18_run0.bind (run row36640Orientation.signs 8 0x6391936196413160639761949164965491549382605254619251502182a621a6))).map Grid.toRows)
private def box36640_2_gram18_run8 : Option (Grid 11) := box36640_2_gram18_run8Rows.map Grid.ofRows
private theorem box36640_2_gram18_run8_eq : (box36640_2_gram18_run0.bind (run row36640Orientation.signs 8 0x6391936196413160639761949164965491549382605254619251502182a621a6)) = box36640_2_gram18_run8 := by decide +kernel

private def box36640_2_gram18_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_2_gram18_run8.bind (run row36640Orientation.signs 8 0x63919361964131606397619491649654))).map Grid.toRows)
private def box36640_2_gram18_run16 : Option (Grid 11) := box36640_2_gram18_run16Rows.map Grid.ofRows
private theorem box36640_2_gram18_run16_eq : (box36640_2_gram18_run8.bind (run row36640Orientation.signs 8 0x63919361964131606397619491649654)) = box36640_2_gram18_run16 := by decide +kernel

private theorem box36640_2_gram18_run : box36640_2_gram16_right.bind (run row36640Orientation.signs 24 0x6391936196413160639761949164965491549382605254619251502182a621a6a265a165619491649654865461529651) = box36640_2_gram18_run16 :=
  run_from_eq row36640Orientation.signs 8 16 0x6391936196413160639761949164965491549382605254619251502182a621a6a265a165619491649654865461529651 box36640_2_gram18_run0_eq (run_from_eq row36640Orientation.signs 8 8 0x6391936196413160639761949164965491549382605254619251502182a621a6 box36640_2_gram18_run8_eq (box36640_2_gram18_run16_eq))

def box36640_2_gram18 : Tree 11 := .close 24 0x6391936196413160639761949164965491549382605254619251502182a621a6a265a165619491649654865461529651
private theorem box36640_2_gram18_checked : box36640_2_gram18.checkToFrom row36640Orientation.signs (fun _ => false) box36640_2_gram16_right = true :=
  Tree.checkToFrom_close_eq box36640_2_gram18_run (by decide +kernel)

def box36640_2_gram16 : Tree 11 := .split 7 0x3210312032103120825491542154 5 6 (77220725996840) box36640_2_gram17 box36640_2_gram18
private theorem box36640_2_gram16_checked : box36640_2_gram16.checkToFrom row36640Orientation.signs (fun _ => false) box36640_2_gram12_right = true :=
  Tree.checkToFrom_split_eq box36640_2_gram16_run box36640_2_gram16_left_eq box36640_2_gram16_right_eq box36640_2_gram17_checked box36640_2_gram18_checked

def box36640_2_gram12 : Tree 11 := .split 0 0x0 4 5 (77220725996840) box36640_2_gram13 box36640_2_gram16
private theorem box36640_2_gram12_checked : box36640_2_gram12.checkToFrom row36640Orientation.signs (fun _ => false) box36640_2_gram8_right = true :=
  Tree.checkToFrom_split_eq box36640_2_gram12_run box36640_2_gram12_left_eq box36640_2_gram12_right_eq box36640_2_gram13_checked box36640_2_gram16_checked

def box36640_2_gram8 : Tree 11 := .split 2 0x21949154 5 6 (53563405370541) box36640_2_gram9 box36640_2_gram12
private theorem box36640_2_gram8_checked : box36640_2_gram8.checkToFrom row36640Orientation.signs (fun _ => false) box36640_2_gram2_right = true :=
  Tree.checkToFrom_split_eq box36640_2_gram8_run box36640_2_gram8_left_eq box36640_2_gram8_right_eq box36640_2_gram9_checked box36640_2_gram12_checked

def box36640_2_gram2 : Tree 11 := .split 1 0xa265 4 5 (53563405370541) box36640_2_gram3 box36640_2_gram8
private theorem box36640_2_gram2_checked : box36640_2_gram2.checkToFrom row36640Orientation.signs (fun _ => false) box36640_2_gram1_left = true :=
  Tree.checkToFrom_split_eq box36640_2_gram2_run box36640_2_gram2_left_eq box36640_2_gram2_right_eq box36640_2_gram3_checked box36640_2_gram8_checked

private theorem box36640_2_gram19_run : box36640_2_gram1_right.bind (run row36640Orientation.signs 0 0x0) = box36640_2_gram1_right :=
  run_from_zero row36640Orientation.signs 0 box36640_2_gram1_right

private def box36640_2_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_2_gram1_right 0 0 4 5 (53563405370541) false).map Grid.toRows)
private def box36640_2_gram19_left : Option (Grid 11) := box36640_2_gram19_leftRows.map Grid.ofRows
private theorem box36640_2_gram19_left_eq : splitChild? row36640Orientation.signs box36640_2_gram1_right 0 0 4 5 (53563405370541) false = box36640_2_gram19_left := by decide +kernel

private def box36640_2_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_2_gram1_right 0 0 4 5 (53563405370541) true).map Grid.toRows)
private def box36640_2_gram19_right : Option (Grid 11) := box36640_2_gram19_rightRows.map Grid.ofRows
private theorem box36640_2_gram19_right_eq : splitChild? row36640Orientation.signs box36640_2_gram1_right 0 0 4 5 (53563405370541) true = box36640_2_gram19_right := by decide +kernel

private def box36640_2_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_2_gram19_left.bind (run row36640Orientation.signs 8 0x321031203210312032107194a26150213120746521949154))).map Grid.toRows)
private def box36640_2_gram20_run0 : Option (Grid 11) := box36640_2_gram20_run0Rows.map Grid.ofRows
private theorem box36640_2_gram20_run0_eq : (box36640_2_gram19_left.bind (run row36640Orientation.signs 8 0x321031203210312032107194a26150213120746521949154)) = box36640_2_gram20_run0 := by decide +kernel

private def box36640_2_gram20_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_2_gram20_run0.bind (run row36640Orientation.signs 4 0x3210312032103120))).map Grid.toRows)
private def box36640_2_gram20_run8 : Option (Grid 11) := box36640_2_gram20_run8Rows.map Grid.ofRows
private theorem box36640_2_gram20_run8_eq : (box36640_2_gram20_run0.bind (run row36640Orientation.signs 4 0x3210312032103120)) = box36640_2_gram20_run8 := by decide +kernel

private theorem box36640_2_gram20_run : box36640_2_gram19_left.bind (run row36640Orientation.signs 12 0x321031203210312032107194a26150213120746521949154) = box36640_2_gram20_run8 :=
  run_from_eq row36640Orientation.signs 8 4 0x321031203210312032107194a26150213120746521949154 box36640_2_gram20_run0_eq (box36640_2_gram20_run8_eq)

private def box36640_2_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_2_gram20_run8 0 0 5 6 (148192687875738) false).map Grid.toRows)
private def box36640_2_gram20_left : Option (Grid 11) := box36640_2_gram20_leftRows.map Grid.ofRows
private theorem box36640_2_gram20_left_eq : splitChild? row36640Orientation.signs box36640_2_gram20_run8 0 0 5 6 (148192687875738) false = box36640_2_gram20_left := by decide +kernel

private def box36640_2_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_2_gram20_run8 0 0 5 6 (148192687875738) true).map Grid.toRows)
private def box36640_2_gram20_right : Option (Grid 11) := box36640_2_gram20_rightRows.map Grid.ofRows
private theorem box36640_2_gram20_right_eq : splitChild? row36640Orientation.signs box36640_2_gram20_run8 0 0 5 6 (148192687875738) true = box36640_2_gram20_right := by decide +kernel

private def box36640_2_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_2_gram20_left.bind (run row36640Orientation.signs 2 0xa452a265))).map Grid.toRows)
private def box36640_2_gram21_run0 : Option (Grid 11) := box36640_2_gram21_run0Rows.map Grid.ofRows
private theorem box36640_2_gram21_run0_eq : (box36640_2_gram20_left.bind (run row36640Orientation.signs 2 0xa452a265)) = box36640_2_gram21_run0 := by decide +kernel

private theorem box36640_2_gram21_run : box36640_2_gram20_left.bind (run row36640Orientation.signs 2 0xa452a265) = box36640_2_gram21_run0 :=
  box36640_2_gram21_run0_eq

private def box36640_2_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_2_gram21_run0 0 0 4 5 (29906084744242) false).map Grid.toRows)
private def box36640_2_gram21_left : Option (Grid 11) := box36640_2_gram21_leftRows.map Grid.ofRows
private theorem box36640_2_gram21_left_eq : splitChild? row36640Orientation.signs box36640_2_gram21_run0 0 0 4 5 (29906084744242) false = box36640_2_gram21_left := by decide +kernel

private def box36640_2_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_2_gram21_run0 0 0 4 5 (29906084744242) true).map Grid.toRows)
private def box36640_2_gram21_right : Option (Grid 11) := box36640_2_gram21_rightRows.map Grid.ofRows
private theorem box36640_2_gram21_right_eq : splitChild? row36640Orientation.signs box36640_2_gram21_run0 0 0 4 5 (29906084744242) true = box36640_2_gram21_right := by decide +kernel

private def box36640_2_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_2_gram21_left.bind (run row36640Orientation.signs 1 0x9541))).map Grid.toRows)
private def box36640_2_gram22_run0 : Option (Grid 11) := box36640_2_gram22_run0Rows.map Grid.ofRows
private theorem box36640_2_gram22_run0_eq : (box36640_2_gram21_left.bind (run row36640Orientation.signs 1 0x9541)) = box36640_2_gram22_run0 := by decide +kernel

private theorem box36640_2_gram22_run : box36640_2_gram21_left.bind (run row36640Orientation.signs 1 0x9541) = box36640_2_gram22_run0 :=
  box36640_2_gram22_run0_eq

def box36640_2_gram22 : Tree 11 := .close 1 0x9541
private theorem box36640_2_gram22_checked : box36640_2_gram22.checkToFrom row36640Orientation.signs (fun _ => false) box36640_2_gram21_left = true :=
  Tree.checkToFrom_close_eq box36640_2_gram22_run (by decide +kernel)

private def box36640_2_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_2_gram21_right.bind (run row36640Orientation.signs 5 0x82304051502186542154))).map Grid.toRows)
private def box36640_2_gram23_run0 : Option (Grid 11) := box36640_2_gram23_run0Rows.map Grid.ofRows
private theorem box36640_2_gram23_run0_eq : (box36640_2_gram21_right.bind (run row36640Orientation.signs 5 0x82304051502186542154)) = box36640_2_gram23_run0 := by decide +kernel

private theorem box36640_2_gram23_run : box36640_2_gram21_right.bind (run row36640Orientation.signs 5 0x82304051502186542154) = box36640_2_gram23_run0 :=
  box36640_2_gram23_run0_eq

private def box36640_2_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_2_gram23_run0 0 0 5 6 (124535367249439) false).map Grid.toRows)
private def box36640_2_gram23_left : Option (Grid 11) := box36640_2_gram23_leftRows.map Grid.ofRows
private theorem box36640_2_gram23_left_eq : splitChild? row36640Orientation.signs box36640_2_gram23_run0 0 0 5 6 (124535367249439) false = box36640_2_gram23_left := by decide +kernel

private def box36640_2_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_2_gram23_run0 0 0 5 6 (124535367249439) true).map Grid.toRows)
private def box36640_2_gram23_right : Option (Grid 11) := box36640_2_gram23_rightRows.map Grid.ofRows
private theorem box36640_2_gram23_right_eq : splitChild? row36640Orientation.signs box36640_2_gram23_run0 0 0 5 6 (124535367249439) true = box36640_2_gram23_right := by decide +kernel

private def box36640_2_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_2_gram23_left.bind (run row36640Orientation.signs 8 0xa492a982a4829842a4618290823082a932a993a8a3989387a465a165a9649654925487a39083a3928092a952a9425461904182a642a6a465a26561949164965461529651))).map Grid.toRows)
private def box36640_2_gram24_run0 : Option (Grid 11) := box36640_2_gram24_run0Rows.map Grid.ofRows
private theorem box36640_2_gram24_run0_eq : (box36640_2_gram23_left.bind (run row36640Orientation.signs 8 0xa492a982a4829842a4618290823082a932a993a8a3989387a465a165a9649654925487a39083a3928092a952a9425461904182a642a6a465a26561949164965461529651)) = box36640_2_gram24_run0 := by decide +kernel

private def box36640_2_gram24_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_2_gram24_run0.bind (run row36640Orientation.signs 8 0xa492a982a4829842a4618290823082a932a993a8a3989387a465a165a9649654925487a39083a3928092a952a9425461904182a6))).map Grid.toRows)
private def box36640_2_gram24_run8 : Option (Grid 11) := box36640_2_gram24_run8Rows.map Grid.ofRows
private theorem box36640_2_gram24_run8_eq : (box36640_2_gram24_run0.bind (run row36640Orientation.signs 8 0xa492a982a4829842a4618290823082a932a993a8a3989387a465a165a9649654925487a39083a3928092a952a9425461904182a6)) = box36640_2_gram24_run8 := by decide +kernel

private def box36640_2_gram24_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_2_gram24_run8.bind (run row36640Orientation.signs 8 0xa492a982a4829842a4618290823082a932a993a8a3989387a465a165a9649654925487a3))).map Grid.toRows)
private def box36640_2_gram24_run16 : Option (Grid 11) := box36640_2_gram24_run16Rows.map Grid.ofRows
private theorem box36640_2_gram24_run16_eq : (box36640_2_gram24_run8.bind (run row36640Orientation.signs 8 0xa492a982a4829842a4618290823082a932a993a8a3989387a465a165a9649654925487a3)) = box36640_2_gram24_run16 := by decide +kernel

private def box36640_2_gram24_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_2_gram24_run16.bind (run row36640Orientation.signs 8 0xa492a982a4829842a4618290823082a932a993a8))).map Grid.toRows)
private def box36640_2_gram24_run24 : Option (Grid 11) := box36640_2_gram24_run24Rows.map Grid.ofRows
private theorem box36640_2_gram24_run24_eq : (box36640_2_gram24_run16.bind (run row36640Orientation.signs 8 0xa492a982a4829842a4618290823082a932a993a8)) = box36640_2_gram24_run24 := by decide +kernel

private def box36640_2_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_2_gram24_run24.bind (run row36640Orientation.signs 2 0xa492a982))).map Grid.toRows)
private def box36640_2_gram24_run32 : Option (Grid 11) := box36640_2_gram24_run32Rows.map Grid.ofRows
private theorem box36640_2_gram24_run32_eq : (box36640_2_gram24_run24.bind (run row36640Orientation.signs 2 0xa492a982)) = box36640_2_gram24_run32 := by decide +kernel

private theorem box36640_2_gram24_run : box36640_2_gram23_left.bind (run row36640Orientation.signs 34 0xa492a982a4829842a4618290823082a932a993a8a3989387a465a165a9649654925487a39083a3928092a952a9425461904182a642a6a465a26561949164965461529651) = box36640_2_gram24_run32 :=
  run_from_eq row36640Orientation.signs 8 26 0xa492a982a4829842a4618290823082a932a993a8a3989387a465a165a9649654925487a39083a3928092a952a9425461904182a642a6a465a26561949164965461529651 box36640_2_gram24_run0_eq (run_from_eq row36640Orientation.signs 8 18 0xa492a982a4829842a4618290823082a932a993a8a3989387a465a165a9649654925487a39083a3928092a952a9425461904182a6 box36640_2_gram24_run8_eq (run_from_eq row36640Orientation.signs 8 10 0xa492a982a4829842a4618290823082a932a993a8a3989387a465a165a9649654925487a3 box36640_2_gram24_run16_eq (run_from_eq row36640Orientation.signs 8 2 0xa492a982a4829842a4618290823082a932a993a8 box36640_2_gram24_run24_eq (box36640_2_gram24_run32_eq))))

def box36640_2_gram24 : Tree 11 := .close 34 0xa492a982a4829842a4618290823082a932a993a8a3989387a465a165a9649654925487a39083a3928092a952a9425461904182a642a6a465a26561949164965461529651
private theorem box36640_2_gram24_checked : box36640_2_gram24.checkToFrom row36640Orientation.signs (fun _ => false) box36640_2_gram23_left = true :=
  Tree.checkToFrom_close_eq box36640_2_gram24_run (by decide +kernel)

private def box36640_2_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_2_gram23_right.bind (run row36640Orientation.signs 8 0xa120a210a083a392a09280929382a952905182a982a6a975a265a05275615061))).map Grid.toRows)
private def box36640_2_gram25_run0 : Option (Grid 11) := box36640_2_gram25_run0Rows.map Grid.ofRows
private theorem box36640_2_gram25_run0_eq : (box36640_2_gram23_right.bind (run row36640Orientation.signs 8 0xa120a210a083a392a09280929382a952905182a982a6a975a265a05275615061)) = box36640_2_gram25_run0 := by decide +kernel

private def box36640_2_gram25_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_2_gram25_run0.bind (run row36640Orientation.signs 8 0xa120a210a083a392a09280929382a952))).map Grid.toRows)
private def box36640_2_gram25_run8 : Option (Grid 11) := box36640_2_gram25_run8Rows.map Grid.ofRows
private theorem box36640_2_gram25_run8_eq : (box36640_2_gram25_run0.bind (run row36640Orientation.signs 8 0xa120a210a083a392a09280929382a952)) = box36640_2_gram25_run8 := by decide +kernel

private theorem box36640_2_gram25_run : box36640_2_gram23_right.bind (run row36640Orientation.signs 16 0xa120a210a083a392a09280929382a952905182a982a6a975a265a05275615061) = box36640_2_gram25_run8 :=
  run_from_eq row36640Orientation.signs 8 8 0xa120a210a083a392a09280929382a952905182a982a6a975a265a05275615061 box36640_2_gram25_run0_eq (box36640_2_gram25_run8_eq)

def box36640_2_gram25 : Tree 11 := .close 16 0xa120a210a083a392a09280929382a952905182a982a6a975a265a05275615061
private theorem box36640_2_gram25_checked : box36640_2_gram25.checkToFrom row36640Orientation.signs (fun _ => false) box36640_2_gram23_right = true :=
  Tree.checkToFrom_close_eq box36640_2_gram25_run (by decide +kernel)

def box36640_2_gram23 : Tree 11 := .split 5 0x82304051502186542154 5 6 (124535367249439) box36640_2_gram24 box36640_2_gram25
private theorem box36640_2_gram23_checked : box36640_2_gram23.checkToFrom row36640Orientation.signs (fun _ => false) box36640_2_gram21_right = true :=
  Tree.checkToFrom_split_eq box36640_2_gram23_run box36640_2_gram23_left_eq box36640_2_gram23_right_eq box36640_2_gram24_checked box36640_2_gram25_checked

def box36640_2_gram21 : Tree 11 := .split 2 0xa452a265 4 5 (29906084744242) box36640_2_gram22 box36640_2_gram23
private theorem box36640_2_gram21_checked : box36640_2_gram21.checkToFrom row36640Orientation.signs (fun _ => false) box36640_2_gram20_left = true :=
  Tree.checkToFrom_split_eq box36640_2_gram21_run box36640_2_gram21_left_eq box36640_2_gram21_right_eq box36640_2_gram22_checked box36640_2_gram23_checked

private def box36640_2_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_2_gram20_right.bind (run row36640Orientation.signs 8 0xa065a083807365a2a39250626052934270a160a1a761a21043a8938750a68096a475719487a3a083a3928092a961a06190619051823082a67496a975a265716586949652a052605275615061))).map Grid.toRows)
private def box36640_2_gram26_run0 : Option (Grid 11) := box36640_2_gram26_run0Rows.map Grid.ofRows
private theorem box36640_2_gram26_run0_eq : (box36640_2_gram20_right.bind (run row36640Orientation.signs 8 0xa065a083807365a2a39250626052934270a160a1a761a21043a8938750a68096a475719487a3a083a3928092a961a06190619051823082a67496a975a265716586949652a052605275615061)) = box36640_2_gram26_run0 := by decide +kernel

private def box36640_2_gram26_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_2_gram26_run0.bind (run row36640Orientation.signs 8 0xa065a083807365a2a39250626052934270a160a1a761a21043a8938750a68096a475719487a3a083a3928092a961a06190619051823082a67496a975))).map Grid.toRows)
private def box36640_2_gram26_run8 : Option (Grid 11) := box36640_2_gram26_run8Rows.map Grid.ofRows
private theorem box36640_2_gram26_run8_eq : (box36640_2_gram26_run0.bind (run row36640Orientation.signs 8 0xa065a083807365a2a39250626052934270a160a1a761a21043a8938750a68096a475719487a3a083a3928092a961a06190619051823082a67496a975)) = box36640_2_gram26_run8 := by decide +kernel

private def box36640_2_gram26_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_2_gram26_run8.bind (run row36640Orientation.signs 8 0xa065a083807365a2a39250626052934270a160a1a761a21043a8938750a68096a475719487a3a083a3928092))).map Grid.toRows)
private def box36640_2_gram26_run16 : Option (Grid 11) := box36640_2_gram26_run16Rows.map Grid.ofRows
private theorem box36640_2_gram26_run16_eq : (box36640_2_gram26_run8.bind (run row36640Orientation.signs 8 0xa065a083807365a2a39250626052934270a160a1a761a21043a8938750a68096a475719487a3a083a3928092)) = box36640_2_gram26_run16 := by decide +kernel

private def box36640_2_gram26_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_2_gram26_run16.bind (run row36640Orientation.signs 8 0xa065a083807365a2a39250626052934270a160a1a761a21043a89387))).map Grid.toRows)
private def box36640_2_gram26_run24 : Option (Grid 11) := box36640_2_gram26_run24Rows.map Grid.ofRows
private theorem box36640_2_gram26_run24_eq : (box36640_2_gram26_run16.bind (run row36640Orientation.signs 8 0xa065a083807365a2a39250626052934270a160a1a761a21043a89387)) = box36640_2_gram26_run24 := by decide +kernel

private def box36640_2_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_2_gram26_run24.bind (run row36640Orientation.signs 6 0xa065a083807365a2a3925062))).map Grid.toRows)
private def box36640_2_gram26_run32 : Option (Grid 11) := box36640_2_gram26_run32Rows.map Grid.ofRows
private theorem box36640_2_gram26_run32_eq : (box36640_2_gram26_run24.bind (run row36640Orientation.signs 6 0xa065a083807365a2a3925062)) = box36640_2_gram26_run32 := by decide +kernel

private theorem box36640_2_gram26_run : box36640_2_gram20_right.bind (run row36640Orientation.signs 38 0xa065a083807365a2a39250626052934270a160a1a761a21043a8938750a68096a475719487a3a083a3928092a961a06190619051823082a67496a975a265716586949652a052605275615061) = box36640_2_gram26_run32 :=
  run_from_eq row36640Orientation.signs 8 30 0xa065a083807365a2a39250626052934270a160a1a761a21043a8938750a68096a475719487a3a083a3928092a961a06190619051823082a67496a975a265716586949652a052605275615061 box36640_2_gram26_run0_eq (run_from_eq row36640Orientation.signs 8 22 0xa065a083807365a2a39250626052934270a160a1a761a21043a8938750a68096a475719487a3a083a3928092a961a06190619051823082a67496a975 box36640_2_gram26_run8_eq (run_from_eq row36640Orientation.signs 8 14 0xa065a083807365a2a39250626052934270a160a1a761a21043a8938750a68096a475719487a3a083a3928092 box36640_2_gram26_run16_eq (run_from_eq row36640Orientation.signs 8 6 0xa065a083807365a2a39250626052934270a160a1a761a21043a89387 box36640_2_gram26_run24_eq (box36640_2_gram26_run32_eq))))

def box36640_2_gram26 : Tree 11 := .close 38 0xa065a083807365a2a39250626052934270a160a1a761a21043a8938750a68096a475719487a3a083a3928092a961a06190619051823082a67496a975a265716586949652a052605275615061
private theorem box36640_2_gram26_checked : box36640_2_gram26.checkToFrom row36640Orientation.signs (fun _ => false) box36640_2_gram20_right = true :=
  Tree.checkToFrom_close_eq box36640_2_gram26_run (by decide +kernel)

def box36640_2_gram20 : Tree 11 := .split 12 0x321031203210312032107194a26150213120746521949154 5 6 (148192687875738) box36640_2_gram21 box36640_2_gram26
private theorem box36640_2_gram20_checked : box36640_2_gram20.checkToFrom row36640Orientation.signs (fun _ => false) box36640_2_gram19_left = true :=
  Tree.checkToFrom_split_eq box36640_2_gram20_run box36640_2_gram20_left_eq box36640_2_gram20_right_eq box36640_2_gram21_checked box36640_2_gram26_checked

private def box36640_2_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_2_gram19_right.bind (run row36640Orientation.signs 6 0x719431207465219491546542))).map Grid.toRows)
private def box36640_2_gram27_run0 : Option (Grid 11) := box36640_2_gram27_run0Rows.map Grid.ofRows
private theorem box36640_2_gram27_run0_eq : (box36640_2_gram19_right.bind (run row36640Orientation.signs 6 0x719431207465219491546542)) = box36640_2_gram27_run0 := by decide +kernel

private theorem box36640_2_gram27_run : box36640_2_gram19_right.bind (run row36640Orientation.signs 6 0x719431207465219491546542) = box36640_2_gram27_run0 :=
  box36640_2_gram27_run0_eq

private def box36640_2_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_2_gram27_run0 0 0 5 6 (145153139545060) false).map Grid.toRows)
private def box36640_2_gram27_left : Option (Grid 11) := box36640_2_gram27_leftRows.map Grid.ofRows
private theorem box36640_2_gram27_left_eq : splitChild? row36640Orientation.signs box36640_2_gram27_run0 0 0 5 6 (145153139545060) false = box36640_2_gram27_left := by decide +kernel

private def box36640_2_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_2_gram27_run0 0 0 5 6 (145153139545060) true).map Grid.toRows)
private def box36640_2_gram27_right : Option (Grid 11) := box36640_2_gram27_rightRows.map Grid.ofRows
private theorem box36640_2_gram27_right_eq : splitChild? row36640Orientation.signs box36640_2_gram27_run0 0 0 5 6 (145153139545060) true = box36640_2_gram27_right := by decide +kernel

private def box36640_2_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_2_gram27_left.bind (run row36640Orientation.signs 1 0xa265))).map Grid.toRows)
private def box36640_2_gram28_run0 : Option (Grid 11) := box36640_2_gram28_run0Rows.map Grid.ofRows
private theorem box36640_2_gram28_run0_eq : (box36640_2_gram27_left.bind (run row36640Orientation.signs 1 0xa265)) = box36640_2_gram28_run0 := by decide +kernel

private theorem box36640_2_gram28_run : box36640_2_gram27_left.bind (run row36640Orientation.signs 1 0xa265) = box36640_2_gram28_run0 :=
  box36640_2_gram28_run0_eq

private def box36640_2_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_2_gram28_run0 0 0 4 5 (77220725996840) false).map Grid.toRows)
private def box36640_2_gram28_left : Option (Grid 11) := box36640_2_gram28_leftRows.map Grid.ofRows
private theorem box36640_2_gram28_left_eq : splitChild? row36640Orientation.signs box36640_2_gram28_run0 0 0 4 5 (77220725996840) false = box36640_2_gram28_left := by decide +kernel

private def box36640_2_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_2_gram28_run0 0 0 4 5 (77220725996840) true).map Grid.toRows)
private def box36640_2_gram28_right : Option (Grid 11) := box36640_2_gram28_rightRows.map Grid.ofRows
private theorem box36640_2_gram28_right_eq : splitChild? row36640Orientation.signs box36640_2_gram28_run0 0 0 4 5 (77220725996840) true = box36640_2_gram28_right := by decide +kernel

private def box36640_2_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_2_gram28_left.bind (run row36640Orientation.signs 8 0x8273321090519041312032107294a05250424051502131203210219491544251))).map Grid.toRows)
private def box36640_2_gram29_run0 : Option (Grid 11) := box36640_2_gram29_run0Rows.map Grid.ofRows
private theorem box36640_2_gram29_run0_eq : (box36640_2_gram28_left.bind (run row36640Orientation.signs 8 0x8273321090519041312032107294a05250424051502131203210219491544251)) = box36640_2_gram29_run0 := by decide +kernel

private def box36640_2_gram29_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_2_gram29_run0.bind (run row36640Orientation.signs 8 0x8273321090519041312032107294a052))).map Grid.toRows)
private def box36640_2_gram29_run8 : Option (Grid 11) := box36640_2_gram29_run8Rows.map Grid.ofRows
private theorem box36640_2_gram29_run8_eq : (box36640_2_gram29_run0.bind (run row36640Orientation.signs 8 0x8273321090519041312032107294a052)) = box36640_2_gram29_run8 := by decide +kernel

private theorem box36640_2_gram29_run : box36640_2_gram28_left.bind (run row36640Orientation.signs 16 0x8273321090519041312032107294a05250424051502131203210219491544251) = box36640_2_gram29_run8 :=
  run_from_eq row36640Orientation.signs 8 8 0x8273321090519041312032107294a05250424051502131203210219491544251 box36640_2_gram29_run0_eq (box36640_2_gram29_run8_eq)

private def box36640_2_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_2_gram29_run8 0 0 5 6 (123015593084100) false).map Grid.toRows)
private def box36640_2_gram29_left : Option (Grid 11) := box36640_2_gram29_leftRows.map Grid.ofRows
private theorem box36640_2_gram29_left_eq : splitChild? row36640Orientation.signs box36640_2_gram29_run8 0 0 5 6 (123015593084100) false = box36640_2_gram29_left := by decide +kernel

private def box36640_2_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_2_gram29_run8 0 0 5 6 (123015593084100) true).map Grid.toRows)
private def box36640_2_gram29_right : Option (Grid 11) := box36640_2_gram29_rightRows.map Grid.ofRows
private theorem box36640_2_gram29_right_eq : splitChild? row36640Orientation.signs box36640_2_gram29_run8 0 0 5 6 (123015593084100) true = box36640_2_gram29_right := by decide +kernel

private def box36640_2_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_2_gram29_left.bind (run row36640Orientation.signs 8 0x3210329882a63296319691649654865491548273546193613160639793877294619496548793938260529651854182a681a67465a2658654615475626152))).map Grid.toRows)
private def box36640_2_gram30_run0 : Option (Grid 11) := box36640_2_gram30_run0Rows.map Grid.ofRows
private theorem box36640_2_gram30_run0_eq : (box36640_2_gram29_left.bind (run row36640Orientation.signs 8 0x3210329882a63296319691649654865491548273546193613160639793877294619496548793938260529651854182a681a67465a2658654615475626152)) = box36640_2_gram30_run0 := by decide +kernel

private def box36640_2_gram30_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_2_gram30_run0.bind (run row36640Orientation.signs 8 0x3210329882a632963196916496548654915482735461936131606397938772946194965487939382605296518541))).map Grid.toRows)
private def box36640_2_gram30_run8 : Option (Grid 11) := box36640_2_gram30_run8Rows.map Grid.ofRows
private theorem box36640_2_gram30_run8_eq : (box36640_2_gram30_run0.bind (run row36640Orientation.signs 8 0x3210329882a632963196916496548654915482735461936131606397938772946194965487939382605296518541)) = box36640_2_gram30_run8 := by decide +kernel

private def box36640_2_gram30_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_2_gram30_run8.bind (run row36640Orientation.signs 8 0x3210329882a6329631969164965486549154827354619361316063979387))).map Grid.toRows)
private def box36640_2_gram30_run16 : Option (Grid 11) := box36640_2_gram30_run16Rows.map Grid.ofRows
private theorem box36640_2_gram30_run16_eq : (box36640_2_gram30_run8.bind (run row36640Orientation.signs 8 0x3210329882a6329631969164965486549154827354619361316063979387)) = box36640_2_gram30_run16 := by decide +kernel

private def box36640_2_gram30_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_2_gram30_run16.bind (run row36640Orientation.signs 7 0x3210329882a63296319691649654))).map Grid.toRows)
private def box36640_2_gram30_run24 : Option (Grid 11) := box36640_2_gram30_run24Rows.map Grid.ofRows
private theorem box36640_2_gram30_run24_eq : (box36640_2_gram30_run16.bind (run row36640Orientation.signs 7 0x3210329882a63296319691649654)) = box36640_2_gram30_run24 := by decide +kernel

private theorem box36640_2_gram30_run : box36640_2_gram29_left.bind (run row36640Orientation.signs 31 0x3210329882a63296319691649654865491548273546193613160639793877294619496548793938260529651854182a681a67465a2658654615475626152) = box36640_2_gram30_run24 :=
  run_from_eq row36640Orientation.signs 8 23 0x3210329882a63296319691649654865491548273546193613160639793877294619496548793938260529651854182a681a67465a2658654615475626152 box36640_2_gram30_run0_eq (run_from_eq row36640Orientation.signs 8 15 0x3210329882a632963196916496548654915482735461936131606397938772946194965487939382605296518541 box36640_2_gram30_run8_eq (run_from_eq row36640Orientation.signs 8 7 0x3210329882a6329631969164965486549154827354619361316063979387 box36640_2_gram30_run16_eq (box36640_2_gram30_run24_eq)))

def box36640_2_gram30 : Tree 11 := .close 31 0x3210329882a63296319691649654865491548273546193613160639793877294619496548793938260529651854182a681a67465a2658654615475626152
private theorem box36640_2_gram30_checked : box36640_2_gram30.checkToFrom row36640Orientation.signs (fun _ => false) box36640_2_gram29_left = true :=
  Tree.checkToFrom_close_eq box36640_2_gram30_run (by decide +kernel)

private def box36640_2_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_2_gram29_right.bind (run row36640Orientation.signs 8 0x21a0a120a210a083a39280929382a9619061a02182a68096a975a2659654865460525061))).map Grid.toRows)
private def box36640_2_gram31_run0 : Option (Grid 11) := box36640_2_gram31_run0Rows.map Grid.ofRows
private theorem box36640_2_gram31_run0_eq : (box36640_2_gram29_right.bind (run row36640Orientation.signs 8 0x21a0a120a210a083a39280929382a9619061a02182a68096a975a2659654865460525061)) = box36640_2_gram31_run0 := by decide +kernel

private def box36640_2_gram31_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_2_gram31_run0.bind (run row36640Orientation.signs 8 0x21a0a120a210a083a39280929382a9619061a021))).map Grid.toRows)
private def box36640_2_gram31_run8 : Option (Grid 11) := box36640_2_gram31_run8Rows.map Grid.ofRows
private theorem box36640_2_gram31_run8_eq : (box36640_2_gram31_run0.bind (run row36640Orientation.signs 8 0x21a0a120a210a083a39280929382a9619061a021)) = box36640_2_gram31_run8 := by decide +kernel

private def box36640_2_gram31_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_2_gram31_run8.bind (run row36640Orientation.signs 2 0x21a0a120))).map Grid.toRows)
private def box36640_2_gram31_run16 : Option (Grid 11) := box36640_2_gram31_run16Rows.map Grid.ofRows
private theorem box36640_2_gram31_run16_eq : (box36640_2_gram31_run8.bind (run row36640Orientation.signs 2 0x21a0a120)) = box36640_2_gram31_run16 := by decide +kernel

private theorem box36640_2_gram31_run : box36640_2_gram29_right.bind (run row36640Orientation.signs 18 0x21a0a120a210a083a39280929382a9619061a02182a68096a975a2659654865460525061) = box36640_2_gram31_run16 :=
  run_from_eq row36640Orientation.signs 8 10 0x21a0a120a210a083a39280929382a9619061a02182a68096a975a2659654865460525061 box36640_2_gram31_run0_eq (run_from_eq row36640Orientation.signs 8 2 0x21a0a120a210a083a39280929382a9619061a021 box36640_2_gram31_run8_eq (box36640_2_gram31_run16_eq))

def box36640_2_gram31 : Tree 11 := .close 18 0x21a0a120a210a083a39280929382a9619061a02182a68096a975a2659654865460525061
private theorem box36640_2_gram31_checked : box36640_2_gram31.checkToFrom row36640Orientation.signs (fun _ => false) box36640_2_gram29_right = true :=
  Tree.checkToFrom_close_eq box36640_2_gram31_run (by decide +kernel)

def box36640_2_gram29 : Tree 11 := .split 16 0x8273321090519041312032107294a05250424051502131203210219491544251 5 6 (123015593084100) box36640_2_gram30 box36640_2_gram31
private theorem box36640_2_gram29_checked : box36640_2_gram29.checkToFrom row36640Orientation.signs (fun _ => false) box36640_2_gram28_left = true :=
  Tree.checkToFrom_split_eq box36640_2_gram29_run box36640_2_gram29_left_eq box36640_2_gram29_right_eq box36640_2_gram30_checked box36640_2_gram31_checked

private def box36640_2_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_2_gram28_right.bind (run row36640Orientation.signs 8 0x321032989387319582738753536263717561321053986397938731966184815487937183938296a132106397938785a682a686a5a985618481548793938231203210938785a682a686a572947194865482548793938285413120321085a682a681a67465219496548654825491544251))).map Grid.toRows)
private def box36640_2_gram32_run0 : Option (Grid 11) := box36640_2_gram32_run0Rows.map Grid.ofRows
private theorem box36640_2_gram32_run0_eq : (box36640_2_gram28_right.bind (run row36640Orientation.signs 8 0x321032989387319582738753536263717561321053986397938731966184815487937183938296a132106397938785a682a686a5a985618481548793938231203210938785a682a686a572947194865482548793938285413120321085a682a681a67465219496548654825491544251)) = box36640_2_gram32_run0 := by decide +kernel

private def box36640_2_gram32_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_2_gram32_run0.bind (run row36640Orientation.signs 8 0x321032989387319582738753536263717561321053986397938731966184815487937183938296a132106397938785a682a686a5a985618481548793938231203210938785a682a686a572947194865482548793938285413120321085a682a6))).map Grid.toRows)
private def box36640_2_gram32_run8 : Option (Grid 11) := box36640_2_gram32_run8Rows.map Grid.ofRows
private theorem box36640_2_gram32_run8_eq : (box36640_2_gram32_run0.bind (run row36640Orientation.signs 8 0x321032989387319582738753536263717561321053986397938731966184815487937183938296a132106397938785a682a686a5a985618481548793938231203210938785a682a686a572947194865482548793938285413120321085a682a6)) = box36640_2_gram32_run8 := by decide +kernel

private def box36640_2_gram32_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_2_gram32_run8.bind (run row36640Orientation.signs 8 0x321032989387319582738753536263717561321053986397938731966184815487937183938296a132106397938785a682a686a5a985618481548793938231203210938785a682a686a5729471948654))).map Grid.toRows)
private def box36640_2_gram32_run16 : Option (Grid 11) := box36640_2_gram32_run16Rows.map Grid.ofRows
private theorem box36640_2_gram32_run16_eq : (box36640_2_gram32_run8.bind (run row36640Orientation.signs 8 0x321032989387319582738753536263717561321053986397938731966184815487937183938296a132106397938785a682a686a5a985618481548793938231203210938785a682a686a5729471948654)) = box36640_2_gram32_run16 := by decide +kernel

private def box36640_2_gram32_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_2_gram32_run16.bind (run row36640Orientation.signs 8 0x321032989387319582738753536263717561321053986397938731966184815487937183938296a132106397938785a682a686a5a98561848154879393823120))).map Grid.toRows)
private def box36640_2_gram32_run24 : Option (Grid 11) := box36640_2_gram32_run24Rows.map Grid.ofRows
private theorem box36640_2_gram32_run24_eq : (box36640_2_gram32_run16.bind (run row36640Orientation.signs 8 0x321032989387319582738753536263717561321053986397938731966184815487937183938296a132106397938785a682a686a5a98561848154879393823120)) = box36640_2_gram32_run24 := by decide +kernel

private def box36640_2_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_2_gram32_run24.bind (run row36640Orientation.signs 8 0x321032989387319582738753536263717561321053986397938731966184815487937183938296a132106397938785a6))).map Grid.toRows)
private def box36640_2_gram32_run32 : Option (Grid 11) := box36640_2_gram32_run32Rows.map Grid.ofRows
private theorem box36640_2_gram32_run32_eq : (box36640_2_gram32_run24.bind (run row36640Orientation.signs 8 0x321032989387319582738753536263717561321053986397938731966184815487937183938296a132106397938785a6)) = box36640_2_gram32_run32 := by decide +kernel

private def box36640_2_gram32_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_2_gram32_run32.bind (run row36640Orientation.signs 8 0x3210329893873195827387535362637175613210539863979387319661848154))).map Grid.toRows)
private def box36640_2_gram32_run40 : Option (Grid 11) := box36640_2_gram32_run40Rows.map Grid.ofRows
private theorem box36640_2_gram32_run40_eq : (box36640_2_gram32_run32.bind (run row36640Orientation.signs 8 0x3210329893873195827387535362637175613210539863979387319661848154)) = box36640_2_gram32_run40 := by decide +kernel

private def box36640_2_gram32_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_2_gram32_run40.bind (run row36640Orientation.signs 8 0x32103298938731958273875353626371))).map Grid.toRows)
private def box36640_2_gram32_run48 : Option (Grid 11) := box36640_2_gram32_run48Rows.map Grid.ofRows
private theorem box36640_2_gram32_run48_eq : (box36640_2_gram32_run40.bind (run row36640Orientation.signs 8 0x32103298938731958273875353626371)) = box36640_2_gram32_run48 := by decide +kernel

private theorem box36640_2_gram32_run : box36640_2_gram28_right.bind (run row36640Orientation.signs 56 0x321032989387319582738753536263717561321053986397938731966184815487937183938296a132106397938785a682a686a5a985618481548793938231203210938785a682a686a572947194865482548793938285413120321085a682a681a67465219496548654825491544251) = box36640_2_gram32_run48 :=
  run_from_eq row36640Orientation.signs 8 48 0x321032989387319582738753536263717561321053986397938731966184815487937183938296a132106397938785a682a686a5a985618481548793938231203210938785a682a686a572947194865482548793938285413120321085a682a681a67465219496548654825491544251 box36640_2_gram32_run0_eq (run_from_eq row36640Orientation.signs 8 40 0x321032989387319582738753536263717561321053986397938731966184815487937183938296a132106397938785a682a686a5a985618481548793938231203210938785a682a686a572947194865482548793938285413120321085a682a6 box36640_2_gram32_run8_eq (run_from_eq row36640Orientation.signs 8 32 0x321032989387319582738753536263717561321053986397938731966184815487937183938296a132106397938785a682a686a5a985618481548793938231203210938785a682a686a5729471948654 box36640_2_gram32_run16_eq (run_from_eq row36640Orientation.signs 8 24 0x321032989387319582738753536263717561321053986397938731966184815487937183938296a132106397938785a682a686a5a98561848154879393823120 box36640_2_gram32_run24_eq (run_from_eq row36640Orientation.signs 8 16 0x321032989387319582738753536263717561321053986397938731966184815487937183938296a132106397938785a6 box36640_2_gram32_run32_eq (run_from_eq row36640Orientation.signs 8 8 0x3210329893873195827387535362637175613210539863979387319661848154 box36640_2_gram32_run40_eq (box36640_2_gram32_run48_eq))))))

def box36640_2_gram32 : Tree 11 := .close 56 0x321032989387319582738753536263717561321053986397938731966184815487937183938296a132106397938785a682a686a5a985618481548793938231203210938785a682a686a572947194865482548793938285413120321085a682a681a67465219496548654825491544251
private theorem box36640_2_gram32_checked : box36640_2_gram32.checkToFrom row36640Orientation.signs (fun _ => false) box36640_2_gram28_right = true :=
  Tree.checkToFrom_close_eq box36640_2_gram32_run (by decide +kernel)

def box36640_2_gram28 : Tree 11 := .split 1 0xa265 4 5 (77220725996840) box36640_2_gram29 box36640_2_gram32
private theorem box36640_2_gram28_checked : box36640_2_gram28.checkToFrom row36640Orientation.signs (fun _ => false) box36640_2_gram27_left = true :=
  Tree.checkToFrom_split_eq box36640_2_gram28_run box36640_2_gram28_left_eq box36640_2_gram28_right_eq box36640_2_gram29_checked box36640_2_gram32_checked

private def box36640_2_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_2_gram27_right.bind (run row36640Orientation.signs 8 0x3210329882a731a7a387938782a5a1758273a76175613120321085a731a7a3877594729471948764a7617465a26571658654))).map Grid.toRows)
private def box36640_2_gram33_run0 : Option (Grid 11) := box36640_2_gram33_run0Rows.map Grid.ofRows
private theorem box36640_2_gram33_run0_eq : (box36640_2_gram27_right.bind (run row36640Orientation.signs 8 0x3210329882a731a7a387938782a5a1758273a76175613120321085a731a7a3877594729471948764a7617465a26571658654)) = box36640_2_gram33_run0 := by decide +kernel

private def box36640_2_gram33_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_2_gram33_run0.bind (run row36640Orientation.signs 8 0x3210329882a731a7a387938782a5a1758273a76175613120321085a731a7a3877594))).map Grid.toRows)
private def box36640_2_gram33_run8 : Option (Grid 11) := box36640_2_gram33_run8Rows.map Grid.ofRows
private theorem box36640_2_gram33_run8_eq : (box36640_2_gram33_run0.bind (run row36640Orientation.signs 8 0x3210329882a731a7a387938782a5a1758273a76175613120321085a731a7a3877594)) = box36640_2_gram33_run8 := by decide +kernel

private def box36640_2_gram33_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_2_gram33_run8.bind (run row36640Orientation.signs 8 0x3210329882a731a7a387938782a5a1758273))).map Grid.toRows)
private def box36640_2_gram33_run16 : Option (Grid 11) := box36640_2_gram33_run16Rows.map Grid.ofRows
private theorem box36640_2_gram33_run16_eq : (box36640_2_gram33_run8.bind (run row36640Orientation.signs 8 0x3210329882a731a7a387938782a5a1758273)) = box36640_2_gram33_run16 := by decide +kernel

private def box36640_2_gram33_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_2_gram33_run16.bind (run row36640Orientation.signs 1 0x3210))).map Grid.toRows)
private def box36640_2_gram33_run24 : Option (Grid 11) := box36640_2_gram33_run24Rows.map Grid.ofRows
private theorem box36640_2_gram33_run24_eq : (box36640_2_gram33_run16.bind (run row36640Orientation.signs 1 0x3210)) = box36640_2_gram33_run24 := by decide +kernel

private theorem box36640_2_gram33_run : box36640_2_gram27_right.bind (run row36640Orientation.signs 25 0x3210329882a731a7a387938782a5a1758273a76175613120321085a731a7a3877594729471948764a7617465a26571658654) = box36640_2_gram33_run24 :=
  run_from_eq row36640Orientation.signs 8 17 0x3210329882a731a7a387938782a5a1758273a76175613120321085a731a7a3877594729471948764a7617465a26571658654 box36640_2_gram33_run0_eq (run_from_eq row36640Orientation.signs 8 9 0x3210329882a731a7a387938782a5a1758273a76175613120321085a731a7a3877594 box36640_2_gram33_run8_eq (run_from_eq row36640Orientation.signs 8 1 0x3210329882a731a7a387938782a5a1758273 box36640_2_gram33_run16_eq (box36640_2_gram33_run24_eq)))

def box36640_2_gram33 : Tree 11 := .close 25 0x3210329882a731a7a387938782a5a1758273a76175613120321085a731a7a3877594729471948764a7617465a26571658654
private theorem box36640_2_gram33_checked : box36640_2_gram33.checkToFrom row36640Orientation.signs (fun _ => false) box36640_2_gram27_right = true :=
  Tree.checkToFrom_close_eq box36640_2_gram33_run (by decide +kernel)

def box36640_2_gram27 : Tree 11 := .split 6 0x719431207465219491546542 5 6 (145153139545060) box36640_2_gram28 box36640_2_gram33
private theorem box36640_2_gram27_checked : box36640_2_gram27.checkToFrom row36640Orientation.signs (fun _ => false) box36640_2_gram19_right = true :=
  Tree.checkToFrom_split_eq box36640_2_gram27_run box36640_2_gram27_left_eq box36640_2_gram27_right_eq box36640_2_gram28_checked box36640_2_gram33_checked

def box36640_2_gram19 : Tree 11 := .split 0 0x0 4 5 (53563405370541) box36640_2_gram20 box36640_2_gram27
private theorem box36640_2_gram19_checked : box36640_2_gram19.checkToFrom row36640Orientation.signs (fun _ => false) box36640_2_gram1_right = true :=
  Tree.checkToFrom_split_eq box36640_2_gram19_run box36640_2_gram19_left_eq box36640_2_gram19_right_eq box36640_2_gram20_checked box36640_2_gram27_checked

def box36640_2_gram1 : Tree 11 := .split 0 0x0 5 6 (100878046623140) box36640_2_gram2 box36640_2_gram19
private theorem box36640_2_gram1_checked : box36640_2_gram1.checkToFrom row36640Orientation.signs (fun _ => false) box36640_2_gram0_left = true :=
  Tree.checkToFrom_split_eq box36640_2_gram1_run box36640_2_gram1_left_eq box36640_2_gram1_right_eq box36640_2_gram2_checked box36640_2_gram19_checked

private def box36640_2_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_2_gram0_right.bind (run row36640Orientation.signs 1 0x6542))).map Grid.toRows)
private def box36640_2_gram34_run0 : Option (Grid 11) := box36640_2_gram34_run0Rows.map Grid.ofRows
private theorem box36640_2_gram34_run0_eq : (box36640_2_gram0_right.bind (run row36640Orientation.signs 1 0x6542)) = box36640_2_gram34_run0 := by decide +kernel

private theorem box36640_2_gram34_run : box36640_2_gram0_right.bind (run row36640Orientation.signs 1 0x6542) = box36640_2_gram34_run0 :=
  box36640_2_gram34_run0_eq

private def box36640_2_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_2_gram34_run0 0 0 5 6 (79855078397250) false).map Grid.toRows)
private def box36640_2_gram34_left : Option (Grid 11) := box36640_2_gram34_leftRows.map Grid.ofRows
private theorem box36640_2_gram34_left_eq : splitChild? row36640Orientation.signs box36640_2_gram34_run0 0 0 5 6 (79855078397250) false = box36640_2_gram34_left := by decide +kernel

private def box36640_2_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_2_gram34_run0 0 0 5 6 (79855078397250) true).map Grid.toRows)
private def box36640_2_gram34_right : Option (Grid 11) := box36640_2_gram34_rightRows.map Grid.ofRows
private theorem box36640_2_gram34_right_eq : splitChild? row36640Orientation.signs box36640_2_gram34_run0 0 0 5 6 (79855078397250) true = box36640_2_gram34_right := by decide +kernel

private def box36640_2_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_2_gram34_left.bind (run row36640Orientation.signs 8 0x7130312032103120321050213120321021a6a265))).map Grid.toRows)
private def box36640_2_gram35_run0 : Option (Grid 11) := box36640_2_gram35_run0Rows.map Grid.ofRows
private theorem box36640_2_gram35_run0_eq : (box36640_2_gram34_left.bind (run row36640Orientation.signs 8 0x7130312032103120321050213120321021a6a265)) = box36640_2_gram35_run0 := by decide +kernel

private def box36640_2_gram35_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_2_gram35_run0.bind (run row36640Orientation.signs 2 0x71303120))).map Grid.toRows)
private def box36640_2_gram35_run8 : Option (Grid 11) := box36640_2_gram35_run8Rows.map Grid.ofRows
private theorem box36640_2_gram35_run8_eq : (box36640_2_gram35_run0.bind (run row36640Orientation.signs 2 0x71303120)) = box36640_2_gram35_run8 := by decide +kernel

private theorem box36640_2_gram35_run : box36640_2_gram34_left.bind (run row36640Orientation.signs 10 0x7130312032103120321050213120321021a6a265) = box36640_2_gram35_run8 :=
  run_from_eq row36640Orientation.signs 8 2 0x7130312032103120321050213120321021a6a265 box36640_2_gram35_run0_eq (box36640_2_gram35_run8_eq)

private def box36640_2_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_2_gram35_run8 0 0 4 5 (148192687875738) false).map Grid.toRows)
private def box36640_2_gram35_left : Option (Grid 11) := box36640_2_gram35_leftRows.map Grid.ofRows
private theorem box36640_2_gram35_left_eq : splitChild? row36640Orientation.signs box36640_2_gram35_run8 0 0 4 5 (148192687875738) false = box36640_2_gram35_left := by decide +kernel

private def box36640_2_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_2_gram35_run8 0 0 4 5 (148192687875738) true).map Grid.toRows)
private def box36640_2_gram35_right : Option (Grid 11) := box36640_2_gram35_rightRows.map Grid.ofRows
private theorem box36640_2_gram35_right_eq : splitChild? row36640Orientation.signs box36640_2_gram35_run8 0 0 4 5 (148192687875738) true = box36640_2_gram35_right := by decide +kernel

private def box36640_2_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_2_gram35_left.bind (run row36640Orientation.signs 1 0x9154))).map Grid.toRows)
private def box36640_2_gram36_run0 : Option (Grid 11) := box36640_2_gram36_run0Rows.map Grid.ofRows
private theorem box36640_2_gram36_run0_eq : (box36640_2_gram35_left.bind (run row36640Orientation.signs 1 0x9154)) = box36640_2_gram36_run0 := by decide +kernel

private theorem box36640_2_gram36_run : box36640_2_gram35_left.bind (run row36640Orientation.signs 1 0x9154) = box36640_2_gram36_run0 :=
  box36640_2_gram36_run0_eq

private def box36640_2_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_2_gram36_run0 0 0 5 6 (43051921257596) false).map Grid.toRows)
private def box36640_2_gram36_left : Option (Grid 11) := box36640_2_gram36_leftRows.map Grid.ofRows
private theorem box36640_2_gram36_left_eq : splitChild? row36640Orientation.signs box36640_2_gram36_run0 0 0 5 6 (43051921257596) false = box36640_2_gram36_left := by decide +kernel

private def box36640_2_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_2_gram36_run0 0 0 5 6 (43051921257596) true).map Grid.toRows)
private def box36640_2_gram36_right : Option (Grid 11) := box36640_2_gram36_rightRows.map Grid.ofRows
private theorem box36640_2_gram36_right_eq : splitChild? row36640Orientation.signs box36640_2_gram36_run0 0 0 5 6 (43051921257596) true = box36640_2_gram36_right := by decide +kernel

private def box36640_2_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_2_gram36_left.bind (run row36640Orientation.signs 8 0xa795a971a761756171a0713071a9a965719470a171957465965465a2a06260529651502175a621a661a5a265a165))).map Grid.toRows)
private def box36640_2_gram37_run0 : Option (Grid 11) := box36640_2_gram37_run0Rows.map Grid.ofRows
private theorem box36640_2_gram37_run0_eq : (box36640_2_gram36_left.bind (run row36640Orientation.signs 8 0xa795a971a761756171a0713071a9a965719470a171957465965465a2a06260529651502175a621a661a5a265a165)) = box36640_2_gram37_run0 := by decide +kernel

private def box36640_2_gram37_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_2_gram37_run0.bind (run row36640Orientation.signs 8 0xa795a971a761756171a0713071a9a965719470a171957465965465a2a062))).map Grid.toRows)
private def box36640_2_gram37_run8 : Option (Grid 11) := box36640_2_gram37_run8Rows.map Grid.ofRows
private theorem box36640_2_gram37_run8_eq : (box36640_2_gram37_run0.bind (run row36640Orientation.signs 8 0xa795a971a761756171a0713071a9a965719470a171957465965465a2a062)) = box36640_2_gram37_run8 := by decide +kernel

private def box36640_2_gram37_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_2_gram37_run8.bind (run row36640Orientation.signs 7 0xa795a971a761756171a0713071a9))).map Grid.toRows)
private def box36640_2_gram37_run16 : Option (Grid 11) := box36640_2_gram37_run16Rows.map Grid.ofRows
private theorem box36640_2_gram37_run16_eq : (box36640_2_gram37_run8.bind (run row36640Orientation.signs 7 0xa795a971a761756171a0713071a9)) = box36640_2_gram37_run16 := by decide +kernel

private theorem box36640_2_gram37_run : box36640_2_gram36_left.bind (run row36640Orientation.signs 23 0xa795a971a761756171a0713071a9a965719470a171957465965465a2a06260529651502175a621a661a5a265a165) = box36640_2_gram37_run16 :=
  run_from_eq row36640Orientation.signs 8 15 0xa795a971a761756171a0713071a9a965719470a171957465965465a2a06260529651502175a621a661a5a265a165 box36640_2_gram37_run0_eq (run_from_eq row36640Orientation.signs 8 7 0xa795a971a761756171a0713071a9a965719470a171957465965465a2a062 box36640_2_gram37_run8_eq (box36640_2_gram37_run16_eq))

def box36640_2_gram37 : Tree 11 := .close 23 0xa795a971a761756171a0713071a9a965719470a171957465965465a2a06260529651502175a621a661a5a265a165
private theorem box36640_2_gram37_checked : box36640_2_gram37.checkToFrom row36640Orientation.signs (fun _ => false) box36640_2_gram36_left = true :=
  Tree.checkToFrom_close_eq box36640_2_gram37_run (by decide +kernel)

private def box36640_2_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_2_gram36_right.bind (run row36640Orientation.signs 2 0x90517465))).map Grid.toRows)
private def box36640_2_gram38_run0 : Option (Grid 11) := box36640_2_gram38_run0Rows.map Grid.ofRows
private theorem box36640_2_gram38_run0_eq : (box36640_2_gram36_right.bind (run row36640Orientation.signs 2 0x90517465)) = box36640_2_gram38_run0 := by decide +kernel

private theorem box36640_2_gram38_run : box36640_2_gram36_right.bind (run row36640Orientation.signs 2 0x90517465) = box36640_2_gram38_run0 :=
  box36640_2_gram38_run0_eq

private def box36640_2_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_2_gram38_run0 0 0 4 5 (124535367249439) false).map Grid.toRows)
private def box36640_2_gram38_left : Option (Grid 11) := box36640_2_gram38_leftRows.map Grid.ofRows
private theorem box36640_2_gram38_left_eq : splitChild? row36640Orientation.signs box36640_2_gram38_run0 0 0 4 5 (124535367249439) false = box36640_2_gram38_left := by decide +kernel

private def box36640_2_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_2_gram38_run0 0 0 4 5 (124535367249439) true).map Grid.toRows)
private def box36640_2_gram38_right : Option (Grid 11) := box36640_2_gram38_rightRows.map Grid.ofRows
private theorem box36640_2_gram38_right_eq : splitChild? row36640Orientation.signs box36640_2_gram38_run0 0 0 4 5 (124535367249439) true = box36640_2_gram38_right := by decide +kernel

private def box36640_2_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_2_gram38_left.bind (run row36640Orientation.signs 8 0x938787a37183a37181a6865487a37183a371854181a67194619496547183965181a6865491544251))).map Grid.toRows)
private def box36640_2_gram39_run0 : Option (Grid 11) := box36640_2_gram39_run0Rows.map Grid.ofRows
private theorem box36640_2_gram39_run0_eq : (box36640_2_gram38_left.bind (run row36640Orientation.signs 8 0x938787a37183a37181a6865487a37183a371854181a67194619496547183965181a6865491544251)) = box36640_2_gram39_run0 := by decide +kernel

private def box36640_2_gram39_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_2_gram39_run0.bind (run row36640Orientation.signs 8 0x938787a37183a37181a6865487a37183a371854181a67194))).map Grid.toRows)
private def box36640_2_gram39_run8 : Option (Grid 11) := box36640_2_gram39_run8Rows.map Grid.ofRows
private theorem box36640_2_gram39_run8_eq : (box36640_2_gram39_run0.bind (run row36640Orientation.signs 8 0x938787a37183a37181a6865487a37183a371854181a67194)) = box36640_2_gram39_run8 := by decide +kernel

private def box36640_2_gram39_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_2_gram39_run8.bind (run row36640Orientation.signs 4 0x938787a37183a371))).map Grid.toRows)
private def box36640_2_gram39_run16 : Option (Grid 11) := box36640_2_gram39_run16Rows.map Grid.ofRows
private theorem box36640_2_gram39_run16_eq : (box36640_2_gram39_run8.bind (run row36640Orientation.signs 4 0x938787a37183a371)) = box36640_2_gram39_run16 := by decide +kernel

private theorem box36640_2_gram39_run : box36640_2_gram38_left.bind (run row36640Orientation.signs 20 0x938787a37183a37181a6865487a37183a371854181a67194619496547183965181a6865491544251) = box36640_2_gram39_run16 :=
  run_from_eq row36640Orientation.signs 8 12 0x938787a37183a37181a6865487a37183a371854181a67194619496547183965181a6865491544251 box36640_2_gram39_run0_eq (run_from_eq row36640Orientation.signs 8 4 0x938787a37183a37181a6865487a37183a371854181a67194 box36640_2_gram39_run8_eq (box36640_2_gram39_run16_eq))

private def box36640_2_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_2_gram39_run16 0 0 5 6 (61453499827423) false).map Grid.toRows)
private def box36640_2_gram39_left : Option (Grid 11) := box36640_2_gram39_leftRows.map Grid.ofRows
private theorem box36640_2_gram39_left_eq : splitChild? row36640Orientation.signs box36640_2_gram39_run16 0 0 5 6 (61453499827423) false = box36640_2_gram39_left := by decide +kernel

private def box36640_2_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_2_gram39_run16 0 0 5 6 (61453499827423) true).map Grid.toRows)
private def box36640_2_gram39_right : Option (Grid 11) := box36640_2_gram39_rightRows.map Grid.ofRows
private theorem box36640_2_gram39_right_eq : splitChild? row36640Orientation.signs box36640_2_gram39_run16 0 0 5 6 (61453499827423) true = box36640_2_gram39_right := by decide +kernel

private def box36640_2_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_2_gram39_left.bind (run row36640Orientation.signs 8 0x312032103298938782a6319621656194986491649654865492548254915487a3a37163715461854163977196a2654265619496546152))).map Grid.toRows)
private def box36640_2_gram40_run0 : Option (Grid 11) := box36640_2_gram40_run0Rows.map Grid.ofRows
private theorem box36640_2_gram40_run0_eq : (box36640_2_gram39_left.bind (run row36640Orientation.signs 8 0x312032103298938782a6319621656194986491649654865492548254915487a3a37163715461854163977196a2654265619496546152)) = box36640_2_gram40_run0 := by decide +kernel

private def box36640_2_gram40_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_2_gram40_run0.bind (run row36640Orientation.signs 8 0x312032103298938782a6319621656194986491649654865492548254915487a3a37163715461))).map Grid.toRows)
private def box36640_2_gram40_run8 : Option (Grid 11) := box36640_2_gram40_run8Rows.map Grid.ofRows
private theorem box36640_2_gram40_run8_eq : (box36640_2_gram40_run0.bind (run row36640Orientation.signs 8 0x312032103298938782a6319621656194986491649654865492548254915487a3a37163715461)) = box36640_2_gram40_run8 := by decide +kernel

private def box36640_2_gram40_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_2_gram40_run8.bind (run row36640Orientation.signs 8 0x312032103298938782a6319621656194986491649654))).map Grid.toRows)
private def box36640_2_gram40_run16 : Option (Grid 11) := box36640_2_gram40_run16Rows.map Grid.ofRows
private theorem box36640_2_gram40_run16_eq : (box36640_2_gram40_run8.bind (run row36640Orientation.signs 8 0x312032103298938782a6319621656194986491649654)) = box36640_2_gram40_run16 := by decide +kernel

private def box36640_2_gram40_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_2_gram40_run16.bind (run row36640Orientation.signs 3 0x312032103298))).map Grid.toRows)
private def box36640_2_gram40_run24 : Option (Grid 11) := box36640_2_gram40_run24Rows.map Grid.ofRows
private theorem box36640_2_gram40_run24_eq : (box36640_2_gram40_run16.bind (run row36640Orientation.signs 3 0x312032103298)) = box36640_2_gram40_run24 := by decide +kernel

private theorem box36640_2_gram40_run : box36640_2_gram39_left.bind (run row36640Orientation.signs 27 0x312032103298938782a6319621656194986491649654865492548254915487a3a37163715461854163977196a2654265619496546152) = box36640_2_gram40_run24 :=
  run_from_eq row36640Orientation.signs 8 19 0x312032103298938782a6319621656194986491649654865492548254915487a3a37163715461854163977196a2654265619496546152 box36640_2_gram40_run0_eq (run_from_eq row36640Orientation.signs 8 11 0x312032103298938782a6319621656194986491649654865492548254915487a3a37163715461 box36640_2_gram40_run8_eq (run_from_eq row36640Orientation.signs 8 3 0x312032103298938782a6319621656194986491649654 box36640_2_gram40_run16_eq (box36640_2_gram40_run24_eq)))

def box36640_2_gram40 : Tree 11 := .close 27 0x312032103298938782a6319621656194986491649654865492548254915487a3a37163715461854163977196a2654265619496546152
private theorem box36640_2_gram40_checked : box36640_2_gram40.checkToFrom row36640Orientation.signs (fun _ => false) box36640_2_gram39_left = true :=
  Tree.checkToFrom_close_eq box36640_2_gram40_run (by decide +kernel)

private def box36640_2_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_2_gram39_right.bind (run row36640Orientation.signs 8 0x9210907370a1936163979382a06260529021502182a6a265216596548654))).map Grid.toRows)
private def box36640_2_gram41_run0 : Option (Grid 11) := box36640_2_gram41_run0Rows.map Grid.ofRows
private theorem box36640_2_gram41_run0_eq : (box36640_2_gram39_right.bind (run row36640Orientation.signs 8 0x9210907370a1936163979382a06260529021502182a6a265216596548654)) = box36640_2_gram41_run0 := by decide +kernel

private def box36640_2_gram41_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_2_gram41_run0.bind (run row36640Orientation.signs 7 0x9210907370a1936163979382a062))).map Grid.toRows)
private def box36640_2_gram41_run8 : Option (Grid 11) := box36640_2_gram41_run8Rows.map Grid.ofRows
private theorem box36640_2_gram41_run8_eq : (box36640_2_gram41_run0.bind (run row36640Orientation.signs 7 0x9210907370a1936163979382a062)) = box36640_2_gram41_run8 := by decide +kernel

private theorem box36640_2_gram41_run : box36640_2_gram39_right.bind (run row36640Orientation.signs 15 0x9210907370a1936163979382a06260529021502182a6a265216596548654) = box36640_2_gram41_run8 :=
  run_from_eq row36640Orientation.signs 8 7 0x9210907370a1936163979382a06260529021502182a6a265216596548654 box36640_2_gram41_run0_eq (box36640_2_gram41_run8_eq)

def box36640_2_gram41 : Tree 11 := .close 15 0x9210907370a1936163979382a06260529021502182a6a265216596548654
private theorem box36640_2_gram41_checked : box36640_2_gram41.checkToFrom row36640Orientation.signs (fun _ => false) box36640_2_gram39_right = true :=
  Tree.checkToFrom_close_eq box36640_2_gram41_run (by decide +kernel)

def box36640_2_gram39 : Tree 11 := .split 20 0x938787a37183a37181a6865487a37183a371854181a67194619496547183965181a6865491544251 5 6 (61453499827423) box36640_2_gram40 box36640_2_gram41
private theorem box36640_2_gram39_checked : box36640_2_gram39.checkToFrom row36640Orientation.signs (fun _ => false) box36640_2_gram38_left = true :=
  Tree.checkToFrom_split_eq box36640_2_gram39_run box36640_2_gram39_left_eq box36640_2_gram39_right_eq box36640_2_gram40_checked box36640_2_gram41_checked

private def box36640_2_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_2_gram38_right.bind (run row36640Orientation.signs 8 0x92313120321031a93298a38793878793984293a1a3918291a371a95193213120329882a6a98571948564865482549154))).map Grid.toRows)
private def box36640_2_gram42_run0 : Option (Grid 11) := box36640_2_gram42_run0Rows.map Grid.ofRows
private theorem box36640_2_gram42_run0_eq : (box36640_2_gram38_right.bind (run row36640Orientation.signs 8 0x92313120321031a93298a38793878793984293a1a3918291a371a95193213120329882a6a98571948564865482549154)) = box36640_2_gram42_run0 := by decide +kernel

private def box36640_2_gram42_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_2_gram42_run0.bind (run row36640Orientation.signs 8 0x92313120321031a93298a38793878793984293a1a3918291a371a95193213120))).map Grid.toRows)
private def box36640_2_gram42_run8 : Option (Grid 11) := box36640_2_gram42_run8Rows.map Grid.ofRows
private theorem box36640_2_gram42_run8_eq : (box36640_2_gram42_run0.bind (run row36640Orientation.signs 8 0x92313120321031a93298a38793878793984293a1a3918291a371a95193213120)) = box36640_2_gram42_run8 := by decide +kernel

private def box36640_2_gram42_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_2_gram42_run8.bind (run row36640Orientation.signs 8 0x92313120321031a93298a38793878793))).map Grid.toRows)
private def box36640_2_gram42_run16 : Option (Grid 11) := box36640_2_gram42_run16Rows.map Grid.ofRows
private theorem box36640_2_gram42_run16_eq : (box36640_2_gram42_run8.bind (run row36640Orientation.signs 8 0x92313120321031a93298a38793878793)) = box36640_2_gram42_run16 := by decide +kernel

private theorem box36640_2_gram42_run : box36640_2_gram38_right.bind (run row36640Orientation.signs 24 0x92313120321031a93298a38793878793984293a1a3918291a371a95193213120329882a6a98571948564865482549154) = box36640_2_gram42_run16 :=
  run_from_eq row36640Orientation.signs 8 16 0x92313120321031a93298a38793878793984293a1a3918291a371a95193213120329882a6a98571948564865482549154 box36640_2_gram42_run0_eq (run_from_eq row36640Orientation.signs 8 8 0x92313120321031a93298a38793878793984293a1a3918291a371a95193213120 box36640_2_gram42_run8_eq (box36640_2_gram42_run16_eq))

def box36640_2_gram42 : Tree 11 := .close 24 0x92313120321031a93298a38793878793984293a1a3918291a371a95193213120329882a6a98571948564865482549154
private theorem box36640_2_gram42_checked : box36640_2_gram42.checkToFrom row36640Orientation.signs (fun _ => false) box36640_2_gram38_right = true :=
  Tree.checkToFrom_close_eq box36640_2_gram42_run (by decide +kernel)

def box36640_2_gram38 : Tree 11 := .split 2 0x90517465 4 5 (124535367249439) box36640_2_gram39 box36640_2_gram42
private theorem box36640_2_gram38_checked : box36640_2_gram38.checkToFrom row36640Orientation.signs (fun _ => false) box36640_2_gram36_right = true :=
  Tree.checkToFrom_split_eq box36640_2_gram38_run box36640_2_gram38_left_eq box36640_2_gram38_right_eq box36640_2_gram39_checked box36640_2_gram42_checked

def box36640_2_gram36 : Tree 11 := .split 1 0x9154 5 6 (43051921257596) box36640_2_gram37 box36640_2_gram38
private theorem box36640_2_gram36_checked : box36640_2_gram36.checkToFrom row36640Orientation.signs (fun _ => false) box36640_2_gram35_left = true :=
  Tree.checkToFrom_split_eq box36640_2_gram36_run box36640_2_gram36_left_eq box36640_2_gram36_right_eq box36640_2_gram37_checked box36640_2_gram38_checked

private def box36640_2_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_2_gram35_right.bind (run row36640Orientation.signs 8 0x413043203120329893879285879398428542405193213120329882a686a4825491545042a451))).map Grid.toRows)
private def box36640_2_gram43_run0 : Option (Grid 11) := box36640_2_gram43_run0Rows.map Grid.ofRows
private theorem box36640_2_gram43_run0_eq : (box36640_2_gram35_right.bind (run row36640Orientation.signs 8 0x413043203120329893879285879398428542405193213120329882a686a4825491545042a451)) = box36640_2_gram43_run0 := by decide +kernel

private def box36640_2_gram43_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_2_gram43_run0.bind (run row36640Orientation.signs 8 0x41304320312032989387928587939842854240519321))).map Grid.toRows)
private def box36640_2_gram43_run8 : Option (Grid 11) := box36640_2_gram43_run8Rows.map Grid.ofRows
private theorem box36640_2_gram43_run8_eq : (box36640_2_gram43_run0.bind (run row36640Orientation.signs 8 0x41304320312032989387928587939842854240519321)) = box36640_2_gram43_run8 := by decide +kernel

private def box36640_2_gram43_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_2_gram43_run8.bind (run row36640Orientation.signs 3 0x413043203120))).map Grid.toRows)
private def box36640_2_gram43_run16 : Option (Grid 11) := box36640_2_gram43_run16Rows.map Grid.ofRows
private theorem box36640_2_gram43_run16_eq : (box36640_2_gram43_run8.bind (run row36640Orientation.signs 3 0x413043203120)) = box36640_2_gram43_run16 := by decide +kernel

private theorem box36640_2_gram43_run : box36640_2_gram35_right.bind (run row36640Orientation.signs 19 0x413043203120329893879285879398428542405193213120329882a686a4825491545042a451) = box36640_2_gram43_run16 :=
  run_from_eq row36640Orientation.signs 8 11 0x413043203120329893879285879398428542405193213120329882a686a4825491545042a451 box36640_2_gram43_run0_eq (run_from_eq row36640Orientation.signs 8 3 0x41304320312032989387928587939842854240519321 box36640_2_gram43_run8_eq (box36640_2_gram43_run16_eq))

def box36640_2_gram43 : Tree 11 := .close 19 0x413043203120329893879285879398428542405193213120329882a686a4825491545042a451
private theorem box36640_2_gram43_checked : box36640_2_gram43.checkToFrom row36640Orientation.signs (fun _ => false) box36640_2_gram35_right = true :=
  Tree.checkToFrom_close_eq box36640_2_gram43_run (by decide +kernel)

def box36640_2_gram35 : Tree 11 := .split 10 0x7130312032103120321050213120321021a6a265 4 5 (148192687875738) box36640_2_gram36 box36640_2_gram43
private theorem box36640_2_gram35_checked : box36640_2_gram35.checkToFrom row36640Orientation.signs (fun _ => false) box36640_2_gram34_left = true :=
  Tree.checkToFrom_split_eq box36640_2_gram35_run box36640_2_gram35_left_eq box36640_2_gram35_right_eq box36640_2_gram36_checked box36640_2_gram43_checked

private def box36640_2_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_2_gram34_right.bind (run row36640Orientation.signs 2 0x72947465))).map Grid.toRows)
private def box36640_2_gram44_run0 : Option (Grid 11) := box36640_2_gram44_run0Rows.map Grid.ofRows
private theorem box36640_2_gram44_run0_eq : (box36640_2_gram34_right.bind (run row36640Orientation.signs 2 0x72947465)) = box36640_2_gram44_run0 := by decide +kernel

private theorem box36640_2_gram44_run : box36640_2_gram34_right.bind (run row36640Orientation.signs 2 0x72947465) = box36640_2_gram44_run0 :=
  box36640_2_gram44_run0_eq

private def box36640_2_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_2_gram44_run0 0 0 5 6 (116658235536903) false).map Grid.toRows)
private def box36640_2_gram44_left : Option (Grid 11) := box36640_2_gram44_leftRows.map Grid.ofRows
private theorem box36640_2_gram44_left_eq : splitChild? row36640Orientation.signs box36640_2_gram44_run0 0 0 5 6 (116658235536903) false = box36640_2_gram44_left := by decide +kernel

private def box36640_2_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_2_gram44_run0 0 0 5 6 (116658235536903) true).map Grid.toRows)
private def box36640_2_gram44_right : Option (Grid 11) := box36640_2_gram44_rightRows.map Grid.ofRows
private theorem box36640_2_gram44_right_eq : splitChild? row36640Orientation.signs box36640_2_gram44_run0 0 0 5 6 (116658235536903) true = box36640_2_gram44_right := by decide +kernel

private def box36640_2_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_2_gram44_left.bind (run row36640Orientation.signs 8 0x8273879393823120321082a681a686548254546131203210216561523120321021a67465a2657562))).map Grid.toRows)
private def box36640_2_gram45_run0 : Option (Grid 11) := box36640_2_gram45_run0Rows.map Grid.ofRows
private theorem box36640_2_gram45_run0_eq : (box36640_2_gram44_left.bind (run row36640Orientation.signs 8 0x8273879393823120321082a681a686548254546131203210216561523120321021a67465a2657562)) = box36640_2_gram45_run0 := by decide +kernel

private def box36640_2_gram45_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_2_gram45_run0.bind (run row36640Orientation.signs 8 0x8273879393823120321082a681a686548254546131203210))).map Grid.toRows)
private def box36640_2_gram45_run8 : Option (Grid 11) := box36640_2_gram45_run8Rows.map Grid.ofRows
private theorem box36640_2_gram45_run8_eq : (box36640_2_gram45_run0.bind (run row36640Orientation.signs 8 0x8273879393823120321082a681a686548254546131203210)) = box36640_2_gram45_run8 := by decide +kernel

private def box36640_2_gram45_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_2_gram45_run8.bind (run row36640Orientation.signs 4 0x8273879393823120))).map Grid.toRows)
private def box36640_2_gram45_run16 : Option (Grid 11) := box36640_2_gram45_run16Rows.map Grid.ofRows
private theorem box36640_2_gram45_run16_eq : (box36640_2_gram45_run8.bind (run row36640Orientation.signs 4 0x8273879393823120)) = box36640_2_gram45_run16 := by decide +kernel

private theorem box36640_2_gram45_run : box36640_2_gram44_left.bind (run row36640Orientation.signs 20 0x8273879393823120321082a681a686548254546131203210216561523120321021a67465a2657562) = box36640_2_gram45_run16 :=
  run_from_eq row36640Orientation.signs 8 12 0x8273879393823120321082a681a686548254546131203210216561523120321021a67465a2657562 box36640_2_gram45_run0_eq (run_from_eq row36640Orientation.signs 8 4 0x8273879393823120321082a681a686548254546131203210 box36640_2_gram45_run8_eq (box36640_2_gram45_run16_eq))

private def box36640_2_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_2_gram45_run16 0 0 4 5 (134236653501016) false).map Grid.toRows)
private def box36640_2_gram45_left : Option (Grid 11) := box36640_2_gram45_leftRows.map Grid.ofRows
private theorem box36640_2_gram45_left_eq : splitChild? row36640Orientation.signs box36640_2_gram45_run16 0 0 4 5 (134236653501016) false = box36640_2_gram45_left := by decide +kernel

private def box36640_2_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_2_gram45_run16 0 0 4 5 (134236653501016) true).map Grid.toRows)
private def box36640_2_gram45_right : Option (Grid 11) := box36640_2_gram45_rightRows.map Grid.ofRows
private theorem box36640_2_gram45_right_eq : splitChild? row36640Orientation.signs box36640_2_gram45_run16 0 0 4 5 (134236653501016) true = box36640_2_gram45_right := by decide +kernel

private def box36640_2_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_2_gram45_left.bind (run row36640Orientation.signs 8 0x826386438243639243929382438296323210319682736371639793874276749575947294719487937183938296a182a642767495a9757465759496548654915442518541))).map Grid.toRows)
private def box36640_2_gram46_run0 : Option (Grid 11) := box36640_2_gram46_run0Rows.map Grid.ofRows
private theorem box36640_2_gram46_run0_eq : (box36640_2_gram45_left.bind (run row36640Orientation.signs 8 0x826386438243639243929382438296323210319682736371639793874276749575947294719487937183938296a182a642767495a9757465759496548654915442518541)) = box36640_2_gram46_run0 := by decide +kernel

private def box36640_2_gram46_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_2_gram46_run0.bind (run row36640Orientation.signs 8 0x826386438243639243929382438296323210319682736371639793874276749575947294719487937183938296a182a642767495))).map Grid.toRows)
private def box36640_2_gram46_run8 : Option (Grid 11) := box36640_2_gram46_run8Rows.map Grid.ofRows
private theorem box36640_2_gram46_run8_eq : (box36640_2_gram46_run0.bind (run row36640Orientation.signs 8 0x826386438243639243929382438296323210319682736371639793874276749575947294719487937183938296a182a642767495)) = box36640_2_gram46_run8 := by decide +kernel

private def box36640_2_gram46_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_2_gram46_run8.bind (run row36640Orientation.signs 8 0x826386438243639243929382438296323210319682736371639793874276749575947294))).map Grid.toRows)
private def box36640_2_gram46_run16 : Option (Grid 11) := box36640_2_gram46_run16Rows.map Grid.ofRows
private theorem box36640_2_gram46_run16_eq : (box36640_2_gram46_run8.bind (run row36640Orientation.signs 8 0x826386438243639243929382438296323210319682736371639793874276749575947294)) = box36640_2_gram46_run16 := by decide +kernel

private def box36640_2_gram46_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_2_gram46_run16.bind (run row36640Orientation.signs 8 0x8263864382436392439293824382963232103196))).map Grid.toRows)
private def box36640_2_gram46_run24 : Option (Grid 11) := box36640_2_gram46_run24Rows.map Grid.ofRows
private theorem box36640_2_gram46_run24_eq : (box36640_2_gram46_run16.bind (run row36640Orientation.signs 8 0x8263864382436392439293824382963232103196)) = box36640_2_gram46_run24 := by decide +kernel

private def box36640_2_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_2_gram46_run24.bind (run row36640Orientation.signs 2 0x82638643))).map Grid.toRows)
private def box36640_2_gram46_run32 : Option (Grid 11) := box36640_2_gram46_run32Rows.map Grid.ofRows
private theorem box36640_2_gram46_run32_eq : (box36640_2_gram46_run24.bind (run row36640Orientation.signs 2 0x82638643)) = box36640_2_gram46_run32 := by decide +kernel

private theorem box36640_2_gram46_run : box36640_2_gram45_left.bind (run row36640Orientation.signs 34 0x826386438243639243929382438296323210319682736371639793874276749575947294719487937183938296a182a642767495a9757465759496548654915442518541) = box36640_2_gram46_run32 :=
  run_from_eq row36640Orientation.signs 8 26 0x826386438243639243929382438296323210319682736371639793874276749575947294719487937183938296a182a642767495a9757465759496548654915442518541 box36640_2_gram46_run0_eq (run_from_eq row36640Orientation.signs 8 18 0x826386438243639243929382438296323210319682736371639793874276749575947294719487937183938296a182a642767495 box36640_2_gram46_run8_eq (run_from_eq row36640Orientation.signs 8 10 0x826386438243639243929382438296323210319682736371639793874276749575947294 box36640_2_gram46_run16_eq (run_from_eq row36640Orientation.signs 8 2 0x8263864382436392439293824382963232103196 box36640_2_gram46_run24_eq (box36640_2_gram46_run32_eq))))

def box36640_2_gram46 : Tree 11 := .close 34 0x826386438243639243929382438296323210319682736371639793874276749575947294719487937183938296a182a642767495a9757465759496548654915442518541
private theorem box36640_2_gram46_checked : box36640_2_gram46.checkToFrom row36640Orientation.signs (fun _ => false) box36640_2_gram45_left = true :=
  Tree.checkToFrom_close_eq box36640_2_gram46_run (by decide +kernel)

private def box36640_2_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_2_gram45_right.bind (run row36640Orientation.signs 8 0x32103298938782a63196638587659654865491548542))).map Grid.toRows)
private def box36640_2_gram47_run0 : Option (Grid 11) := box36640_2_gram47_run0Rows.map Grid.ofRows
private theorem box36640_2_gram47_run0_eq : (box36640_2_gram45_right.bind (run row36640Orientation.signs 8 0x32103298938782a63196638587659654865491548542)) = box36640_2_gram47_run0 := by decide +kernel

private def box36640_2_gram47_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_2_gram47_run0.bind (run row36640Orientation.signs 3 0x321032989387))).map Grid.toRows)
private def box36640_2_gram47_run8 : Option (Grid 11) := box36640_2_gram47_run8Rows.map Grid.ofRows
private theorem box36640_2_gram47_run8_eq : (box36640_2_gram47_run0.bind (run row36640Orientation.signs 3 0x321032989387)) = box36640_2_gram47_run8 := by decide +kernel

private theorem box36640_2_gram47_run : box36640_2_gram45_right.bind (run row36640Orientation.signs 11 0x32103298938782a63196638587659654865491548542) = box36640_2_gram47_run8 :=
  run_from_eq row36640Orientation.signs 8 3 0x32103298938782a63196638587659654865491548542 box36640_2_gram47_run0_eq (box36640_2_gram47_run8_eq)

def box36640_2_gram47 : Tree 11 := .close 11 0x32103298938782a63196638587659654865491548542
private theorem box36640_2_gram47_checked : box36640_2_gram47.checkToFrom row36640Orientation.signs (fun _ => false) box36640_2_gram45_right = true :=
  Tree.checkToFrom_close_eq box36640_2_gram47_run (by decide +kernel)

def box36640_2_gram45 : Tree 11 := .split 20 0x8273879393823120321082a681a686548254546131203210216561523120321021a67465a2657562 4 5 (134236653501016) box36640_2_gram46 box36640_2_gram47
private theorem box36640_2_gram45_checked : box36640_2_gram45.checkToFrom row36640Orientation.signs (fun _ => false) box36640_2_gram44_left = true :=
  Tree.checkToFrom_split_eq box36640_2_gram45_run box36640_2_gram45_left_eq box36640_2_gram45_right_eq box36640_2_gram46_checked box36640_2_gram47_checked

private def box36640_2_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_2_gram44_right.bind (run row36640Orientation.signs 8 0xa43232104397a38742a687963196a4867465a265219463849654865491545461))).map Grid.toRows)
private def box36640_2_gram48_run0 : Option (Grid 11) := box36640_2_gram48_run0Rows.map Grid.ofRows
private theorem box36640_2_gram48_run0_eq : (box36640_2_gram44_right.bind (run row36640Orientation.signs 8 0xa43232104397a38742a687963196a4867465a265219463849654865491545461)) = box36640_2_gram48_run0 := by decide +kernel

private def box36640_2_gram48_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_2_gram48_run0.bind (run row36640Orientation.signs 8 0xa43232104397a38742a687963196a486))).map Grid.toRows)
private def box36640_2_gram48_run8 : Option (Grid 11) := box36640_2_gram48_run8Rows.map Grid.ofRows
private theorem box36640_2_gram48_run8_eq : (box36640_2_gram48_run0.bind (run row36640Orientation.signs 8 0xa43232104397a38742a687963196a486)) = box36640_2_gram48_run8 := by decide +kernel

private theorem box36640_2_gram48_run : box36640_2_gram44_right.bind (run row36640Orientation.signs 16 0xa43232104397a38742a687963196a4867465a265219463849654865491545461) = box36640_2_gram48_run8 :=
  run_from_eq row36640Orientation.signs 8 8 0xa43232104397a38742a687963196a4867465a265219463849654865491545461 box36640_2_gram48_run0_eq (box36640_2_gram48_run8_eq)

def box36640_2_gram48 : Tree 11 := .close 16 0xa43232104397a38742a687963196a4867465a265219463849654865491545461
private theorem box36640_2_gram48_checked : box36640_2_gram48.checkToFrom row36640Orientation.signs (fun _ => false) box36640_2_gram44_right = true :=
  Tree.checkToFrom_close_eq box36640_2_gram48_run (by decide +kernel)

def box36640_2_gram44 : Tree 11 := .split 2 0x72947465 5 6 (116658235536903) box36640_2_gram45 box36640_2_gram48
private theorem box36640_2_gram44_checked : box36640_2_gram44.checkToFrom row36640Orientation.signs (fun _ => false) box36640_2_gram34_right = true :=
  Tree.checkToFrom_split_eq box36640_2_gram44_run box36640_2_gram44_left_eq box36640_2_gram44_right_eq box36640_2_gram45_checked box36640_2_gram48_checked

def box36640_2_gram34 : Tree 11 := .split 1 0x6542 5 6 (79855078397250) box36640_2_gram35 box36640_2_gram44
private theorem box36640_2_gram34_checked : box36640_2_gram34.checkToFrom row36640Orientation.signs (fun _ => false) box36640_2_gram0_right = true :=
  Tree.checkToFrom_split_eq box36640_2_gram34_run box36640_2_gram34_left_eq box36640_2_gram34_right_eq box36640_2_gram35_checked box36640_2_gram44_checked

def box36640_2_gram0 : Tree 11 := .split 6 0x879375a99387879354929642 4 5 (100878046623140) box36640_2_gram1 box36640_2_gram34
private theorem box36640_2_gram0_checked : box36640_2_gram0.checkToFrom row36640Orientation.signs (fun _ => false) box36640_2_start = true :=
  Tree.checkToFrom_split_eq box36640_2_gram0_run box36640_2_gram0_left_eq box36640_2_gram0_right_eq box36640_2_gram1_checked box36640_2_gram34_checked

def box36640_2 : CoherenceTree 11 := .box box36640_2_gram0

theorem box36640_2_checked : box36640_2.withAngles row36640Pattern row36640Orientation.signs row36640Cuts
    (fun _ _ => false) (195077464062342, 195507329128337) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row36640Pattern) (s := row36640Orientation.signs) (cuts := row36640Cuts)
    (finish := (fun _ _ => false)) (b := (195077464062342, 195507329128337)) (t := box36640_2_gram0)
    box36640_2_start_eq box36640_2_gram0_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
