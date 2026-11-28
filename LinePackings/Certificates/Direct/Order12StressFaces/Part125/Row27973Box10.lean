module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27973Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27973Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27973 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27973_10_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27973Pattern row27973Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
private def box27973_10_start : Option (Grid 12) := box27973_10_startRows.map Grid.ofRows
private theorem box27973_10_start_eq : (some (angleStart row27973Pattern row27973Cuts (207851678114774, 208221114021707))) = box27973_10_start := by decide +kernel

private def box27973_10_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_10_start.bind (run row27973Orientation.signs 5 0x32108653213085ba5263))).map Grid.toRows)
private def box27973_10_gram0_run0 : Option (Grid 12) := box27973_10_gram0_run0Rows.map Grid.ofRows
private theorem box27973_10_gram0_run0_eq : (box27973_10_start.bind (run row27973Orientation.signs 5 0x32108653213085ba5263)) = box27973_10_gram0_run0 := by decide +kernel

private theorem box27973_10_gram0_run : box27973_10_start.bind (run row27973Orientation.signs 5 0x32108653213085ba5263) = box27973_10_gram0_run0 :=
  box27973_10_gram0_run0_eq

private def box27973_10_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_10_gram0_run0 0 0 1 9 (115688162351394) false).map Grid.toRows)
private def box27973_10_gram0_left : Option (Grid 12) := box27973_10_gram0_leftRows.map Grid.ofRows
private theorem box27973_10_gram0_left_eq : splitChild? row27973Orientation.signs box27973_10_gram0_run0 0 0 1 9 (115688162351394) false = box27973_10_gram0_left := by decide +kernel

private def box27973_10_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_10_gram0_run0 0 0 1 9 (115688162351394) true).map Grid.toRows)
private def box27973_10_gram0_right : Option (Grid 12) := box27973_10_gram0_rightRows.map Grid.ofRows
private theorem box27973_10_gram0_right_eq : splitChild? row27973Orientation.signs box27973_10_gram0_run0 0 0 1 9 (115688162351394) true = box27973_10_gram0_right := by decide +kernel

private theorem box27973_10_gram1_run : box27973_10_gram0_left.bind (run row27973Orientation.signs 0 0x0) = box27973_10_gram0_left :=
  run_from_zero row27973Orientation.signs 0 box27973_10_gram0_left

private def box27973_10_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_10_gram0_left 0 0 5 9 (-100705763583549) false).map Grid.toRows)
private def box27973_10_gram1_left : Option (Grid 12) := box27973_10_gram1_leftRows.map Grid.ofRows
private theorem box27973_10_gram1_left_eq : splitChild? row27973Orientation.signs box27973_10_gram0_left 0 0 5 9 (-100705763583549) false = box27973_10_gram1_left := by decide +kernel

private def box27973_10_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_10_gram0_left 0 0 5 9 (-100705763583549) true).map Grid.toRows)
private def box27973_10_gram1_right : Option (Grid 12) := box27973_10_gram1_rightRows.map Grid.ofRows
private theorem box27973_10_gram1_right_eq : splitChild? row27973Orientation.signs box27973_10_gram0_left 0 0 5 9 (-100705763583549) true = box27973_10_gram1_right := by decide +kernel

private theorem box27973_10_gram2_run : box27973_10_gram1_left.bind (run row27973Orientation.signs 0 0x0) = box27973_10_gram1_left :=
  run_from_zero row27973Orientation.signs 0 box27973_10_gram1_left

private def box27973_10_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_10_gram1_left 0 0 1 9 (72656125637078) false).map Grid.toRows)
private def box27973_10_gram2_left : Option (Grid 12) := box27973_10_gram2_leftRows.map Grid.ofRows
private theorem box27973_10_gram2_left_eq : splitChild? row27973Orientation.signs box27973_10_gram1_left 0 0 1 9 (72656125637078) false = box27973_10_gram2_left := by decide +kernel

private def box27973_10_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_10_gram1_left 0 0 1 9 (72656125637078) true).map Grid.toRows)
private def box27973_10_gram2_right : Option (Grid 12) := box27973_10_gram2_rightRows.map Grid.ofRows
private theorem box27973_10_gram2_right_eq : splitChild? row27973Orientation.signs box27973_10_gram1_left 0 0 1 9 (72656125637078) true = box27973_10_gram2_right := by decide +kernel

private def box27973_10_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_10_gram2_left.bind (run row27973Orientation.signs 23 0x9160615060b9b0985096b6956094509490836042b09150914091b081945195419831903180318193918398b18091))).map Grid.toRows)
private def box27973_10_gram3_run0 : Option (Grid 12) := box27973_10_gram3_run0Rows.map Grid.ofRows
private theorem box27973_10_gram3_run0_eq : (box27973_10_gram2_left.bind (run row27973Orientation.signs 23 0x9160615060b9b0985096b6956094509490836042b09150914091b081945195419831903180318193918398b18091)) = box27973_10_gram3_run0 := by decide +kernel

private theorem box27973_10_gram3_run : box27973_10_gram2_left.bind (run row27973Orientation.signs 23 0x9160615060b9b0985096b6956094509490836042b09150914091b081945195419831903180318193918398b18091) = box27973_10_gram3_run0 :=
  box27973_10_gram3_run0_eq

def box27973_10_gram3 : Tree 12 := .close 23 0x9160615060b9b0985096b6956094509490836042b09150914091b081945195419831903180318193918398b18091
private theorem box27973_10_gram3_checked : box27973_10_gram3.checkToFrom row27973Orientation.signs (fun _ => false) box27973_10_gram2_left = true :=
  Tree.checkToFrom_close_eq box27973_10_gram3_run (by decide +kernel)

private def box27973_10_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_10_gram2_right.bind (run row27973Orientation.signs 32 0x521021b8b2965296b695926521549243435282b15091b281827142519541524194318231432121303210b2965296b69592652154435242519541534152419431213092103210215452434352b29142515321213032102154213052969240324043914091945195419031))).map Grid.toRows)
private def box27973_10_gram4_run0 : Option (Grid 12) := box27973_10_gram4_run0Rows.map Grid.ofRows
private theorem box27973_10_gram4_run0_eq : (box27973_10_gram2_right.bind (run row27973Orientation.signs 32 0x521021b8b2965296b695926521549243435282b15091b281827142519541524194318231432121303210b2965296b69592652154435242519541534152419431213092103210215452434352b29142515321213032102154213052969240324043914091945195419031)) = box27973_10_gram4_run0 := by decide +kernel

private def box27973_10_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_10_gram4_run0.bind (run row27973Orientation.signs 21 0x521021b8b2965296b695926521549243435282b15091b281827142519541524194318231432121303210))).map Grid.toRows)
private def box27973_10_gram4_run32 : Option (Grid 12) := box27973_10_gram4_run32Rows.map Grid.ofRows
private theorem box27973_10_gram4_run32_eq : (box27973_10_gram4_run0.bind (run row27973Orientation.signs 21 0x521021b8b2965296b695926521549243435282b15091b281827142519541524194318231432121303210)) = box27973_10_gram4_run32 := by decide +kernel

private theorem box27973_10_gram4_run : box27973_10_gram2_right.bind (run row27973Orientation.signs 53 0x521021b8b2965296b695926521549243435282b15091b281827142519541524194318231432121303210b2965296b69592652154435242519541534152419431213092103210215452434352b29142515321213032102154213052969240324043914091945195419031) = box27973_10_gram4_run32 :=
  run_from_eq row27973Orientation.signs 32 21 0x521021b8b2965296b695926521549243435282b15091b281827142519541524194318231432121303210b2965296b69592652154435242519541534152419431213092103210215452434352b29142515321213032102154213052969240324043914091945195419031 box27973_10_gram4_run0_eq (box27973_10_gram4_run32_eq)

def box27973_10_gram4 : Tree 12 := .close 53 0x521021b8b2965296b695926521549243435282b15091b281827142519541524194318231432121303210b2965296b69592652154435242519541534152419431213092103210215452434352b29142515321213032102154213052969240324043914091945195419031
private theorem box27973_10_gram4_checked : box27973_10_gram4.checkToFrom row27973Orientation.signs (fun _ => false) box27973_10_gram2_right = true :=
  Tree.checkToFrom_close_eq box27973_10_gram4_run (by decide +kernel)

def box27973_10_gram2 : Tree 12 := .split 0 0x0 1 9 (72656125637078) box27973_10_gram3 box27973_10_gram4
private theorem box27973_10_gram2_checked : box27973_10_gram2.checkToFrom row27973Orientation.signs (fun _ => false) box27973_10_gram1_left = true :=
  Tree.checkToFrom_split_eq box27973_10_gram2_run box27973_10_gram2_left_eq box27973_10_gram2_right_eq box27973_10_gram3_checked box27973_10_gram4_checked

private def box27973_10_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_10_gram1_right.bind (run row27973Orientation.signs 1 0xb695))).map Grid.toRows)
private def box27973_10_gram5_run0 : Option (Grid 12) := box27973_10_gram5_run0Rows.map Grid.ofRows
private theorem box27973_10_gram5_run0_eq : (box27973_10_gram1_right.bind (run row27973Orientation.signs 1 0xb695)) = box27973_10_gram5_run0 := by decide +kernel

private theorem box27973_10_gram5_run : box27973_10_gram1_right.bind (run row27973Orientation.signs 1 0xb695) = box27973_10_gram5_run0 :=
  box27973_10_gram5_run0_eq

private def box27973_10_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_10_gram5_run0 0 0 1 9 (72656125637078) false).map Grid.toRows)
private def box27973_10_gram5_left : Option (Grid 12) := box27973_10_gram5_leftRows.map Grid.ofRows
private theorem box27973_10_gram5_left_eq : splitChild? row27973Orientation.signs box27973_10_gram5_run0 0 0 1 9 (72656125637078) false = box27973_10_gram5_left := by decide +kernel

private def box27973_10_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_10_gram5_run0 0 0 1 9 (72656125637078) true).map Grid.toRows)
private def box27973_10_gram5_right : Option (Grid 12) := box27973_10_gram5_rightRows.map Grid.ofRows
private theorem box27973_10_gram5_right_eq : splitChild? row27973Orientation.signs box27973_10_gram5_run0 0 0 1 9 (72656125637078) true = box27973_10_gram5_right := by decide +kernel

private def box27973_10_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_10_gram5_left.bind (run row27973Orientation.signs 32 0x8360863086b963b960b9b3989083604298b1b09140919486b1656183b690619086b960b9b098b083908360424091b38198319031803161b9b39894a78193918398b18091945198319731))).map Grid.toRows)
private def box27973_10_gram6_run0 : Option (Grid 12) := box27973_10_gram6_run0Rows.map Grid.ofRows
private theorem box27973_10_gram6_run0_eq : (box27973_10_gram5_left.bind (run row27973Orientation.signs 32 0x8360863086b963b960b9b3989083604298b1b09140919486b1656183b690619086b960b9b098b083908360424091b38198319031803161b9b39894a78193918398b18091945198319731)) = box27973_10_gram6_run0 := by decide +kernel

private def box27973_10_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_10_gram6_run0.bind (run row27973Orientation.signs 5 0x8360863086b963b960b9))).map Grid.toRows)
private def box27973_10_gram6_run32 : Option (Grid 12) := box27973_10_gram6_run32Rows.map Grid.ofRows
private theorem box27973_10_gram6_run32_eq : (box27973_10_gram6_run0.bind (run row27973Orientation.signs 5 0x8360863086b963b960b9)) = box27973_10_gram6_run32 := by decide +kernel

private theorem box27973_10_gram6_run : box27973_10_gram5_left.bind (run row27973Orientation.signs 37 0x8360863086b963b960b9b3989083604298b1b09140919486b1656183b690619086b960b9b098b083908360424091b38198319031803161b9b39894a78193918398b18091945198319731) = box27973_10_gram6_run32 :=
  run_from_eq row27973Orientation.signs 32 5 0x8360863086b963b960b9b3989083604298b1b09140919486b1656183b690619086b960b9b098b083908360424091b38198319031803161b9b39894a78193918398b18091945198319731 box27973_10_gram6_run0_eq (box27973_10_gram6_run32_eq)

def box27973_10_gram6 : Tree 12 := .close 37 0x8360863086b963b960b9b3989083604298b1b09140919486b1656183b690619086b960b9b098b083908360424091b38198319031803161b9b39894a78193918398b18091945198319731
private theorem box27973_10_gram6_checked : box27973_10_gram6.checkToFrom row27973Orientation.signs (fun _ => false) box27973_10_gram5_left = true :=
  Tree.checkToFrom_close_eq box27973_10_gram6_run (by decide +kernel)

private theorem box27973_10_gram7_run : box27973_10_gram5_right.bind (run row27973Orientation.signs 0 0x0) = box27973_10_gram5_right :=
  run_from_zero row27973Orientation.signs 0 box27973_10_gram5_right

private def box27973_10_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_10_gram5_right 0 0 5 9 (-63100866994324) false).map Grid.toRows)
private def box27973_10_gram7_left : Option (Grid 12) := box27973_10_gram7_leftRows.map Grid.ofRows
private theorem box27973_10_gram7_left_eq : splitChild? row27973Orientation.signs box27973_10_gram5_right 0 0 5 9 (-63100866994324) false = box27973_10_gram7_left := by decide +kernel

private def box27973_10_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_10_gram5_right 0 0 5 9 (-63100866994324) true).map Grid.toRows)
private def box27973_10_gram7_right : Option (Grid 12) := box27973_10_gram7_rightRows.map Grid.ofRows
private theorem box27973_10_gram7_right_eq : splitChild? row27973Orientation.signs box27973_10_gram5_right 0 0 5 9 (-63100866994324) true = box27973_10_gram7_right := by decide +kernel

private theorem box27973_10_gram8_run : box27973_10_gram7_left.bind (run row27973Orientation.signs 0 0x0) = box27973_10_gram7_left :=
  run_from_zero row27973Orientation.signs 0 box27973_10_gram7_left

private def box27973_10_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_10_gram7_left 0 0 1 9 (94172143994236) false).map Grid.toRows)
private def box27973_10_gram8_left : Option (Grid 12) := box27973_10_gram8_leftRows.map Grid.ofRows
private theorem box27973_10_gram8_left_eq : splitChild? row27973Orientation.signs box27973_10_gram7_left 0 0 1 9 (94172143994236) false = box27973_10_gram8_left := by decide +kernel

private def box27973_10_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_10_gram7_left 0 0 1 9 (94172143994236) true).map Grid.toRows)
private def box27973_10_gram8_right : Option (Grid 12) := box27973_10_gram8_rightRows.map Grid.ofRows
private theorem box27973_10_gram8_right_eq : splitChild? row27973Orientation.signs box27973_10_gram7_left 0 0 1 9 (94172143994236) true = box27973_10_gram8_right := by decide +kernel

private def box27973_10_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_10_gram8_left.bind (run row27973Orientation.signs 14 0x608386b952968091504198319240a07498b170914091945197319031))).map Grid.toRows)
private def box27973_10_gram9_run0 : Option (Grid 12) := box27973_10_gram9_run0Rows.map Grid.ofRows
private theorem box27973_10_gram9_run0_eq : (box27973_10_gram8_left.bind (run row27973Orientation.signs 14 0x608386b952968091504198319240a07498b170914091945197319031)) = box27973_10_gram9_run0 := by decide +kernel

private theorem box27973_10_gram9_run : box27973_10_gram8_left.bind (run row27973Orientation.signs 14 0x608386b952968091504198319240a07498b170914091945197319031) = box27973_10_gram9_run0 :=
  box27973_10_gram9_run0_eq

private def box27973_10_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_10_gram9_run0 0 0 5 9 (-81903315288937) false).map Grid.toRows)
private def box27973_10_gram9_left : Option (Grid 12) := box27973_10_gram9_leftRows.map Grid.ofRows
private theorem box27973_10_gram9_left_eq : splitChild? row27973Orientation.signs box27973_10_gram9_run0 0 0 5 9 (-81903315288937) false = box27973_10_gram9_left := by decide +kernel

private def box27973_10_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_10_gram9_run0 0 0 5 9 (-81903315288937) true).map Grid.toRows)
private def box27973_10_gram9_right : Option (Grid 12) := box27973_10_gram9_rightRows.map Grid.ofRows
private theorem box27973_10_gram9_right_eq : splitChild? row27973Orientation.signs box27973_10_gram9_run0 0 0 5 9 (-81903315288937) true = box27973_10_gram9_right := by decide +kernel

private def box27973_10_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_10_gram9_left.bind (run row27973Orientation.signs 32 0x70b8b796b06597a4805370426042504276324251534194314031732143216450435032502130321085b963b9b395215450424091b7815341b3909450435042505240213060b95296b09650966095b0915091504192403240b695b195b06560424391509140919451))).map Grid.toRows)
private def box27973_10_gram10_run0 : Option (Grid 12) := box27973_10_gram10_run0Rows.map Grid.ofRows
private theorem box27973_10_gram10_run0_eq : (box27973_10_gram9_left.bind (run row27973Orientation.signs 32 0x70b8b796b06597a4805370426042504276324251534194314031732143216450435032502130321085b963b9b395215450424091b7815341b3909450435042505240213060b95296b09650966095b0915091504192403240b695b195b06560424391509140919451)) = box27973_10_gram10_run0 := by decide +kernel

private def box27973_10_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_10_gram10_run0.bind (run row27973Orientation.signs 20 0x70b8b796b06597a48053704260425042763242515341943140317321432164504350325021303210))).map Grid.toRows)
private def box27973_10_gram10_run32 : Option (Grid 12) := box27973_10_gram10_run32Rows.map Grid.ofRows
private theorem box27973_10_gram10_run32_eq : (box27973_10_gram10_run0.bind (run row27973Orientation.signs 20 0x70b8b796b06597a48053704260425042763242515341943140317321432164504350325021303210)) = box27973_10_gram10_run32 := by decide +kernel

private theorem box27973_10_gram10_run : box27973_10_gram9_left.bind (run row27973Orientation.signs 52 0x70b8b796b06597a4805370426042504276324251534194314031732143216450435032502130321085b963b9b395215450424091b7815341b3909450435042505240213060b95296b09650966095b0915091504192403240b695b195b06560424391509140919451) = box27973_10_gram10_run32 :=
  run_from_eq row27973Orientation.signs 32 20 0x70b8b796b06597a4805370426042504276324251534194314031732143216450435032502130321085b963b9b395215450424091b7815341b3909450435042505240213060b95296b09650966095b0915091504192403240b695b195b06560424391509140919451 box27973_10_gram10_run0_eq (box27973_10_gram10_run32_eq)

def box27973_10_gram10 : Tree 12 := .close 52 0x70b8b796b06597a4805370426042504276324251534194314031732143216450435032502130321085b963b9b395215450424091b7815341b3909450435042505240213060b95296b09650966095b0915091504192403240b695b195b06560424391509140919451
private theorem box27973_10_gram10_checked : box27973_10_gram10.checkToFrom row27973Orientation.signs (fun _ => false) box27973_10_gram9_left = true :=
  Tree.checkToFrom_close_eq box27973_10_gram10_run (by decide +kernel)

private def box27973_10_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_10_gram9_right.bind (run row27973Orientation.signs 32 0x92b7b297b796b29692a5a29597a4a574763297b17591b78194a032509240524076b975b973b8b7965296927697a475947194a07250427632753270914091b78194a0a2409240324073b842975296927697a47194a094a072b79143917091409194a0924097a47194a072409194a0b165a253a0727091409132505296619597a4a2533250924063b961b994a7b695b395a395b195a095b36597a476535391509140919451))).map Grid.toRows)
private def box27973_10_gram11_run0 : Option (Grid 12) := box27973_10_gram11_run0Rows.map Grid.ofRows
private theorem box27973_10_gram11_run0_eq : (box27973_10_gram9_right.bind (run row27973Orientation.signs 32 0x92b7b297b796b29692a5a29597a4a574763297b17591b78194a032509240524076b975b973b8b7965296927697a475947194a07250427632753270914091b78194a0a2409240324073b842975296927697a47194a094a072b79143917091409194a0924097a47194a072409194a0b165a253a0727091409132505296619597a4a2533250924063b961b994a7b695b395a395b195a095b36597a476535391509140919451)) = box27973_10_gram11_run0 := by decide +kernel

private def box27973_10_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_10_gram11_run0.bind (run row27973Orientation.signs 32 0x92b7b297b796b29692a5a29597a4a574763297b17591b78194a032509240524076b975b973b8b7965296927697a475947194a07250427632753270914091b78194a0a2409240324073b842975296927697a47194a094a072b79143917091409194a09240))).map Grid.toRows)
private def box27973_10_gram11_run32 : Option (Grid 12) := box27973_10_gram11_run32Rows.map Grid.ofRows
private theorem box27973_10_gram11_run32_eq : (box27973_10_gram11_run0.bind (run row27973Orientation.signs 32 0x92b7b297b796b29692a5a29597a4a574763297b17591b78194a032509240524076b975b973b8b7965296927697a475947194a07250427632753270914091b78194a0a2409240324073b842975296927697a47194a094a072b79143917091409194a09240)) = box27973_10_gram11_run32 := by decide +kernel

private def box27973_10_gram11_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_10_gram11_run32.bind (run row27973Orientation.signs 18 0x92b7b297b796b29692a5a29597a4a574763297b17591b78194a032509240524076b975b9))).map Grid.toRows)
private def box27973_10_gram11_run64 : Option (Grid 12) := box27973_10_gram11_run64Rows.map Grid.ofRows
private theorem box27973_10_gram11_run64_eq : (box27973_10_gram11_run32.bind (run row27973Orientation.signs 18 0x92b7b297b796b29692a5a29597a4a574763297b17591b78194a032509240524076b975b9)) = box27973_10_gram11_run64 := by decide +kernel

private theorem box27973_10_gram11_run : box27973_10_gram9_right.bind (run row27973Orientation.signs 82 0x92b7b297b796b29692a5a29597a4a574763297b17591b78194a032509240524076b975b973b8b7965296927697a475947194a07250427632753270914091b78194a0a2409240324073b842975296927697a47194a094a072b79143917091409194a0924097a47194a072409194a0b165a253a0727091409132505296619597a4a2533250924063b961b994a7b695b395a395b195a095b36597a476535391509140919451) = box27973_10_gram11_run64 :=
  run_from_eq row27973Orientation.signs 32 50 0x92b7b297b796b29692a5a29597a4a574763297b17591b78194a032509240524076b975b973b8b7965296927697a475947194a07250427632753270914091b78194a0a2409240324073b842975296927697a47194a094a072b79143917091409194a0924097a47194a072409194a0b165a253a0727091409132505296619597a4a2533250924063b961b994a7b695b395a395b195a095b36597a476535391509140919451 box27973_10_gram11_run0_eq (run_from_eq row27973Orientation.signs 32 18 0x92b7b297b796b29692a5a29597a4a574763297b17591b78194a032509240524076b975b973b8b7965296927697a475947194a07250427632753270914091b78194a0a2409240324073b842975296927697a47194a094a072b79143917091409194a09240 box27973_10_gram11_run32_eq (box27973_10_gram11_run64_eq))

def box27973_10_gram11 : Tree 12 := .close 82 0x92b7b297b796b29692a5a29597a4a574763297b17591b78194a032509240524076b975b973b8b7965296927697a475947194a07250427632753270914091b78194a0a2409240324073b842975296927697a47194a094a072b79143917091409194a0924097a47194a072409194a0b165a253a0727091409132505296619597a4a2533250924063b961b994a7b695b395a395b195a095b36597a476535391509140919451
private theorem box27973_10_gram11_checked : box27973_10_gram11.checkToFrom row27973Orientation.signs (fun _ => false) box27973_10_gram9_right = true :=
  Tree.checkToFrom_close_eq box27973_10_gram11_run (by decide +kernel)

def box27973_10_gram9 : Tree 12 := .split 14 0x608386b952968091504198319240a07498b170914091945197319031 5 9 (-81903315288937) box27973_10_gram10 box27973_10_gram11
private theorem box27973_10_gram9_checked : box27973_10_gram9.checkToFrom row27973Orientation.signs (fun _ => false) box27973_10_gram8_left = true :=
  Tree.checkToFrom_split_eq box27973_10_gram9_run box27973_10_gram9_left_eq box27973_10_gram9_right_eq box27973_10_gram10_checked box27973_10_gram11_checked

private def box27973_10_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_10_gram8_right.bind (run row27973Orientation.signs 20 0x60b9b06560b9b06560b9b06560b9b06560b9b06550419240604360424391b0915091409194519031))).map Grid.toRows)
private def box27973_10_gram12_run0 : Option (Grid 12) := box27973_10_gram12_run0Rows.map Grid.ofRows
private theorem box27973_10_gram12_run0_eq : (box27973_10_gram8_right.bind (run row27973Orientation.signs 20 0x60b9b06560b9b06560b9b06560b9b06560b9b06550419240604360424391b0915091409194519031)) = box27973_10_gram12_run0 := by decide +kernel

private theorem box27973_10_gram12_run : box27973_10_gram8_right.bind (run row27973Orientation.signs 20 0x60b9b06560b9b06560b9b06560b9b06560b9b06550419240604360424391b0915091409194519031) = box27973_10_gram12_run0 :=
  box27973_10_gram12_run0_eq

private def box27973_10_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_10_gram12_run0 0 0 5 9 (-81903315288937) false).map Grid.toRows)
private def box27973_10_gram12_left : Option (Grid 12) := box27973_10_gram12_leftRows.map Grid.ofRows
private theorem box27973_10_gram12_left_eq : splitChild? row27973Orientation.signs box27973_10_gram12_run0 0 0 5 9 (-81903315288937) false = box27973_10_gram12_left := by decide +kernel

private def box27973_10_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_10_gram12_run0 0 0 5 9 (-81903315288937) true).map Grid.toRows)
private def box27973_10_gram12_right : Option (Grid 12) := box27973_10_gram12_rightRows.map Grid.ofRows
private theorem box27973_10_gram12_right_eq : splitChild? row27973Orientation.signs box27973_10_gram12_run0 0 0 5 9 (-81903315288937) true = box27973_10_gram12_right := by decide +kernel

private def box27973_10_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_10_gram12_left.bind (run row27973Orientation.signs 16 0x5042405150212130529621544253524343529240324052964391509140919451))).map Grid.toRows)
private def box27973_10_gram13_run0 : Option (Grid 12) := box27973_10_gram13_run0Rows.map Grid.ofRows
private theorem box27973_10_gram13_run0_eq : (box27973_10_gram12_left.bind (run row27973Orientation.signs 16 0x5042405150212130529621544253524343529240324052964391509140919451)) = box27973_10_gram13_run0 := by decide +kernel

private theorem box27973_10_gram13_run : box27973_10_gram12_left.bind (run row27973Orientation.signs 16 0x5042405150212130529621544253524343529240324052964391509140919451) = box27973_10_gram13_run0 :=
  box27973_10_gram13_run0_eq

def box27973_10_gram13 : Tree 12 := .close 16 0x5042405150212130529621544253524343529240324052964391509140919451
private theorem box27973_10_gram13_checked : box27973_10_gram13.checkToFrom row27973Orientation.signs (fun _ => false) box27973_10_gram12_left = true :=
  Tree.checkToFrom_close_eq box27973_10_gram13_run (by decide +kernel)

private def box27973_10_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_10_gram12_right.bind (run row27973Orientation.signs 10 0x60b9b064b461b695b4956195b065604240919451))).map Grid.toRows)
private def box27973_10_gram14_run0 : Option (Grid 12) := box27973_10_gram14_run0Rows.map Grid.ofRows
private theorem box27973_10_gram14_run0_eq : (box27973_10_gram12_right.bind (run row27973Orientation.signs 10 0x60b9b064b461b695b4956195b065604240919451)) = box27973_10_gram14_run0 := by decide +kernel

private theorem box27973_10_gram14_run : box27973_10_gram12_right.bind (run row27973Orientation.signs 10 0x60b9b064b461b695b4956195b065604240919451) = box27973_10_gram14_run0 :=
  box27973_10_gram14_run0_eq

private def box27973_10_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_10_gram14_run0 0 0 1 9 (104930153172815) false).map Grid.toRows)
private def box27973_10_gram14_left : Option (Grid 12) := box27973_10_gram14_leftRows.map Grid.ofRows
private theorem box27973_10_gram14_left_eq : splitChild? row27973Orientation.signs box27973_10_gram14_run0 0 0 1 9 (104930153172815) false = box27973_10_gram14_left := by decide +kernel

private def box27973_10_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_10_gram14_run0 0 0 1 9 (104930153172815) true).map Grid.toRows)
private def box27973_10_gram14_right : Option (Grid 12) := box27973_10_gram14_rightRows.map Grid.ofRows
private theorem box27973_10_gram14_right_eq : splitChild? row27973Orientation.signs box27973_10_gram14_run0 0 0 1 9 (104930153172815) true = box27973_10_gram14_right := by decide +kernel

private def box27973_10_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_10_gram14_left.bind (run row27973Orientation.signs 11 0x6450642060b9b09650966042b0915091409194519031))).map Grid.toRows)
private def box27973_10_gram15_run0 : Option (Grid 12) := box27973_10_gram15_run0Rows.map Grid.ofRows
private theorem box27973_10_gram15_run0_eq : (box27973_10_gram14_left.bind (run row27973Orientation.signs 11 0x6450642060b9b09650966042b0915091409194519031)) = box27973_10_gram15_run0 := by decide +kernel

private theorem box27973_10_gram15_run : box27973_10_gram14_left.bind (run row27973Orientation.signs 11 0x6450642060b9b09650966042b0915091409194519031) = box27973_10_gram15_run0 :=
  box27973_10_gram15_run0_eq

def box27973_10_gram15 : Tree 12 := .close 11 0x6450642060b9b09650966042b0915091409194519031
private theorem box27973_10_gram15_checked : box27973_10_gram15.checkToFrom row27973Orientation.signs (fun _ => false) box27973_10_gram14_left = true :=
  Tree.checkToFrom_close_eq box27973_10_gram15_run (by decide +kernel)

private def box27973_10_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_10_gram14_right.bind (run row27973Orientation.signs 11 0x6450642060b9b09650966042b0915091409194519031))).map Grid.toRows)
private def box27973_10_gram16_run0 : Option (Grid 12) := box27973_10_gram16_run0Rows.map Grid.ofRows
private theorem box27973_10_gram16_run0_eq : (box27973_10_gram14_right.bind (run row27973Orientation.signs 11 0x6450642060b9b09650966042b0915091409194519031)) = box27973_10_gram16_run0 := by decide +kernel

private theorem box27973_10_gram16_run : box27973_10_gram14_right.bind (run row27973Orientation.signs 11 0x6450642060b9b09650966042b0915091409194519031) = box27973_10_gram16_run0 :=
  box27973_10_gram16_run0_eq

def box27973_10_gram16 : Tree 12 := .close 11 0x6450642060b9b09650966042b0915091409194519031
private theorem box27973_10_gram16_checked : box27973_10_gram16.checkToFrom row27973Orientation.signs (fun _ => false) box27973_10_gram14_right = true :=
  Tree.checkToFrom_close_eq box27973_10_gram16_run (by decide +kernel)

def box27973_10_gram14 : Tree 12 := .split 10 0x60b9b064b461b695b4956195b065604240919451 1 9 (104930153172815) box27973_10_gram15 box27973_10_gram16
private theorem box27973_10_gram14_checked : box27973_10_gram14.checkToFrom row27973Orientation.signs (fun _ => false) box27973_10_gram12_right = true :=
  Tree.checkToFrom_split_eq box27973_10_gram14_run box27973_10_gram14_left_eq box27973_10_gram14_right_eq box27973_10_gram15_checked box27973_10_gram16_checked

def box27973_10_gram12 : Tree 12 := .split 20 0x60b9b06560b9b06560b9b06560b9b06560b9b06550419240604360424391b0915091409194519031 5 9 (-81903315288937) box27973_10_gram13 box27973_10_gram14
private theorem box27973_10_gram12_checked : box27973_10_gram12.checkToFrom row27973Orientation.signs (fun _ => false) box27973_10_gram8_right = true :=
  Tree.checkToFrom_split_eq box27973_10_gram12_run box27973_10_gram12_left_eq box27973_10_gram12_right_eq box27973_10_gram13_checked box27973_10_gram14_checked

def box27973_10_gram8 : Tree 12 := .split 0 0x0 1 9 (94172143994236) box27973_10_gram9 box27973_10_gram12
private theorem box27973_10_gram8_checked : box27973_10_gram8.checkToFrom row27973Orientation.signs (fun _ => false) box27973_10_gram7_left = true :=
  Tree.checkToFrom_split_eq box27973_10_gram8_run box27973_10_gram8_left_eq box27973_10_gram8_right_eq box27973_10_gram9_checked box27973_10_gram12_checked

private def box27973_10_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_10_gram7_right.bind (run row27973Orientation.signs 1 0xb695))).map Grid.toRows)
private def box27973_10_gram17_run0 : Option (Grid 12) := box27973_10_gram17_run0Rows.map Grid.ofRows
private theorem box27973_10_gram17_run0_eq : (box27973_10_gram7_right.bind (run row27973Orientation.signs 1 0xb695)) = box27973_10_gram17_run0 := by decide +kernel

private theorem box27973_10_gram17_run : box27973_10_gram7_right.bind (run row27973Orientation.signs 1 0xb695) = box27973_10_gram17_run0 :=
  box27973_10_gram17_run0_eq

def box27973_10_gram17 : Tree 12 := .close 1 0xb695
private theorem box27973_10_gram17_checked : box27973_10_gram17.checkToFrom row27973Orientation.signs (fun _ => false) box27973_10_gram7_right = true :=
  Tree.checkToFrom_close_eq box27973_10_gram17_run (by decide +kernel)

def box27973_10_gram7 : Tree 12 := .split 0 0x0 5 9 (-63100866994324) box27973_10_gram8 box27973_10_gram17
private theorem box27973_10_gram7_checked : box27973_10_gram7.checkToFrom row27973Orientation.signs (fun _ => false) box27973_10_gram5_right = true :=
  Tree.checkToFrom_split_eq box27973_10_gram7_run box27973_10_gram7_left_eq box27973_10_gram7_right_eq box27973_10_gram8_checked box27973_10_gram17_checked

def box27973_10_gram5 : Tree 12 := .split 1 0xb695 1 9 (72656125637078) box27973_10_gram6 box27973_10_gram7
private theorem box27973_10_gram5_checked : box27973_10_gram5.checkToFrom row27973Orientation.signs (fun _ => false) box27973_10_gram1_right = true :=
  Tree.checkToFrom_split_eq box27973_10_gram5_run box27973_10_gram5_left_eq box27973_10_gram5_right_eq box27973_10_gram6_checked box27973_10_gram7_checked

def box27973_10_gram1 : Tree 12 := .split 0 0x0 5 9 (-100705763583549) box27973_10_gram2 box27973_10_gram5
private theorem box27973_10_gram1_checked : box27973_10_gram1.checkToFrom row27973Orientation.signs (fun _ => false) box27973_10_gram0_left = true :=
  Tree.checkToFrom_split_eq box27973_10_gram1_run box27973_10_gram1_left_eq box27973_10_gram1_right_eq box27973_10_gram2_checked box27973_10_gram5_checked

private theorem box27973_10_gram18_run : box27973_10_gram0_right.bind (run row27973Orientation.signs 0 0x0) = box27973_10_gram0_right :=
  run_from_zero row27973Orientation.signs 0 box27973_10_gram0_right

private def box27973_10_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_10_gram0_right 0 0 5 9 (-69605948476186) false).map Grid.toRows)
private def box27973_10_gram18_left : Option (Grid 12) := box27973_10_gram18_leftRows.map Grid.ofRows
private theorem box27973_10_gram18_left_eq : splitChild? row27973Orientation.signs box27973_10_gram0_right 0 0 5 9 (-69605948476186) false = box27973_10_gram18_left := by decide +kernel

private def box27973_10_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_10_gram0_right 0 0 5 9 (-69605948476186) true).map Grid.toRows)
private def box27973_10_gram18_right : Option (Grid 12) := box27973_10_gram18_rightRows.map Grid.ofRows
private theorem box27973_10_gram18_right_eq : splitChild? row27973Orientation.signs box27973_10_gram0_right 0 0 5 9 (-69605948476186) true = box27973_10_gram18_right := by decide +kernel

private theorem box27973_10_gram19_run : box27973_10_gram18_left.bind (run row27973Orientation.signs 0 0x0) = box27973_10_gram18_left :=
  run_from_zero row27973Orientation.signs 0 box27973_10_gram18_left

private def box27973_10_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_10_gram18_left 0 0 1 9 (143734349178119) false).map Grid.toRows)
private def box27973_10_gram19_left : Option (Grid 12) := box27973_10_gram19_leftRows.map Grid.ofRows
private theorem box27973_10_gram19_left_eq : splitChild? row27973Orientation.signs box27973_10_gram18_left 0 0 1 9 (143734349178119) false = box27973_10_gram19_left := by decide +kernel

private def box27973_10_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_10_gram18_left 0 0 1 9 (143734349178119) true).map Grid.toRows)
private def box27973_10_gram19_right : Option (Grid 12) := box27973_10_gram19_rightRows.map Grid.ofRows
private theorem box27973_10_gram19_right_eq : splitChild? row27973Orientation.signs box27973_10_gram18_left 0 0 1 9 (143734349178119) true = box27973_10_gram19_right := by decide +kernel

private def box27973_10_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_10_gram19_left.bind (run row27973Orientation.signs 7 0x5296924032404391509194519031))).map Grid.toRows)
private def box27973_10_gram20_run0 : Option (Grid 12) := box27973_10_gram20_run0Rows.map Grid.ofRows
private theorem box27973_10_gram20_run0_eq : (box27973_10_gram19_left.bind (run row27973Orientation.signs 7 0x5296924032404391509194519031)) = box27973_10_gram20_run0 := by decide +kernel

private theorem box27973_10_gram20_run : box27973_10_gram19_left.bind (run row27973Orientation.signs 7 0x5296924032404391509194519031) = box27973_10_gram20_run0 :=
  box27973_10_gram20_run0_eq

private def box27973_10_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_10_gram20_run0 0 0 5 9 (-88278456421650) false).map Grid.toRows)
private def box27973_10_gram20_left : Option (Grid 12) := box27973_10_gram20_leftRows.map Grid.ofRows
private theorem box27973_10_gram20_left_eq : splitChild? row27973Orientation.signs box27973_10_gram20_run0 0 0 5 9 (-88278456421650) false = box27973_10_gram20_left := by decide +kernel

private def box27973_10_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_10_gram20_run0 0 0 5 9 (-88278456421650) true).map Grid.toRows)
private def box27973_10_gram20_right : Option (Grid 12) := box27973_10_gram20_rightRows.map Grid.ofRows
private theorem box27973_10_gram20_right_eq : splitChild? row27973Orientation.signs box27973_10_gram20_run0 0 0 5 9 (-88278456421650) true = box27973_10_gram20_right := by decide +kernel

private def box27973_10_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_10_gram20_left.bind (run row27973Orientation.signs 1 0x9051))).map Grid.toRows)
private def box27973_10_gram21_run0 : Option (Grid 12) := box27973_10_gram21_run0Rows.map Grid.ofRows
private theorem box27973_10_gram21_run0_eq : (box27973_10_gram20_left.bind (run row27973Orientation.signs 1 0x9051)) = box27973_10_gram21_run0 := by decide +kernel

private theorem box27973_10_gram21_run : box27973_10_gram20_left.bind (run row27973Orientation.signs 1 0x9051) = box27973_10_gram21_run0 :=
  box27973_10_gram21_run0_eq

def box27973_10_gram21 : Tree 12 := .close 1 0x9051
private theorem box27973_10_gram21_checked : box27973_10_gram21.checkToFrom row27973Orientation.signs (fun _ => false) box27973_10_gram20_left = true :=
  Tree.checkToFrom_close_eq box27973_10_gram21_run (by decide +kernel)

private def box27973_10_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_10_gram20_right.bind (run row27973Orientation.signs 4 0xb06560436042b695))).map Grid.toRows)
private def box27973_10_gram22_run0 : Option (Grid 12) := box27973_10_gram22_run0Rows.map Grid.ofRows
private theorem box27973_10_gram22_run0_eq : (box27973_10_gram20_right.bind (run row27973Orientation.signs 4 0xb06560436042b695)) = box27973_10_gram22_run0 := by decide +kernel

private theorem box27973_10_gram22_run : box27973_10_gram20_right.bind (run row27973Orientation.signs 4 0xb06560436042b695) = box27973_10_gram22_run0 :=
  box27973_10_gram22_run0_eq

private def box27973_10_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_10_gram22_run0 0 0 1 9 (129711255764756) false).map Grid.toRows)
private def box27973_10_gram22_left : Option (Grid 12) := box27973_10_gram22_leftRows.map Grid.ofRows
private theorem box27973_10_gram22_left_eq : splitChild? row27973Orientation.signs box27973_10_gram22_run0 0 0 1 9 (129711255764756) false = box27973_10_gram22_left := by decide +kernel

private def box27973_10_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_10_gram22_run0 0 0 1 9 (129711255764756) true).map Grid.toRows)
private def box27973_10_gram22_right : Option (Grid 12) := box27973_10_gram22_rightRows.map Grid.ofRows
private theorem box27973_10_gram22_right_eq : splitChild? row27973Orientation.signs box27973_10_gram22_run0 0 0 1 9 (129711255764756) true = box27973_10_gram22_right := by decide +kernel

private def box27973_10_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_10_gram22_left.bind (run row27973Orientation.signs 19 0x31203254215443524251219052969265524321b092403240b296926552434391b09194519031))).map Grid.toRows)
private def box27973_10_gram23_run0 : Option (Grid 12) := box27973_10_gram23_run0Rows.map Grid.ofRows
private theorem box27973_10_gram23_run0_eq : (box27973_10_gram22_left.bind (run row27973Orientation.signs 19 0x31203254215443524251219052969265524321b092403240b296926552434391b09194519031)) = box27973_10_gram23_run0 := by decide +kernel

private theorem box27973_10_gram23_run : box27973_10_gram22_left.bind (run row27973Orientation.signs 19 0x31203254215443524251219052969265524321b092403240b296926552434391b09194519031) = box27973_10_gram23_run0 :=
  box27973_10_gram23_run0_eq

def box27973_10_gram23 : Tree 12 := .close 19 0x31203254215443524251219052969265524321b092403240b296926552434391b09194519031
private theorem box27973_10_gram23_checked : box27973_10_gram23.checkToFrom row27973Orientation.signs (fun _ => false) box27973_10_gram22_left = true :=
  Tree.checkToFrom_close_eq box27973_10_gram23_run (by decide +kernel)

private def box27973_10_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_10_gram22_right.bind (run row27973Orientation.signs 15 0x514242512190215092405296926521549243524353914391509194519031))).map Grid.toRows)
private def box27973_10_gram24_run0 : Option (Grid 12) := box27973_10_gram24_run0Rows.map Grid.ofRows
private theorem box27973_10_gram24_run0_eq : (box27973_10_gram22_right.bind (run row27973Orientation.signs 15 0x514242512190215092405296926521549243524353914391509194519031)) = box27973_10_gram24_run0 := by decide +kernel

private theorem box27973_10_gram24_run : box27973_10_gram22_right.bind (run row27973Orientation.signs 15 0x514242512190215092405296926521549243524353914391509194519031) = box27973_10_gram24_run0 :=
  box27973_10_gram24_run0_eq

def box27973_10_gram24 : Tree 12 := .close 15 0x514242512190215092405296926521549243524353914391509194519031
private theorem box27973_10_gram24_checked : box27973_10_gram24.checkToFrom row27973Orientation.signs (fun _ => false) box27973_10_gram22_right = true :=
  Tree.checkToFrom_close_eq box27973_10_gram24_run (by decide +kernel)

def box27973_10_gram22 : Tree 12 := .split 4 0xb06560436042b695 1 9 (129711255764756) box27973_10_gram23 box27973_10_gram24
private theorem box27973_10_gram22_checked : box27973_10_gram22.checkToFrom row27973Orientation.signs (fun _ => false) box27973_10_gram20_right = true :=
  Tree.checkToFrom_split_eq box27973_10_gram22_run box27973_10_gram22_left_eq box27973_10_gram22_right_eq box27973_10_gram23_checked box27973_10_gram24_checked

def box27973_10_gram20 : Tree 12 := .split 7 0x5296924032404391509194519031 5 9 (-88278456421650) box27973_10_gram21 box27973_10_gram22
private theorem box27973_10_gram20_checked : box27973_10_gram20.checkToFrom row27973Orientation.signs (fun _ => false) box27973_10_gram19_left = true :=
  Tree.checkToFrom_split_eq box27973_10_gram20_run box27973_10_gram20_left_eq box27973_10_gram20_right_eq box27973_10_gram21_checked box27973_10_gram22_checked

private def box27973_10_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_10_gram19_right.bind (run row27973Orientation.signs 1 0x9051))).map Grid.toRows)
private def box27973_10_gram25_run0 : Option (Grid 12) := box27973_10_gram25_run0Rows.map Grid.ofRows
private theorem box27973_10_gram25_run0_eq : (box27973_10_gram19_right.bind (run row27973Orientation.signs 1 0x9051)) = box27973_10_gram25_run0 := by decide +kernel

private theorem box27973_10_gram25_run : box27973_10_gram19_right.bind (run row27973Orientation.signs 1 0x9051) = box27973_10_gram25_run0 :=
  box27973_10_gram25_run0_eq

def box27973_10_gram25 : Tree 12 := .close 1 0x9051
private theorem box27973_10_gram25_checked : box27973_10_gram25.checkToFrom row27973Orientation.signs (fun _ => false) box27973_10_gram19_right = true :=
  Tree.checkToFrom_close_eq box27973_10_gram25_run (by decide +kernel)

def box27973_10_gram19 : Tree 12 := .split 0 0x0 1 9 (143734349178119) box27973_10_gram20 box27973_10_gram25
private theorem box27973_10_gram19_checked : box27973_10_gram19.checkToFrom row27973Orientation.signs (fun _ => false) box27973_10_gram18_left = true :=
  Tree.checkToFrom_split_eq box27973_10_gram19_run box27973_10_gram19_left_eq box27973_10_gram19_right_eq box27973_10_gram20_checked box27973_10_gram25_checked

private def box27973_10_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_10_gram18_right.bind (run row27973Orientation.signs 4 0xb596b69595b6b695))).map Grid.toRows)
private def box27973_10_gram26_run0 : Option (Grid 12) := box27973_10_gram26_run0Rows.map Grid.ofRows
private theorem box27973_10_gram26_run0_eq : (box27973_10_gram18_right.bind (run row27973Orientation.signs 4 0xb596b69595b6b695)) = box27973_10_gram26_run0 := by decide +kernel

private theorem box27973_10_gram26_run : box27973_10_gram18_right.bind (run row27973Orientation.signs 4 0xb596b69595b6b695) = box27973_10_gram26_run0 :=
  box27973_10_gram26_run0_eq

def box27973_10_gram26 : Tree 12 := .close 4 0xb596b69595b6b695
private theorem box27973_10_gram26_checked : box27973_10_gram26.checkToFrom row27973Orientation.signs (fun _ => false) box27973_10_gram18_right = true :=
  Tree.checkToFrom_close_eq box27973_10_gram26_run (by decide +kernel)

def box27973_10_gram18 : Tree 12 := .split 0 0x0 5 9 (-69605948476186) box27973_10_gram19 box27973_10_gram26
private theorem box27973_10_gram18_checked : box27973_10_gram18.checkToFrom row27973Orientation.signs (fun _ => false) box27973_10_gram0_right = true :=
  Tree.checkToFrom_split_eq box27973_10_gram18_run box27973_10_gram18_left_eq box27973_10_gram18_right_eq box27973_10_gram19_checked box27973_10_gram26_checked

def box27973_10_gram0 : Tree 12 := .split 5 0x32108653213085ba5263 1 9 (115688162351394) box27973_10_gram1 box27973_10_gram18
private theorem box27973_10_gram0_checked : box27973_10_gram0.checkToFrom row27973Orientation.signs (fun _ => false) box27973_10_start = true :=
  Tree.checkToFrom_split_eq box27973_10_gram0_run box27973_10_gram0_left_eq box27973_10_gram0_right_eq box27973_10_gram1_checked box27973_10_gram18_checked

def box27973_10 : CoherenceTree 12 := .box box27973_10_gram0

theorem box27973_10_checked : box27973_10.withAngles row27973Pattern row27973Orientation.signs row27973Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27973Pattern) (s := row27973Orientation.signs) (cuts := row27973Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box27973_10_gram0)
    box27973_10_start_eq box27973_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
