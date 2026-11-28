module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17156Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17156Box13.Bounds

/-! # Gram checks for row 17156 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17156_13_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_13_gram10_right.bind (run row17156Orientation.signs 1 0x5142))).map Grid.toRows)
private def box17156_13_gram32_run0 : Option (Grid 12) := box17156_13_gram32_run0Rows.map Grid.ofRows
private theorem box17156_13_gram32_run0_eq : (box17156_13_gram10_right.bind (run row17156Orientation.signs 1 0x5142)) = box17156_13_gram32_run0 := by decide +kernel

private theorem box17156_13_gram32_run : box17156_13_gram10_right.bind (run row17156Orientation.signs 1 0x5142) = box17156_13_gram32_run0 :=
  box17156_13_gram32_run0_eq

private def box17156_13_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_13_gram32_run0 0 0 1 6 (-142481401950509) false).map Grid.toRows)
private def box17156_13_gram32_left : Option (Grid 12) := box17156_13_gram32_leftRows.map Grid.ofRows
private theorem box17156_13_gram32_left_eq : splitChild? row17156Orientation.signs box17156_13_gram32_run0 0 0 1 6 (-142481401950509) false = box17156_13_gram32_left := by decide +kernel

private def box17156_13_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_13_gram32_run0 0 0 1 6 (-142481401950509) true).map Grid.toRows)
private def box17156_13_gram32_right : Option (Grid 12) := box17156_13_gram32_rightRows.map Grid.ofRows
private theorem box17156_13_gram32_right_eq : splitChild? row17156Orientation.signs box17156_13_gram32_run0 0 0 1 6 (-142481401950509) true = box17156_13_gram32_right := by decide +kernel

private def box17156_13_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_13_gram32_left.bind (run row17156Orientation.signs 1 0x7162))).map Grid.toRows)
private def box17156_13_gram33_run0 : Option (Grid 12) := box17156_13_gram33_run0Rows.map Grid.ofRows
private theorem box17156_13_gram33_run0_eq : (box17156_13_gram32_left.bind (run row17156Orientation.signs 1 0x7162)) = box17156_13_gram33_run0 := by decide +kernel

private theorem box17156_13_gram33_run : box17156_13_gram32_left.bind (run row17156Orientation.signs 1 0x7162) = box17156_13_gram33_run0 :=
  box17156_13_gram33_run0_eq

private def box17156_13_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_13_gram33_run0 0 0 1 2 (64755171006430) false).map Grid.toRows)
private def box17156_13_gram33_left : Option (Grid 12) := box17156_13_gram33_leftRows.map Grid.ofRows
private theorem box17156_13_gram33_left_eq : splitChild? row17156Orientation.signs box17156_13_gram33_run0 0 0 1 2 (64755171006430) false = box17156_13_gram33_left := by decide +kernel

private def box17156_13_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_13_gram33_run0 0 0 1 2 (64755171006430) true).map Grid.toRows)
private def box17156_13_gram33_right : Option (Grid 12) := box17156_13_gram33_rightRows.map Grid.ofRows
private theorem box17156_13_gram33_right_eq : splitChild? row17156Orientation.signs box17156_13_gram33_run0 0 0 1 2 (64755171006430) true = box17156_13_gram33_right := by decide +kernel

private def box17156_13_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_13_gram33_left.bind (run row17156Orientation.signs 32 0xa1525132a5b853a832a853a7859782b598a385a3b2a3a983a283b24353a243a2a38273828721a521a32173215321a960a5b8b3a8518782b5b2a4ba32a97198718571a271a321a021b3a8a96471648273ba43a672a342a04287a1a27174217321946073647164b2437162634274325132a04173214321602140213210))).map Grid.toRows)
private def box17156_13_gram34_run0 : Option (Grid 12) := box17156_13_gram34_run0Rows.map Grid.ofRows
private theorem box17156_13_gram34_run0_eq : (box17156_13_gram33_left.bind (run row17156Orientation.signs 32 0xa1525132a5b853a832a853a7859782b598a385a3b2a3a983a283b24353a243a2a38273828721a521a32173215321a960a5b8b3a8518782b5b2a4ba32a97198718571a271a321a021b3a8a96471648273ba43a672a342a04287a1a27174217321946073647164b2437162634274325132a04173214321602140213210)) = box17156_13_gram34_run0 := by decide +kernel

private def box17156_13_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_13_gram34_run0.bind (run row17156Orientation.signs 30 0xa1525132a5b853a832a853a7859782b598a385a3b2a3a983a283b24353a243a2a38273828721a521a32173215321a960a5b8b3a8518782b5b2a4ba32))).map Grid.toRows)
private def box17156_13_gram34_run32 : Option (Grid 12) := box17156_13_gram34_run32Rows.map Grid.ofRows
private theorem box17156_13_gram34_run32_eq : (box17156_13_gram34_run0.bind (run row17156Orientation.signs 30 0xa1525132a5b853a832a853a7859782b598a385a3b2a3a983a283b24353a243a2a38273828721a521a32173215321a960a5b8b3a8518782b5b2a4ba32)) = box17156_13_gram34_run32 := by decide +kernel

private theorem box17156_13_gram34_run : box17156_13_gram33_left.bind (run row17156Orientation.signs 62 0xa1525132a5b853a832a853a7859782b598a385a3b2a3a983a283b24353a243a2a38273828721a521a32173215321a960a5b8b3a8518782b5b2a4ba32a97198718571a271a321a021b3a8a96471648273ba43a672a342a04287a1a27174217321946073647164b2437162634274325132a04173214321602140213210) = box17156_13_gram34_run32 :=
  run_from_eq row17156Orientation.signs 32 30 0xa1525132a5b853a832a853a7859782b598a385a3b2a3a983a283b24353a243a2a38273828721a521a32173215321a960a5b8b3a8518782b5b2a4ba32a97198718571a271a321a021b3a8a96471648273ba43a672a342a04287a1a27174217321946073647164b2437162634274325132a04173214321602140213210 box17156_13_gram34_run0_eq (box17156_13_gram34_run32_eq)

def box17156_13_gram34 : Tree 12 := .close 62 0xa1525132a5b853a832a853a7859782b598a385a3b2a3a983a283b24353a243a2a38273828721a521a32173215321a960a5b8b3a8518782b5b2a4ba32a97198718571a271a321a021b3a8a96471648273ba43a672a342a04287a1a27174217321946073647164b2437162634274325132a04173214321602140213210
private theorem box17156_13_gram34_checked : box17156_13_gram34.checkToFrom row17156Orientation.signs (fun _ => false) box17156_13_gram33_left = true :=
  Tree.checkToFrom_close_eq box17156_13_gram34_run (by decide +kernel)

private def box17156_13_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_13_gram33_right.bind (run row17156Orientation.signs 1 0x6021))).map Grid.toRows)
private def box17156_13_gram35_run0 : Option (Grid 12) := box17156_13_gram35_run0Rows.map Grid.ofRows
private theorem box17156_13_gram35_run0_eq : (box17156_13_gram33_right.bind (run row17156Orientation.signs 1 0x6021)) = box17156_13_gram35_run0 := by decide +kernel

private theorem box17156_13_gram35_run : box17156_13_gram33_right.bind (run row17156Orientation.signs 1 0x6021) = box17156_13_gram35_run0 :=
  box17156_13_gram35_run0_eq

def box17156_13_gram35 : Tree 12 := .close 1 0x6021
private theorem box17156_13_gram35_checked : box17156_13_gram35.checkToFrom row17156Orientation.signs (fun _ => false) box17156_13_gram33_right = true :=
  Tree.checkToFrom_close_eq box17156_13_gram35_run (by decide +kernel)

def box17156_13_gram33 : Tree 12 := .split 1 0x7162 1 2 (64755171006430) box17156_13_gram34 box17156_13_gram35
private theorem box17156_13_gram33_checked : box17156_13_gram33.checkToFrom row17156Orientation.signs (fun _ => false) box17156_13_gram32_left = true :=
  Tree.checkToFrom_split_eq box17156_13_gram33_run box17156_13_gram33_left_eq box17156_13_gram33_right_eq box17156_13_gram34_checked box17156_13_gram35_checked

private theorem box17156_13_gram36_run : box17156_13_gram32_right.bind (run row17156Orientation.signs 0 0x0) = box17156_13_gram32_right :=
  run_from_zero row17156Orientation.signs 0 box17156_13_gram32_right

private def box17156_13_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_13_gram32_right 0 0 1 2 (64755171006430) false).map Grid.toRows)
private def box17156_13_gram36_left : Option (Grid 12) := box17156_13_gram36_leftRows.map Grid.ofRows
private theorem box17156_13_gram36_left_eq : splitChild? row17156Orientation.signs box17156_13_gram32_right 0 0 1 2 (64755171006430) false = box17156_13_gram36_left := by decide +kernel

private def box17156_13_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_13_gram32_right 0 0 1 2 (64755171006430) true).map Grid.toRows)
private def box17156_13_gram36_right : Option (Grid 12) := box17156_13_gram36_rightRows.map Grid.ofRows
private theorem box17156_13_gram36_right_eq : splitChild? row17156Orientation.signs box17156_13_gram32_right 0 0 1 2 (64755171006430) true = box17156_13_gram36_right := by decide +kernel

private def box17156_13_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_13_gram36_left.bind (run row17156Orientation.signs 8 0x9460b243736251326341432140213210))).map Grid.toRows)
private def box17156_13_gram37_run0 : Option (Grid 12) := box17156_13_gram37_run0Rows.map Grid.ofRows
private theorem box17156_13_gram37_run0_eq : (box17156_13_gram36_left.bind (run row17156Orientation.signs 8 0x9460b243736251326341432140213210)) = box17156_13_gram37_run0 := by decide +kernel

private theorem box17156_13_gram37_run : box17156_13_gram36_left.bind (run row17156Orientation.signs 8 0x9460b243736251326341432140213210) = box17156_13_gram37_run0 :=
  box17156_13_gram37_run0_eq

private def box17156_13_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_13_gram37_run0 0 0 1 6 (-131401637969665) false).map Grid.toRows)
private def box17156_13_gram37_left : Option (Grid 12) := box17156_13_gram37_leftRows.map Grid.ofRows
private theorem box17156_13_gram37_left_eq : splitChild? row17156Orientation.signs box17156_13_gram37_run0 0 0 1 6 (-131401637969665) false = box17156_13_gram37_left := by decide +kernel

private def box17156_13_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_13_gram37_run0 0 0 1 6 (-131401637969665) true).map Grid.toRows)
private def box17156_13_gram37_right : Option (Grid 12) := box17156_13_gram37_rightRows.map Grid.ofRows
private theorem box17156_13_gram37_right_eq : splitChild? row17156Orientation.signs box17156_13_gram37_run0 0 0 1 6 (-131401637969665) true = box17156_13_gram37_right := by decide +kernel

private def box17156_13_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_13_gram37_left.bind (run row17156Orientation.signs 32 0xa932a2819231a32132a8a9b6a3b692a691a6a27682b5b975a1b4b2a4ba84a164b254a6b354b3b6a3a98384a263a253a2a382a67253428432b1328132a281a271a960986063b9a5b843b8b7a8b3a886b782b5b975b2a4ba84a164b25498b354b3804384a253a2a382a672a6425342b73284325432813287a186a182a1a281a2718721a5218521a021a5b8b7a8b3a882b5b2a4ba84a164716484a253a2a382a6728432813287a182a1a2718721a52185217421a321b960a5b882b581328621852182b5b2a4a164803282a18571a27171648273a67287a1a271ba61a96174217321a1647164a672b132a032a2717421b021b1a6b2a4a9647364a1647164ba43a672a342a2717421716474327321a2767162a641))).map Grid.toRows)
private def box17156_13_gram38_run0 : Option (Grid 12) := box17156_13_gram38_run0Rows.map Grid.ofRows
private theorem box17156_13_gram38_run0_eq : (box17156_13_gram37_left.bind (run row17156Orientation.signs 32 0xa932a2819231a32132a8a9b6a3b692a691a6a27682b5b975a1b4b2a4ba84a164b254a6b354b3b6a3a98384a263a253a2a382a67253428432b1328132a281a271a960986063b9a5b843b8b7a8b3a886b782b5b975b2a4ba84a164b25498b354b3804384a253a2a382a672a6425342b73284325432813287a186a182a1a281a2718721a5218521a021a5b8b7a8b3a882b5b2a4ba84a164716484a253a2a382a6728432813287a182a1a2718721a52185217421a321b960a5b882b581328621852182b5b2a4a164803282a18571a27171648273a67287a1a271ba61a96174217321a1647164a672b132a032a2717421b021b1a6b2a4a9647364a1647164ba43a672a342a2717421716474327321a2767162a641)) = box17156_13_gram38_run0 := by decide +kernel

private def box17156_13_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_13_gram38_run0.bind (run row17156Orientation.signs 32 0xa932a2819231a32132a8a9b6a3b692a691a6a27682b5b975a1b4b2a4ba84a164b254a6b354b3b6a3a98384a263a253a2a382a67253428432b1328132a281a271a960986063b9a5b843b8b7a8b3a886b782b5b975b2a4ba84a164b25498b354b3804384a253a2a382a672a6425342b73284325432813287a186a182a1a281a2718721a5218521a021a5b8b7a8b3a882b5b2a4ba84a164716484a253a2a382a6728432813287a182a1a2718721a52185217421a321b960a5b882b581328621852182b5b2a4a164803282a18571a27171648273))).map Grid.toRows)
private def box17156_13_gram38_run32 : Option (Grid 12) := box17156_13_gram38_run32Rows.map Grid.ofRows
private theorem box17156_13_gram38_run32_eq : (box17156_13_gram38_run0.bind (run row17156Orientation.signs 32 0xa932a2819231a32132a8a9b6a3b692a691a6a27682b5b975a1b4b2a4ba84a164b254a6b354b3b6a3a98384a263a253a2a382a67253428432b1328132a281a271a960986063b9a5b843b8b7a8b3a886b782b5b975b2a4ba84a164b25498b354b3804384a253a2a382a672a6425342b73284325432813287a186a182a1a281a2718721a5218521a021a5b8b7a8b3a882b5b2a4ba84a164716484a253a2a382a6728432813287a182a1a2718721a52185217421a321b960a5b882b581328621852182b5b2a4a164803282a18571a27171648273)) = box17156_13_gram38_run32 := by decide +kernel

private def box17156_13_gram38_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_13_gram38_run32.bind (run row17156Orientation.signs 32 0xa932a2819231a32132a8a9b6a3b692a691a6a27682b5b975a1b4b2a4ba84a164b254a6b354b3b6a3a98384a263a253a2a382a67253428432b1328132a281a271a960986063b9a5b843b8b7a8b3a886b782b5b975b2a4ba84a164b25498b354b3804384a253a2a382a672a6425342b73284325432813287a186a182a1a281a2718721a5218521a021a5b8b7a8b3a882b5b2a4))).map Grid.toRows)
private def box17156_13_gram38_run64 : Option (Grid 12) := box17156_13_gram38_run64Rows.map Grid.ofRows
private theorem box17156_13_gram38_run64_eq : (box17156_13_gram38_run32.bind (run row17156Orientation.signs 32 0xa932a2819231a32132a8a9b6a3b692a691a6a27682b5b975a1b4b2a4ba84a164b254a6b354b3b6a3a98384a263a253a2a382a67253428432b1328132a281a271a960986063b9a5b843b8b7a8b3a886b782b5b975b2a4ba84a164b25498b354b3804384a253a2a382a672a6425342b73284325432813287a186a182a1a281a2718721a5218521a021a5b8b7a8b3a882b5b2a4)) = box17156_13_gram38_run64 := by decide +kernel

private def box17156_13_gram38_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_13_gram38_run64.bind (run row17156Orientation.signs 32 0xa932a2819231a32132a8a9b6a3b692a691a6a27682b5b975a1b4b2a4ba84a164b254a6b354b3b6a3a98384a263a253a2a382a67253428432b1328132a281a271a960986063b9a5b843b8b7a8b3a886b782b5))).map Grid.toRows)
private def box17156_13_gram38_run96 : Option (Grid 12) := box17156_13_gram38_run96Rows.map Grid.ofRows
private theorem box17156_13_gram38_run96_eq : (box17156_13_gram38_run64.bind (run row17156Orientation.signs 32 0xa932a2819231a32132a8a9b6a3b692a691a6a27682b5b975a1b4b2a4ba84a164b254a6b354b3b6a3a98384a263a253a2a382a67253428432b1328132a281a271a960986063b9a5b843b8b7a8b3a886b782b5)) = box17156_13_gram38_run96 := by decide +kernel

private def box17156_13_gram38_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_13_gram38_run96.bind (run row17156Orientation.signs 9 0xa932a2819231a32132a8a9b6a3b692a691a6))).map Grid.toRows)
private def box17156_13_gram38_run128 : Option (Grid 12) := box17156_13_gram38_run128Rows.map Grid.ofRows
private theorem box17156_13_gram38_run128_eq : (box17156_13_gram38_run96.bind (run row17156Orientation.signs 9 0xa932a2819231a32132a8a9b6a3b692a691a6)) = box17156_13_gram38_run128 := by decide +kernel

private theorem box17156_13_gram38_run : box17156_13_gram37_left.bind (run row17156Orientation.signs 137 0xa932a2819231a32132a8a9b6a3b692a691a6a27682b5b975a1b4b2a4ba84a164b254a6b354b3b6a3a98384a263a253a2a382a67253428432b1328132a281a271a960986063b9a5b843b8b7a8b3a886b782b5b975b2a4ba84a164b25498b354b3804384a253a2a382a672a6425342b73284325432813287a186a182a1a281a2718721a5218521a021a5b8b7a8b3a882b5b2a4ba84a164716484a253a2a382a6728432813287a182a1a2718721a52185217421a321b960a5b882b581328621852182b5b2a4a164803282a18571a27171648273a67287a1a271ba61a96174217321a1647164a672b132a032a2717421b021b1a6b2a4a9647364a1647164ba43a672a342a2717421716474327321a2767162a641) = box17156_13_gram38_run128 :=
  run_from_eq row17156Orientation.signs 32 105 0xa932a2819231a32132a8a9b6a3b692a691a6a27682b5b975a1b4b2a4ba84a164b254a6b354b3b6a3a98384a263a253a2a382a67253428432b1328132a281a271a960986063b9a5b843b8b7a8b3a886b782b5b975b2a4ba84a164b25498b354b3804384a253a2a382a672a6425342b73284325432813287a186a182a1a281a2718721a5218521a021a5b8b7a8b3a882b5b2a4ba84a164716484a253a2a382a6728432813287a182a1a2718721a52185217421a321b960a5b882b581328621852182b5b2a4a164803282a18571a27171648273a67287a1a271ba61a96174217321a1647164a672b132a032a2717421b021b1a6b2a4a9647364a1647164ba43a672a342a2717421716474327321a2767162a641 box17156_13_gram38_run0_eq (run_from_eq row17156Orientation.signs 32 73 0xa932a2819231a32132a8a9b6a3b692a691a6a27682b5b975a1b4b2a4ba84a164b254a6b354b3b6a3a98384a263a253a2a382a67253428432b1328132a281a271a960986063b9a5b843b8b7a8b3a886b782b5b975b2a4ba84a164b25498b354b3804384a253a2a382a672a6425342b73284325432813287a186a182a1a281a2718721a5218521a021a5b8b7a8b3a882b5b2a4ba84a164716484a253a2a382a6728432813287a182a1a2718721a52185217421a321b960a5b882b581328621852182b5b2a4a164803282a18571a27171648273 box17156_13_gram38_run32_eq (run_from_eq row17156Orientation.signs 32 41 0xa932a2819231a32132a8a9b6a3b692a691a6a27682b5b975a1b4b2a4ba84a164b254a6b354b3b6a3a98384a263a253a2a382a67253428432b1328132a281a271a960986063b9a5b843b8b7a8b3a886b782b5b975b2a4ba84a164b25498b354b3804384a253a2a382a672a6425342b73284325432813287a186a182a1a281a2718721a5218521a021a5b8b7a8b3a882b5b2a4 box17156_13_gram38_run64_eq (run_from_eq row17156Orientation.signs 32 9 0xa932a2819231a32132a8a9b6a3b692a691a6a27682b5b975a1b4b2a4ba84a164b254a6b354b3b6a3a98384a263a253a2a382a67253428432b1328132a281a271a960986063b9a5b843b8b7a8b3a886b782b5 box17156_13_gram38_run96_eq (box17156_13_gram38_run128_eq))))

def box17156_13_gram38 : Tree 12 := .close 137 0xa932a2819231a32132a8a9b6a3b692a691a6a27682b5b975a1b4b2a4ba84a164b254a6b354b3b6a3a98384a263a253a2a382a67253428432b1328132a281a271a960986063b9a5b843b8b7a8b3a886b782b5b975b2a4ba84a164b25498b354b3804384a253a2a382a672a6425342b73284325432813287a186a182a1a281a2718721a5218521a021a5b8b7a8b3a882b5b2a4ba84a164716484a253a2a382a6728432813287a182a1a2718721a52185217421a321b960a5b882b581328621852182b5b2a4a164803282a18571a27171648273a67287a1a271ba61a96174217321a1647164a672b132a032a2717421b021b1a6b2a4a9647364a1647164ba43a672a342a2717421716474327321a2767162a641
private theorem box17156_13_gram38_checked : box17156_13_gram38.checkToFrom row17156Orientation.signs (fun _ => false) box17156_13_gram37_left = true :=
  Tree.checkToFrom_close_eq box17156_13_gram38_run (by decide +kernel)

private def box17156_13_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_13_gram37_right.bind (run row17156Orientation.signs 9 0x6341b3214321a276b164716474324261a641))).map Grid.toRows)
private def box17156_13_gram39_run0 : Option (Grid 12) := box17156_13_gram39_run0Rows.map Grid.ofRows
private theorem box17156_13_gram39_run0_eq : (box17156_13_gram37_right.bind (run row17156Orientation.signs 9 0x6341b3214321a276b164716474324261a641)) = box17156_13_gram39_run0 := by decide +kernel

private theorem box17156_13_gram39_run : box17156_13_gram37_right.bind (run row17156Orientation.signs 9 0x6341b3214321a276b164716474324261a641) = box17156_13_gram39_run0 :=
  box17156_13_gram39_run0_eq

private def box17156_13_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_13_gram39_run0 0 0 1 2 (58576357855746) false).map Grid.toRows)
private def box17156_13_gram39_left : Option (Grid 12) := box17156_13_gram39_leftRows.map Grid.ofRows
private theorem box17156_13_gram39_left_eq : splitChild? row17156Orientation.signs box17156_13_gram39_run0 0 0 1 2 (58576357855746) false = box17156_13_gram39_left := by decide +kernel

private def box17156_13_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_13_gram39_run0 0 0 1 2 (58576357855746) true).map Grid.toRows)
private def box17156_13_gram39_right : Option (Grid 12) := box17156_13_gram39_rightRows.map Grid.ofRows
private theorem box17156_13_gram39_right_eq : splitChild? row17156Orientation.signs box17156_13_gram39_run0 0 0 1 2 (58576357855746) true = box17156_13_gram39_right := by decide +kernel

private def box17156_13_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_13_gram39_left.bind (run row17156Orientation.signs 32 0xa672a281a27182718721a621712082b5b2a4a164ba63b243a6727062a142ba328571a2717521a321432171205197706491637063746273627162514274324261603163214321402173203210))).map Grid.toRows)
private def box17156_13_gram40_run0 : Option (Grid 12) := box17156_13_gram40_run0Rows.map Grid.ofRows
private theorem box17156_13_gram40_run0_eq : (box17156_13_gram39_left.bind (run row17156Orientation.signs 32 0xa672a281a27182718721a621712082b5b2a4a164ba63b243a6727062a142ba328571a2717521a321432171205197706491637063746273627162514274324261603163214321402173203210)) = box17156_13_gram40_run0 := by decide +kernel

private def box17156_13_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_13_gram40_run0.bind (run row17156Orientation.signs 6 0xa672a281a27182718721a621))).map Grid.toRows)
private def box17156_13_gram40_run32 : Option (Grid 12) := box17156_13_gram40_run32Rows.map Grid.ofRows
private theorem box17156_13_gram40_run32_eq : (box17156_13_gram40_run0.bind (run row17156Orientation.signs 6 0xa672a281a27182718721a621)) = box17156_13_gram40_run32 := by decide +kernel

private theorem box17156_13_gram40_run : box17156_13_gram39_left.bind (run row17156Orientation.signs 38 0xa672a281a27182718721a621712082b5b2a4a164ba63b243a6727062a142ba328571a2717521a321432171205197706491637063746273627162514274324261603163214321402173203210) = box17156_13_gram40_run32 :=
  run_from_eq row17156Orientation.signs 32 6 0xa672a281a27182718721a621712082b5b2a4a164ba63b243a6727062a142ba328571a2717521a321432171205197706491637063746273627162514274324261603163214321402173203210 box17156_13_gram40_run0_eq (box17156_13_gram40_run32_eq)

def box17156_13_gram40 : Tree 12 := .close 38 0xa672a281a27182718721a621712082b5b2a4a164ba63b243a6727062a142ba328571a2717521a321432171205197706491637063746273627162514274324261603163214321402173203210
private theorem box17156_13_gram40_checked : box17156_13_gram40.checkToFrom row17156Orientation.signs (fun _ => false) box17156_13_gram39_left = true :=
  Tree.checkToFrom_close_eq box17156_13_gram40_run (by decide +kernel)

private def box17156_13_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_13_gram39_right.bind (run row17156Orientation.signs 32 0x21a882b5a1b4b1328132a271ba618521b1a682b5b2a4a164a67282a1a6718571a271ba6171205197b1a6a16487a382739163b243a672736271627062a342a2716031a32163214321716470647162705274325032426163414321402173203210))).map Grid.toRows)
private def box17156_13_gram41_run0 : Option (Grid 12) := box17156_13_gram41_run0Rows.map Grid.ofRows
private theorem box17156_13_gram41_run0_eq : (box17156_13_gram39_right.bind (run row17156Orientation.signs 32 0x21a882b5a1b4b1328132a271ba618521b1a682b5b2a4a164a67282a1a6718571a271ba6171205197b1a6a16487a382739163b243a672736271627062a342a2716031a32163214321716470647162705274325032426163414321402173203210)) = box17156_13_gram41_run0 := by decide +kernel

private def box17156_13_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_13_gram41_run0.bind (run row17156Orientation.signs 16 0x21a882b5a1b4b1328132a271ba618521b1a682b5b2a4a164a67282a1a6718571))).map Grid.toRows)
private def box17156_13_gram41_run32 : Option (Grid 12) := box17156_13_gram41_run32Rows.map Grid.ofRows
private theorem box17156_13_gram41_run32_eq : (box17156_13_gram41_run0.bind (run row17156Orientation.signs 16 0x21a882b5a1b4b1328132a271ba618521b1a682b5b2a4a164a67282a1a6718571)) = box17156_13_gram41_run32 := by decide +kernel

private theorem box17156_13_gram41_run : box17156_13_gram39_right.bind (run row17156Orientation.signs 48 0x21a882b5a1b4b1328132a271ba618521b1a682b5b2a4a164a67282a1a6718571a271ba6171205197b1a6a16487a382739163b243a672736271627062a342a2716031a32163214321716470647162705274325032426163414321402173203210) = box17156_13_gram41_run32 :=
  run_from_eq row17156Orientation.signs 32 16 0x21a882b5a1b4b1328132a271ba618521b1a682b5b2a4a164a67282a1a6718571a271ba6171205197b1a6a16487a382739163b243a672736271627062a342a2716031a32163214321716470647162705274325032426163414321402173203210 box17156_13_gram41_run0_eq (box17156_13_gram41_run32_eq)

def box17156_13_gram41 : Tree 12 := .close 48 0x21a882b5a1b4b1328132a271ba618521b1a682b5b2a4a164a67282a1a6718571a271ba6171205197b1a6a16487a382739163b243a672736271627062a342a2716031a32163214321716470647162705274325032426163414321402173203210
private theorem box17156_13_gram41_checked : box17156_13_gram41.checkToFrom row17156Orientation.signs (fun _ => false) box17156_13_gram39_right = true :=
  Tree.checkToFrom_close_eq box17156_13_gram41_run (by decide +kernel)

def box17156_13_gram39 : Tree 12 := .split 9 0x6341b3214321a276b164716474324261a641 1 2 (58576357855746) box17156_13_gram40 box17156_13_gram41
private theorem box17156_13_gram39_checked : box17156_13_gram39.checkToFrom row17156Orientation.signs (fun _ => false) box17156_13_gram37_right = true :=
  Tree.checkToFrom_split_eq box17156_13_gram39_run box17156_13_gram39_left_eq box17156_13_gram39_right_eq box17156_13_gram40_checked box17156_13_gram41_checked

def box17156_13_gram37 : Tree 12 := .split 8 0x9460b243736251326341432140213210 1 6 (-131401637969665) box17156_13_gram38 box17156_13_gram39
private theorem box17156_13_gram37_checked : box17156_13_gram37.checkToFrom row17156Orientation.signs (fun _ => false) box17156_13_gram36_left = true :=
  Tree.checkToFrom_split_eq box17156_13_gram37_run box17156_13_gram37_left_eq box17156_13_gram37_right_eq box17156_13_gram38_checked box17156_13_gram39_checked

private def box17156_13_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_13_gram36_right.bind (run row17156Orientation.signs 6 0x743273217162513243213210))).map Grid.toRows)
private def box17156_13_gram42_run0 : Option (Grid 12) := box17156_13_gram42_run0Rows.map Grid.ofRows
private theorem box17156_13_gram42_run0_eq : (box17156_13_gram36_right.bind (run row17156Orientation.signs 6 0x743273217162513243213210)) = box17156_13_gram42_run0 := by decide +kernel

private theorem box17156_13_gram42_run : box17156_13_gram36_right.bind (run row17156Orientation.signs 6 0x743273217162513243213210) = box17156_13_gram42_run0 :=
  box17156_13_gram42_run0_eq

private def box17156_13_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_13_gram42_run0 0 0 1 6 (-131401637969665) false).map Grid.toRows)
private def box17156_13_gram42_left : Option (Grid 12) := box17156_13_gram42_leftRows.map Grid.ofRows
private theorem box17156_13_gram42_left_eq : splitChild? row17156Orientation.signs box17156_13_gram42_run0 0 0 1 6 (-131401637969665) false = box17156_13_gram42_left := by decide +kernel

private def box17156_13_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_13_gram42_run0 0 0 1 6 (-131401637969665) true).map Grid.toRows)
private def box17156_13_gram42_right : Option (Grid 12) := box17156_13_gram42_rightRows.map Grid.ofRows
private theorem box17156_13_gram42_right_eq : splitChild? row17156Orientation.signs box17156_13_gram42_run0 0 0 1 6 (-131401637969665) true = box17156_13_gram42_right := by decide +kernel

private def box17156_13_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_13_gram42_left.bind (run row17156Orientation.signs 32 0xa296927697a392a3a693a983a283a3827382a67287a1a971a271a32182b5a1b4b2a4a983ba32b13298718571a271b3a8b1a6b2a4a16482739163a6726372a642ba3287a1a271a3217321b3a87164ba43b243a3427432a27173214321a276716471624261a6416321))).map Grid.toRows)
private def box17156_13_gram43_run0 : Option (Grid 12) := box17156_13_gram43_run0Rows.map Grid.ofRows
private theorem box17156_13_gram43_run0_eq : (box17156_13_gram42_left.bind (run row17156Orientation.signs 32 0xa296927697a392a3a693a983a283a3827382a67287a1a971a271a32182b5a1b4b2a4a983ba32b13298718571a271b3a8b1a6b2a4a16482739163a6726372a642ba3287a1a271a3217321b3a87164ba43b243a3427432a27173214321a276716471624261a6416321)) = box17156_13_gram43_run0 := by decide +kernel

private def box17156_13_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_13_gram43_run0.bind (run row17156Orientation.signs 20 0xa296927697a392a3a693a983a283a3827382a67287a1a971a271a32182b5a1b4b2a4a983ba32b132))).map Grid.toRows)
private def box17156_13_gram43_run32 : Option (Grid 12) := box17156_13_gram43_run32Rows.map Grid.ofRows
private theorem box17156_13_gram43_run32_eq : (box17156_13_gram43_run0.bind (run row17156Orientation.signs 20 0xa296927697a392a3a693a983a283a3827382a67287a1a971a271a32182b5a1b4b2a4a983ba32b132)) = box17156_13_gram43_run32 := by decide +kernel

private theorem box17156_13_gram43_run : box17156_13_gram42_left.bind (run row17156Orientation.signs 52 0xa296927697a392a3a693a983a283a3827382a67287a1a971a271a32182b5a1b4b2a4a983ba32b13298718571a271b3a8b1a6b2a4a16482739163a6726372a642ba3287a1a271a3217321b3a87164ba43b243a3427432a27173214321a276716471624261a6416321) = box17156_13_gram43_run32 :=
  run_from_eq row17156Orientation.signs 32 20 0xa296927697a392a3a693a983a283a3827382a67287a1a971a271a32182b5a1b4b2a4a983ba32b13298718571a271b3a8b1a6b2a4a16482739163a6726372a642ba3287a1a271a3217321b3a87164ba43b243a3427432a27173214321a276716471624261a6416321 box17156_13_gram43_run0_eq (box17156_13_gram43_run32_eq)

def box17156_13_gram43 : Tree 12 := .close 52 0xa296927697a392a3a693a983a283a3827382a67287a1a971a271a32182b5a1b4b2a4a983ba32b13298718571a271b3a8b1a6b2a4a16482739163a6726372a642ba3287a1a271a3217321b3a87164ba43b243a3427432a27173214321a276716471624261a6416321
private theorem box17156_13_gram43_checked : box17156_13_gram43.checkToFrom row17156Orientation.signs (fun _ => false) box17156_13_gram42_left = true :=
  Tree.checkToFrom_close_eq box17156_13_gram43_run (by decide +kernel)

private def box17156_13_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_13_gram42_right.bind (run row17156Orientation.signs 11 0x82b3b3a8b2a4ba61a321a672a271a276b1647164a641))).map Grid.toRows)
private def box17156_13_gram44_run0 : Option (Grid 12) := box17156_13_gram44_run0Rows.map Grid.ofRows
private theorem box17156_13_gram44_run0_eq : (box17156_13_gram42_right.bind (run row17156Orientation.signs 11 0x82b3b3a8b2a4ba61a321a672a271a276b1647164a641)) = box17156_13_gram44_run0 := by decide +kernel

private theorem box17156_13_gram44_run : box17156_13_gram42_right.bind (run row17156Orientation.signs 11 0x82b3b3a8b2a4ba61a321a672a271a276b1647164a641) = box17156_13_gram44_run0 :=
  box17156_13_gram44_run0_eq

private def box17156_13_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_13_gram44_run0 0 0 1 2 (70933984157114) false).map Grid.toRows)
private def box17156_13_gram44_left : Option (Grid 12) := box17156_13_gram44_leftRows.map Grid.ofRows
private theorem box17156_13_gram44_left_eq : splitChild? row17156Orientation.signs box17156_13_gram44_run0 0 0 1 2 (70933984157114) false = box17156_13_gram44_left := by decide +kernel

private def box17156_13_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_13_gram44_run0 0 0 1 2 (70933984157114) true).map Grid.toRows)
private def box17156_13_gram44_right : Option (Grid 12) := box17156_13_gram44_rightRows.map Grid.ofRows
private theorem box17156_13_gram44_right_eq : splitChild? row17156Orientation.signs box17156_13_gram44_run0 0 0 1 2 (70933984157114) true = box17156_13_gram44_right := by decide +kernel

private def box17156_13_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_13_gram44_left.bind (run row17156Orientation.signs 32 0xa172a132a281a27182b5a1b4b2a3a283a382ba32b1328132a2718521a321b3a8b1a682b5b2a4a164a672ba3282a18571a27171207164703287a17421a32173217120a16471647064b24387a2513273a182a1a2717421432140213210))).map Grid.toRows)
private def box17156_13_gram45_run0 : Option (Grid 12) := box17156_13_gram45_run0Rows.map Grid.ofRows
private theorem box17156_13_gram45_run0_eq : (box17156_13_gram44_left.bind (run row17156Orientation.signs 32 0xa172a132a281a27182b5a1b4b2a3a283a382ba32b1328132a2718521a321b3a8b1a682b5b2a4a164a672ba3282a18571a27171207164703287a17421a32173217120a16471647064b24387a2513273a182a1a2717421432140213210)) = box17156_13_gram45_run0 := by decide +kernel

private def box17156_13_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_13_gram45_run0.bind (run row17156Orientation.signs 14 0xa172a132a281a27182b5a1b4b2a3a283a382ba32b1328132a2718521))).map Grid.toRows)
private def box17156_13_gram45_run32 : Option (Grid 12) := box17156_13_gram45_run32Rows.map Grid.ofRows
private theorem box17156_13_gram45_run32_eq : (box17156_13_gram45_run0.bind (run row17156Orientation.signs 14 0xa172a132a281a27182b5a1b4b2a3a283a382ba32b1328132a2718521)) = box17156_13_gram45_run32 := by decide +kernel

private theorem box17156_13_gram45_run : box17156_13_gram44_left.bind (run row17156Orientation.signs 46 0xa172a132a281a27182b5a1b4b2a3a283a382ba32b1328132a2718521a321b3a8b1a682b5b2a4a164a672ba3282a18571a27171207164703287a17421a32173217120a16471647064b24387a2513273a182a1a2717421432140213210) = box17156_13_gram45_run32 :=
  run_from_eq row17156Orientation.signs 32 14 0xa172a132a281a27182b5a1b4b2a3a283a382ba32b1328132a2718521a321b3a8b1a682b5b2a4a164a672ba3282a18571a27171207164703287a17421a32173217120a16471647064b24387a2513273a182a1a2717421432140213210 box17156_13_gram45_run0_eq (box17156_13_gram45_run32_eq)

def box17156_13_gram45 : Tree 12 := .close 46 0xa172a132a281a27182b5a1b4b2a3a283a382ba32b1328132a2718521a321b3a8b1a682b5b2a4a164a672ba3282a18571a27171207164703287a17421a32173217120a16471647064b24387a2513273a182a1a2717421432140213210
private theorem box17156_13_gram45_checked : box17156_13_gram45.checkToFrom row17156Orientation.signs (fun _ => false) box17156_13_gram44_left = true :=
  Tree.checkToFrom_close_eq box17156_13_gram45_run (by decide +kernel)

private def box17156_13_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_13_gram44_right.bind (run row17156Orientation.signs 32 0x62a7a6b3a283a382ba3282a1a271a321b3a882b5a1b4b2a4a164a6726372ba32b1328571a271a32173217120b3a8b1a6b2a4a1647164a672703287a1a271ba617421a32173217164b2437162b1427432513273a1432173203210))).map Grid.toRows)
private def box17156_13_gram46_run0 : Option (Grid 12) := box17156_13_gram46_run0Rows.map Grid.ofRows
private theorem box17156_13_gram46_run0_eq : (box17156_13_gram44_right.bind (run row17156Orientation.signs 32 0x62a7a6b3a283a382ba3282a1a271a321b3a882b5a1b4b2a4a164a6726372ba32b1328571a271a32173217120b3a8b1a6b2a4a1647164a672703287a1a271ba617421a32173217164b2437162b1427432513273a1432173203210)) = box17156_13_gram46_run0 := by decide +kernel

private def box17156_13_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_13_gram46_run0.bind (run row17156Orientation.signs 13 0x62a7a6b3a283a382ba3282a1a271a321b3a882b5a1b4b2a4a164))).map Grid.toRows)
private def box17156_13_gram46_run32 : Option (Grid 12) := box17156_13_gram46_run32Rows.map Grid.ofRows
private theorem box17156_13_gram46_run32_eq : (box17156_13_gram46_run0.bind (run row17156Orientation.signs 13 0x62a7a6b3a283a382ba3282a1a271a321b3a882b5a1b4b2a4a164)) = box17156_13_gram46_run32 := by decide +kernel

private theorem box17156_13_gram46_run : box17156_13_gram44_right.bind (run row17156Orientation.signs 45 0x62a7a6b3a283a382ba3282a1a271a321b3a882b5a1b4b2a4a164a6726372ba32b1328571a271a32173217120b3a8b1a6b2a4a1647164a672703287a1a271ba617421a32173217164b2437162b1427432513273a1432173203210) = box17156_13_gram46_run32 :=
  run_from_eq row17156Orientation.signs 32 13 0x62a7a6b3a283a382ba3282a1a271a321b3a882b5a1b4b2a4a164a6726372ba32b1328571a271a32173217120b3a8b1a6b2a4a1647164a672703287a1a271ba617421a32173217164b2437162b1427432513273a1432173203210 box17156_13_gram46_run0_eq (box17156_13_gram46_run32_eq)

def box17156_13_gram46 : Tree 12 := .close 45 0x62a7a6b3a283a382ba3282a1a271a321b3a882b5a1b4b2a4a164a6726372ba32b1328571a271a32173217120b3a8b1a6b2a4a1647164a672703287a1a271ba617421a32173217164b2437162b1427432513273a1432173203210
private theorem box17156_13_gram46_checked : box17156_13_gram46.checkToFrom row17156Orientation.signs (fun _ => false) box17156_13_gram44_right = true :=
  Tree.checkToFrom_close_eq box17156_13_gram46_run (by decide +kernel)

def box17156_13_gram44 : Tree 12 := .split 11 0x82b3b3a8b2a4ba61a321a672a271a276b1647164a641 1 2 (70933984157114) box17156_13_gram45 box17156_13_gram46
private theorem box17156_13_gram44_checked : box17156_13_gram44.checkToFrom row17156Orientation.signs (fun _ => false) box17156_13_gram42_right = true :=
  Tree.checkToFrom_split_eq box17156_13_gram44_run box17156_13_gram44_left_eq box17156_13_gram44_right_eq box17156_13_gram45_checked box17156_13_gram46_checked

def box17156_13_gram42 : Tree 12 := .split 6 0x743273217162513243213210 1 6 (-131401637969665) box17156_13_gram43 box17156_13_gram44
private theorem box17156_13_gram42_checked : box17156_13_gram42.checkToFrom row17156Orientation.signs (fun _ => false) box17156_13_gram36_right = true :=
  Tree.checkToFrom_split_eq box17156_13_gram42_run box17156_13_gram42_left_eq box17156_13_gram42_right_eq box17156_13_gram43_checked box17156_13_gram44_checked

def box17156_13_gram36 : Tree 12 := .split 0 0x0 1 2 (64755171006430) box17156_13_gram37 box17156_13_gram42
private theorem box17156_13_gram36_checked : box17156_13_gram36.checkToFrom row17156Orientation.signs (fun _ => false) box17156_13_gram32_right = true :=
  Tree.checkToFrom_split_eq box17156_13_gram36_run box17156_13_gram36_left_eq box17156_13_gram36_right_eq box17156_13_gram37_checked box17156_13_gram42_checked

def box17156_13_gram32 : Tree 12 := .split 1 0x5142 1 6 (-142481401950509) box17156_13_gram33 box17156_13_gram36
theorem box17156_13_gram32_checked : box17156_13_gram32.checkToFrom row17156Orientation.signs (fun _ => false) box17156_13_gram10_right = true :=
  Tree.checkToFrom_split_eq box17156_13_gram32_run box17156_13_gram32_left_eq box17156_13_gram32_right_eq box17156_13_gram33_checked box17156_13_gram36_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
