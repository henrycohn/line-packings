module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29512Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29512Box15.Bounds

/-! # Gram checks for row 29512 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box29512_15_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_15_gram76_right.bind (run row29512Orientation.signs 3 0x813083408320))).map Grid.toRows)
private def box29512_15_gram108_run0 : Option (Grid 12) := box29512_15_gram108_run0Rows.map Grid.ofRows
private theorem box29512_15_gram108_run0_eq : (box29512_15_gram76_right.bind (run row29512Orientation.signs 3 0x813083408320)) = box29512_15_gram108_run0 := by decide +kernel

private theorem box29512_15_gram108_run : box29512_15_gram76_right.bind (run row29512Orientation.signs 3 0x813083408320) = box29512_15_gram108_run0 :=
  box29512_15_gram108_run0_eq

private def box29512_15_gram108_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_15_gram108_run0 0 0 4 8 (-108548709445532) false).map Grid.toRows)
private def box29512_15_gram108_left : Option (Grid 12) := box29512_15_gram108_leftRows.map Grid.ofRows
private theorem box29512_15_gram108_left_eq : splitChild? row29512Orientation.signs box29512_15_gram108_run0 0 0 4 8 (-108548709445532) false = box29512_15_gram108_left := by decide +kernel

private def box29512_15_gram108_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_15_gram108_run0 0 0 4 8 (-108548709445532) true).map Grid.toRows)
private def box29512_15_gram108_right : Option (Grid 12) := box29512_15_gram108_rightRows.map Grid.ofRows
private theorem box29512_15_gram108_right_eq : splitChild? row29512Orientation.signs box29512_15_gram108_run0 0 0 4 8 (-108548709445532) true = box29512_15_gram108_right := by decide +kernel

private theorem box29512_15_gram109_run : box29512_15_gram108_left.bind (run row29512Orientation.signs 0 0x0) = box29512_15_gram108_left :=
  run_from_zero row29512Orientation.signs 0 box29512_15_gram108_left

private def box29512_15_gram109_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_15_gram108_left 0 0 0 8 (198702296769904) false).map Grid.toRows)
private def box29512_15_gram109_left : Option (Grid 12) := box29512_15_gram109_leftRows.map Grid.ofRows
private theorem box29512_15_gram109_left_eq : splitChild? row29512Orientation.signs box29512_15_gram108_left 0 0 0 8 (198702296769904) false = box29512_15_gram109_left := by decide +kernel

private def box29512_15_gram109_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_15_gram108_left 0 0 0 8 (198702296769904) true).map Grid.toRows)
private def box29512_15_gram109_right : Option (Grid 12) := box29512_15_gram109_rightRows.map Grid.ofRows
private theorem box29512_15_gram109_right_eq : splitChild? row29512Orientation.signs box29512_15_gram108_left 0 0 0 8 (198702296769904) true = box29512_15_gram109_right := by decide +kernel

private def box29512_15_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_15_gram109_left.bind (run row29512Orientation.signs 10 0xa031a184a1322130a28487914280328081408130))).map Grid.toRows)
private def box29512_15_gram110_run0 : Option (Grid 12) := box29512_15_gram110_run0Rows.map Grid.ofRows
private theorem box29512_15_gram110_run0_eq : (box29512_15_gram109_left.bind (run row29512Orientation.signs 10 0xa031a184a1322130a28487914280328081408130)) = box29512_15_gram110_run0 := by decide +kernel

private theorem box29512_15_gram110_run : box29512_15_gram109_left.bind (run row29512Orientation.signs 10 0xa031a184a1322130a28487914280328081408130) = box29512_15_gram110_run0 :=
  box29512_15_gram110_run0_eq

private def box29512_15_gram110_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_15_gram110_run0 0 0 4 8 (-114168162123527) false).map Grid.toRows)
private def box29512_15_gram110_left : Option (Grid 12) := box29512_15_gram110_leftRows.map Grid.ofRows
private theorem box29512_15_gram110_left_eq : splitChild? row29512Orientation.signs box29512_15_gram110_run0 0 0 4 8 (-114168162123527) false = box29512_15_gram110_left := by decide +kernel

private def box29512_15_gram110_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_15_gram110_run0 0 0 4 8 (-114168162123527) true).map Grid.toRows)
private def box29512_15_gram110_right : Option (Grid 12) := box29512_15_gram110_rightRows.map Grid.ofRows
private theorem box29512_15_gram110_right_eq : splitChild? row29512Orientation.signs box29512_15_gram110_run0 0 0 4 8 (-114168162123527) true = box29512_15_gram110_right := by decide +kernel

private def box29512_15_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_15_gram110_left.bind (run row29512Orientation.signs 20 0x867264877082617276818740714061a5a685708287402130a1842183708285323280874083408140))).map Grid.toRows)
private def box29512_15_gram111_run0 : Option (Grid 12) := box29512_15_gram111_run0Rows.map Grid.ofRows
private theorem box29512_15_gram111_run0_eq : (box29512_15_gram110_left.bind (run row29512Orientation.signs 20 0x867264877082617276818740714061a5a685708287402130a1842183708285323280874083408140)) = box29512_15_gram111_run0 := by decide +kernel

private theorem box29512_15_gram111_run : box29512_15_gram110_left.bind (run row29512Orientation.signs 20 0x867264877082617276818740714061a5a685708287402130a1842183708285323280874083408140) = box29512_15_gram111_run0 :=
  box29512_15_gram111_run0_eq

private def box29512_15_gram111_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_15_gram111_run0 0 0 0 8 (193204016330137) false).map Grid.toRows)
private def box29512_15_gram111_left : Option (Grid 12) := box29512_15_gram111_leftRows.map Grid.ofRows
private theorem box29512_15_gram111_left_eq : splitChild? row29512Orientation.signs box29512_15_gram111_run0 0 0 0 8 (193204016330137) false = box29512_15_gram111_left := by decide +kernel

private def box29512_15_gram111_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_15_gram111_run0 0 0 0 8 (193204016330137) true).map Grid.toRows)
private def box29512_15_gram111_right : Option (Grid 12) := box29512_15_gram111_rightRows.map Grid.ofRows
private theorem box29512_15_gram111_right_eq : splitChild? row29512Orientation.signs box29512_15_gram111_run0 0 0 0 8 (193204016330137) true = box29512_15_gram111_right := by decide +kernel

private def box29512_15_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_15_gram111_left.bind (run row29512Orientation.signs 24 0xa761a651a641a7407140718661a5a685a165a6847684a1846184a08485a3708286726472768164814280874081407140))).map Grid.toRows)
private def box29512_15_gram112_run0 : Option (Grid 12) := box29512_15_gram112_run0Rows.map Grid.ofRows
private theorem box29512_15_gram112_run0_eq : (box29512_15_gram111_left.bind (run row29512Orientation.signs 24 0xa761a651a641a7407140718661a5a685a165a6847684a1846184a08485a3708286726472768164814280874081407140)) = box29512_15_gram112_run0 := by decide +kernel

private theorem box29512_15_gram112_run : box29512_15_gram111_left.bind (run row29512Orientation.signs 24 0xa761a651a641a7407140718661a5a685a165a6847684a1846184a08485a3708286726472768164814280874081407140) = box29512_15_gram112_run0 :=
  box29512_15_gram112_run0_eq

def box29512_15_gram112 : Tree 12 := .close 24 0xa761a651a641a7407140718661a5a685a165a6847684a1846184a08485a3708286726472768164814280874081407140
private theorem box29512_15_gram112_checked : box29512_15_gram112.checkToFrom row29512Orientation.signs (fun _ => false) box29512_15_gram111_left = true :=
  Tree.checkToFrom_close_eq box29512_15_gram112_run (by decide +kernel)

private def box29512_15_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_15_gram111_right.bind (run row29512Orientation.signs 32 0x817661a5a1657684a672867261726481a65187217621a7407140213061a5a684a284a1846184a0842183708286726472768164814280328087408340814071408320))).map Grid.toRows)
private def box29512_15_gram113_run0 : Option (Grid 12) := box29512_15_gram113_run0Rows.map Grid.ofRows
private theorem box29512_15_gram113_run0_eq : (box29512_15_gram111_right.bind (run row29512Orientation.signs 32 0x817661a5a1657684a672867261726481a65187217621a7407140213061a5a684a284a1846184a0842183708286726472768164814280328087408340814071408320)) = box29512_15_gram113_run0 := by decide +kernel

private def box29512_15_gram113_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_15_gram113_run0.bind (run row29512Orientation.signs 1 0x8176))).map Grid.toRows)
private def box29512_15_gram113_run32 : Option (Grid 12) := box29512_15_gram113_run32Rows.map Grid.ofRows
private theorem box29512_15_gram113_run32_eq : (box29512_15_gram113_run0.bind (run row29512Orientation.signs 1 0x8176)) = box29512_15_gram113_run32 := by decide +kernel

private theorem box29512_15_gram113_run : box29512_15_gram111_right.bind (run row29512Orientation.signs 33 0x817661a5a1657684a672867261726481a65187217621a7407140213061a5a684a284a1846184a0842183708286726472768164814280328087408340814071408320) = box29512_15_gram113_run32 :=
  run_from_eq row29512Orientation.signs 32 1 0x817661a5a1657684a672867261726481a65187217621a7407140213061a5a684a284a1846184a0842183708286726472768164814280328087408340814071408320 box29512_15_gram113_run0_eq (box29512_15_gram113_run32_eq)

def box29512_15_gram113 : Tree 12 := .close 33 0x817661a5a1657684a672867261726481a65187217621a7407140213061a5a684a284a1846184a0842183708286726472768164814280328087408340814071408320
private theorem box29512_15_gram113_checked : box29512_15_gram113.checkToFrom row29512Orientation.signs (fun _ => false) box29512_15_gram111_right = true :=
  Tree.checkToFrom_close_eq box29512_15_gram113_run (by decide +kernel)

def box29512_15_gram111 : Tree 12 := .split 20 0x867264877082617276818740714061a5a685708287402130a1842183708285323280874083408140 0 8 (193204016330137) box29512_15_gram112 box29512_15_gram113
private theorem box29512_15_gram111_checked : box29512_15_gram111.checkToFrom row29512Orientation.signs (fun _ => false) box29512_15_gram110_left = true :=
  Tree.checkToFrom_split_eq box29512_15_gram111_run box29512_15_gram111_left_eq box29512_15_gram111_right_eq box29512_15_gram112_checked box29512_15_gram113_checked

private def box29512_15_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_15_gram110_right.bind (run row29512Orientation.signs 4 0x7681874061a5a685))).map Grid.toRows)
private def box29512_15_gram114_run0 : Option (Grid 12) := box29512_15_gram114_run0Rows.map Grid.ofRows
private theorem box29512_15_gram114_run0_eq : (box29512_15_gram110_right.bind (run row29512Orientation.signs 4 0x7681874061a5a685)) = box29512_15_gram114_run0 := by decide +kernel

private theorem box29512_15_gram114_run : box29512_15_gram110_right.bind (run row29512Orientation.signs 4 0x7681874061a5a685) = box29512_15_gram114_run0 :=
  box29512_15_gram114_run0_eq

private def box29512_15_gram114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_15_gram114_run0 0 0 0 8 (193204016330137) false).map Grid.toRows)
private def box29512_15_gram114_left : Option (Grid 12) := box29512_15_gram114_leftRows.map Grid.ofRows
private theorem box29512_15_gram114_left_eq : splitChild? row29512Orientation.signs box29512_15_gram114_run0 0 0 0 8 (193204016330137) false = box29512_15_gram114_left := by decide +kernel

private def box29512_15_gram114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_15_gram114_run0 0 0 0 8 (193204016330137) true).map Grid.toRows)
private def box29512_15_gram114_right : Option (Grid 12) := box29512_15_gram114_rightRows.map Grid.ofRows
private theorem box29512_15_gram114_right_eq : splitChild? row29512Orientation.signs box29512_15_gram114_run0 0 0 0 8 (193204016330137) true = box29512_15_gram114_right := by decide +kernel

private def box29512_15_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_15_gram114_left.bind (run row29512Orientation.signs 13 0xa1656184a6726481a740a284a184a08470826472874242808140))).map Grid.toRows)
private def box29512_15_gram115_run0 : Option (Grid 12) := box29512_15_gram115_run0Rows.map Grid.ofRows
private theorem box29512_15_gram115_run0_eq : (box29512_15_gram114_left.bind (run row29512Orientation.signs 13 0xa1656184a6726481a740a284a184a08470826472874242808140)) = box29512_15_gram115_run0 := by decide +kernel

private theorem box29512_15_gram115_run : box29512_15_gram114_left.bind (run row29512Orientation.signs 13 0xa1656184a6726481a740a284a184a08470826472874242808140) = box29512_15_gram115_run0 :=
  box29512_15_gram115_run0_eq

def box29512_15_gram115 : Tree 12 := .close 13 0xa1656184a6726481a740a284a184a08470826472874242808140
private theorem box29512_15_gram115_checked : box29512_15_gram115.checkToFrom row29512Orientation.signs (fun _ => false) box29512_15_gram114_left = true :=
  Tree.checkToFrom_close_eq box29512_15_gram115_run (by decide +kernel)

private def box29512_15_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_15_gram114_right.bind (run row29512Orientation.signs 30 0x627176217140718661a5a165768461847082a672867276816481a740874071402130a284a1846184a084218370826472874242803280874083408140))).map Grid.toRows)
private def box29512_15_gram116_run0 : Option (Grid 12) := box29512_15_gram116_run0Rows.map Grid.ofRows
private theorem box29512_15_gram116_run0_eq : (box29512_15_gram114_right.bind (run row29512Orientation.signs 30 0x627176217140718661a5a165768461847082a672867276816481a740874071402130a284a1846184a084218370826472874242803280874083408140)) = box29512_15_gram116_run0 := by decide +kernel

private theorem box29512_15_gram116_run : box29512_15_gram114_right.bind (run row29512Orientation.signs 30 0x627176217140718661a5a165768461847082a672867276816481a740874071402130a284a1846184a084218370826472874242803280874083408140) = box29512_15_gram116_run0 :=
  box29512_15_gram116_run0_eq

def box29512_15_gram116 : Tree 12 := .close 30 0x627176217140718661a5a165768461847082a672867276816481a740874071402130a284a1846184a084218370826472874242803280874083408140
private theorem box29512_15_gram116_checked : box29512_15_gram116.checkToFrom row29512Orientation.signs (fun _ => false) box29512_15_gram114_right = true :=
  Tree.checkToFrom_close_eq box29512_15_gram116_run (by decide +kernel)

def box29512_15_gram114 : Tree 12 := .split 4 0x7681874061a5a685 0 8 (193204016330137) box29512_15_gram115 box29512_15_gram116
private theorem box29512_15_gram114_checked : box29512_15_gram114.checkToFrom row29512Orientation.signs (fun _ => false) box29512_15_gram110_right = true :=
  Tree.checkToFrom_split_eq box29512_15_gram114_run box29512_15_gram114_left_eq box29512_15_gram114_right_eq box29512_15_gram115_checked box29512_15_gram116_checked

def box29512_15_gram110 : Tree 12 := .split 10 0xa031a184a1322130a28487914280328081408130 4 8 (-114168162123527) box29512_15_gram111 box29512_15_gram114
private theorem box29512_15_gram110_checked : box29512_15_gram110.checkToFrom row29512Orientation.signs (fun _ => false) box29512_15_gram109_left = true :=
  Tree.checkToFrom_split_eq box29512_15_gram110_run box29512_15_gram110_left_eq box29512_15_gram110_right_eq box29512_15_gram111_checked box29512_15_gram114_checked

private def box29512_15_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_15_gram109_right.bind (run row29512Orientation.signs 6 0x879132808740834081308320))).map Grid.toRows)
private def box29512_15_gram117_run0 : Option (Grid 12) := box29512_15_gram117_run0Rows.map Grid.ofRows
private theorem box29512_15_gram117_run0_eq : (box29512_15_gram109_right.bind (run row29512Orientation.signs 6 0x879132808740834081308320)) = box29512_15_gram117_run0 := by decide +kernel

private theorem box29512_15_gram117_run : box29512_15_gram109_right.bind (run row29512Orientation.signs 6 0x879132808740834081308320) = box29512_15_gram117_run0 :=
  box29512_15_gram117_run0_eq

private def box29512_15_gram117_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_15_gram117_run0 0 0 4 8 (-114168162123527) false).map Grid.toRows)
private def box29512_15_gram117_left : Option (Grid 12) := box29512_15_gram117_leftRows.map Grid.ofRows
private theorem box29512_15_gram117_left_eq : splitChild? row29512Orientation.signs box29512_15_gram117_run0 0 0 4 8 (-114168162123527) false = box29512_15_gram117_left := by decide +kernel

private def box29512_15_gram117_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_15_gram117_run0 0 0 4 8 (-114168162123527) true).map Grid.toRows)
private def box29512_15_gram117_right : Option (Grid 12) := box29512_15_gram117_rightRows.map Grid.ofRows
private theorem box29512_15_gram117_right_eq : splitChild? row29512Orientation.signs box29512_15_gram117_run0 0 0 4 8 (-114168162123527) true = box29512_15_gram117_right := by decide +kernel

private def box29512_15_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_15_gram117_left.bind (run row29512Orientation.signs 1 0x3084))).map Grid.toRows)
private def box29512_15_gram118_run0 : Option (Grid 12) := box29512_15_gram118_run0Rows.map Grid.ofRows
private theorem box29512_15_gram118_run0_eq : (box29512_15_gram117_left.bind (run row29512Orientation.signs 1 0x3084)) = box29512_15_gram118_run0 := by decide +kernel

private theorem box29512_15_gram118_run : box29512_15_gram117_left.bind (run row29512Orientation.signs 1 0x3084) = box29512_15_gram118_run0 :=
  box29512_15_gram118_run0_eq

def box29512_15_gram118 : Tree 12 := .close 1 0x3084
private theorem box29512_15_gram118_checked : box29512_15_gram118.checkToFrom row29512Orientation.signs (fun _ => false) box29512_15_gram117_left = true :=
  Tree.checkToFrom_close_eq box29512_15_gram118_run (by decide +kernel)

private def box29512_15_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_15_gram117_right.bind (run row29512Orientation.signs 18 0x714021303210708287217140213032107082872171402130321070828721213021838140))).map Grid.toRows)
private def box29512_15_gram119_run0 : Option (Grid 12) := box29512_15_gram119_run0Rows.map Grid.ofRows
private theorem box29512_15_gram119_run0_eq : (box29512_15_gram117_right.bind (run row29512Orientation.signs 18 0x714021303210708287217140213032107082872171402130321070828721213021838140)) = box29512_15_gram119_run0 := by decide +kernel

private theorem box29512_15_gram119_run : box29512_15_gram117_right.bind (run row29512Orientation.signs 18 0x714021303210708287217140213032107082872171402130321070828721213021838140) = box29512_15_gram119_run0 :=
  box29512_15_gram119_run0_eq

private def box29512_15_gram119_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_15_gram119_run0 0 0 0 8 (204200577209671) false).map Grid.toRows)
private def box29512_15_gram119_left : Option (Grid 12) := box29512_15_gram119_leftRows.map Grid.ofRows
private theorem box29512_15_gram119_left_eq : splitChild? row29512Orientation.signs box29512_15_gram119_run0 0 0 0 8 (204200577209671) false = box29512_15_gram119_left := by decide +kernel

private def box29512_15_gram119_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_15_gram119_run0 0 0 0 8 (204200577209671) true).map Grid.toRows)
private def box29512_15_gram119_right : Option (Grid 12) := box29512_15_gram119_rightRows.map Grid.ofRows
private theorem box29512_15_gram119_right_eq : splitChild? row29512Orientation.signs box29512_15_gram119_run0 0 0 0 8 (204200577209671) true = box29512_15_gram119_right := by decide +kernel

private def box29512_15_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_15_gram119_left.bind (run row29512Orientation.signs 27 0x6271762171402130321061a5a1657082a672617276818721a74071402130321061a5a784a284a184a084218370828721428083408140))).map Grid.toRows)
private def box29512_15_gram120_run0 : Option (Grid 12) := box29512_15_gram120_run0Rows.map Grid.ofRows
private theorem box29512_15_gram120_run0_eq : (box29512_15_gram119_left.bind (run row29512Orientation.signs 27 0x6271762171402130321061a5a1657082a672617276818721a74071402130321061a5a784a284a184a084218370828721428083408140)) = box29512_15_gram120_run0 := by decide +kernel

private theorem box29512_15_gram120_run : box29512_15_gram119_left.bind (run row29512Orientation.signs 27 0x6271762171402130321061a5a1657082a672617276818721a74071402130321061a5a784a284a184a084218370828721428083408140) = box29512_15_gram120_run0 :=
  box29512_15_gram120_run0_eq

def box29512_15_gram120 : Tree 12 := .close 27 0x6271762171402130321061a5a1657082a672617276818721a74071402130321061a5a784a284a184a084218370828721428083408140
private theorem box29512_15_gram120_checked : box29512_15_gram120.checkToFrom row29512Orientation.signs (fun _ => false) box29512_15_gram119_left = true :=
  Tree.checkToFrom_close_eq box29512_15_gram120_run (by decide +kernel)

private def box29512_15_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_15_gram119_right.bind (run row29512Orientation.signs 2 0x80438320))).map Grid.toRows)
private def box29512_15_gram121_run0 : Option (Grid 12) := box29512_15_gram121_run0Rows.map Grid.ofRows
private theorem box29512_15_gram121_run0_eq : (box29512_15_gram119_right.bind (run row29512Orientation.signs 2 0x80438320)) = box29512_15_gram121_run0 := by decide +kernel

private theorem box29512_15_gram121_run : box29512_15_gram119_right.bind (run row29512Orientation.signs 2 0x80438320) = box29512_15_gram121_run0 :=
  box29512_15_gram121_run0_eq

def box29512_15_gram121 : Tree 12 := .close 2 0x80438320
private theorem box29512_15_gram121_checked : box29512_15_gram121.checkToFrom row29512Orientation.signs (fun _ => false) box29512_15_gram119_right = true :=
  Tree.checkToFrom_close_eq box29512_15_gram121_run (by decide +kernel)

def box29512_15_gram119 : Tree 12 := .split 18 0x714021303210708287217140213032107082872171402130321070828721213021838140 0 8 (204200577209671) box29512_15_gram120 box29512_15_gram121
private theorem box29512_15_gram119_checked : box29512_15_gram119.checkToFrom row29512Orientation.signs (fun _ => false) box29512_15_gram117_right = true :=
  Tree.checkToFrom_split_eq box29512_15_gram119_run box29512_15_gram119_left_eq box29512_15_gram119_right_eq box29512_15_gram120_checked box29512_15_gram121_checked

def box29512_15_gram117 : Tree 12 := .split 6 0x879132808740834081308320 4 8 (-114168162123527) box29512_15_gram118 box29512_15_gram119
private theorem box29512_15_gram117_checked : box29512_15_gram117.checkToFrom row29512Orientation.signs (fun _ => false) box29512_15_gram109_right = true :=
  Tree.checkToFrom_split_eq box29512_15_gram117_run box29512_15_gram117_left_eq box29512_15_gram117_right_eq box29512_15_gram118_checked box29512_15_gram119_checked

def box29512_15_gram109 : Tree 12 := .split 0 0x0 0 8 (198702296769904) box29512_15_gram110 box29512_15_gram117
private theorem box29512_15_gram109_checked : box29512_15_gram109.checkToFrom row29512Orientation.signs (fun _ => false) box29512_15_gram108_left = true :=
  Tree.checkToFrom_split_eq box29512_15_gram109_run box29512_15_gram109_left_eq box29512_15_gram109_right_eq box29512_15_gram110_checked box29512_15_gram117_checked

private theorem box29512_15_gram122_run : box29512_15_gram108_right.bind (run row29512Orientation.signs 0 0x0) = box29512_15_gram108_right :=
  run_from_zero row29512Orientation.signs 0 box29512_15_gram108_right

private def box29512_15_gram122_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_15_gram108_right 0 0 0 8 (198702296769904) false).map Grid.toRows)
private def box29512_15_gram122_left : Option (Grid 12) := box29512_15_gram122_leftRows.map Grid.ofRows
private theorem box29512_15_gram122_left_eq : splitChild? row29512Orientation.signs box29512_15_gram108_right 0 0 0 8 (198702296769904) false = box29512_15_gram122_left := by decide +kernel

private def box29512_15_gram122_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_15_gram108_right 0 0 0 8 (198702296769904) true).map Grid.toRows)
private def box29512_15_gram122_right : Option (Grid 12) := box29512_15_gram122_rightRows.map Grid.ofRows
private theorem box29512_15_gram122_right_eq : splitChild? row29512Orientation.signs box29512_15_gram108_right 0 0 0 8 (198702296769904) true = box29512_15_gram122_right := by decide +kernel

private def box29512_15_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_15_gram122_left.bind (run row29512Orientation.signs 11 0x61a5a184a074a1322130a784a2848742428032808140))).map Grid.toRows)
private def box29512_15_gram123_run0 : Option (Grid 12) := box29512_15_gram123_run0Rows.map Grid.ofRows
private theorem box29512_15_gram123_run0_eq : (box29512_15_gram122_left.bind (run row29512Orientation.signs 11 0x61a5a184a074a1322130a784a2848742428032808140)) = box29512_15_gram123_run0 := by decide +kernel

private theorem box29512_15_gram123_run : box29512_15_gram122_left.bind (run row29512Orientation.signs 11 0x61a5a184a074a1322130a784a2848742428032808140) = box29512_15_gram123_run0 :=
  box29512_15_gram123_run0_eq

private def box29512_15_gram123_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_15_gram123_run0 0 0 4 8 (-102929256767537) false).map Grid.toRows)
private def box29512_15_gram123_left : Option (Grid 12) := box29512_15_gram123_leftRows.map Grid.ofRows
private theorem box29512_15_gram123_left_eq : splitChild? row29512Orientation.signs box29512_15_gram123_run0 0 0 4 8 (-102929256767537) false = box29512_15_gram123_left := by decide +kernel

private def box29512_15_gram123_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_15_gram123_run0 0 0 4 8 (-102929256767537) true).map Grid.toRows)
private def box29512_15_gram123_right : Option (Grid 12) := box29512_15_gram123_rightRows.map Grid.ofRows
private theorem box29512_15_gram123_right_eq : splitChild? row29512Orientation.signs box29512_15_gram123_run0 0 0 4 8 (-102929256767537) true = box29512_15_gram123_right := by decide +kernel

private def box29512_15_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_15_gram123_left.bind (run row29512Orientation.signs 15 0x61a5a6516184648161a5a65161a5a651a184618464727681428087408140))).map Grid.toRows)
private def box29512_15_gram124_run0 : Option (Grid 12) := box29512_15_gram124_run0Rows.map Grid.ofRows
private theorem box29512_15_gram124_run0_eq : (box29512_15_gram123_left.bind (run row29512Orientation.signs 15 0x61a5a6516184648161a5a65161a5a651a184618464727681428087408140)) = box29512_15_gram124_run0 := by decide +kernel

private theorem box29512_15_gram124_run : box29512_15_gram123_left.bind (run row29512Orientation.signs 15 0x61a5a6516184648161a5a65161a5a651a184618464727681428087408140) = box29512_15_gram124_run0 :=
  box29512_15_gram124_run0_eq

private def box29512_15_gram124_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_15_gram124_run0 0 0 0 8 (193204016330137) false).map Grid.toRows)
private def box29512_15_gram124_left : Option (Grid 12) := box29512_15_gram124_leftRows.map Grid.ofRows
private theorem box29512_15_gram124_left_eq : splitChild? row29512Orientation.signs box29512_15_gram124_run0 0 0 0 8 (193204016330137) false = box29512_15_gram124_left := by decide +kernel

private def box29512_15_gram124_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_15_gram124_run0 0 0 0 8 (193204016330137) true).map Grid.toRows)
private def box29512_15_gram124_right : Option (Grid 12) := box29512_15_gram124_rightRows.map Grid.ofRows
private theorem box29512_15_gram124_right_eq : splitChild? row29512Orientation.signs box29512_15_gram124_run0 0 0 0 8 (193204016330137) true = box29512_15_gram124_right := by decide +kernel

private def box29512_15_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_15_gram124_left.bind (run row29512Orientation.signs 13 0xa165a68461848642648161a5a684a18464728642648142808140))).map Grid.toRows)
private def box29512_15_gram125_run0 : Option (Grid 12) := box29512_15_gram125_run0Rows.map Grid.ofRows
private theorem box29512_15_gram125_run0_eq : (box29512_15_gram124_left.bind (run row29512Orientation.signs 13 0xa165a68461848642648161a5a684a18464728642648142808140)) = box29512_15_gram125_run0 := by decide +kernel

private theorem box29512_15_gram125_run : box29512_15_gram124_left.bind (run row29512Orientation.signs 13 0xa165a68461848642648161a5a684a18464728642648142808140) = box29512_15_gram125_run0 :=
  box29512_15_gram125_run0_eq

def box29512_15_gram125 : Tree 12 := .close 13 0xa165a68461848642648161a5a684a18464728642648142808140
private theorem box29512_15_gram125_checked : box29512_15_gram125.checkToFrom row29512Orientation.signs (fun _ => false) box29512_15_gram124_left = true :=
  Tree.checkToFrom_close_eq box29512_15_gram125_run (by decide +kernel)

private def box29512_15_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_15_gram124_right.bind (run row29512Orientation.signs 32 0x8310817661a5a165a6847684618486426481a6518740714061a561847082a67286426481a651a7408740a284a1846184a084708264728742864264814280874083408140))).map Grid.toRows)
private def box29512_15_gram126_run0 : Option (Grid 12) := box29512_15_gram126_run0Rows.map Grid.ofRows
private theorem box29512_15_gram126_run0_eq : (box29512_15_gram124_right.bind (run row29512Orientation.signs 32 0x8310817661a5a165a6847684618486426481a6518740714061a561847082a67286426481a651a7408740a284a1846184a084708264728742864264814280874083408140)) = box29512_15_gram126_run0 := by decide +kernel

private def box29512_15_gram126_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_15_gram126_run0.bind (run row29512Orientation.signs 2 0x83108176))).map Grid.toRows)
private def box29512_15_gram126_run32 : Option (Grid 12) := box29512_15_gram126_run32Rows.map Grid.ofRows
private theorem box29512_15_gram126_run32_eq : (box29512_15_gram126_run0.bind (run row29512Orientation.signs 2 0x83108176)) = box29512_15_gram126_run32 := by decide +kernel

private theorem box29512_15_gram126_run : box29512_15_gram124_right.bind (run row29512Orientation.signs 34 0x8310817661a5a165a6847684618486426481a6518740714061a561847082a67286426481a651a7408740a284a1846184a084708264728742864264814280874083408140) = box29512_15_gram126_run32 :=
  run_from_eq row29512Orientation.signs 32 2 0x8310817661a5a165a6847684618486426481a6518740714061a561847082a67286426481a651a7408740a284a1846184a084708264728742864264814280874083408140 box29512_15_gram126_run0_eq (box29512_15_gram126_run32_eq)

def box29512_15_gram126 : Tree 12 := .close 34 0x8310817661a5a165a6847684618486426481a6518740714061a561847082a67286426481a651a7408740a284a1846184a084708264728742864264814280874083408140
private theorem box29512_15_gram126_checked : box29512_15_gram126.checkToFrom row29512Orientation.signs (fun _ => false) box29512_15_gram124_right = true :=
  Tree.checkToFrom_close_eq box29512_15_gram126_run (by decide +kernel)

def box29512_15_gram124 : Tree 12 := .split 15 0x61a5a6516184648161a5a65161a5a651a184618464727681428087408140 0 8 (193204016330137) box29512_15_gram125 box29512_15_gram126
private theorem box29512_15_gram124_checked : box29512_15_gram124.checkToFrom row29512Orientation.signs (fun _ => false) box29512_15_gram123_left = true :=
  Tree.checkToFrom_split_eq box29512_15_gram124_run box29512_15_gram124_left_eq box29512_15_gram124_right_eq box29512_15_gram125_checked box29512_15_gram126_checked

private def box29512_15_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_15_gram123_right.bind (run row29512Orientation.signs 11 0x61a5a65161a5a651a184618464727681428087408140))).map Grid.toRows)
private def box29512_15_gram127_run0 : Option (Grid 12) := box29512_15_gram127_run0Rows.map Grid.ofRows
private theorem box29512_15_gram127_run0_eq : (box29512_15_gram123_right.bind (run row29512Orientation.signs 11 0x61a5a65161a5a651a184618464727681428087408140)) = box29512_15_gram127_run0 := by decide +kernel

private theorem box29512_15_gram127_run : box29512_15_gram123_right.bind (run row29512Orientation.signs 11 0x61a5a65161a5a651a184618464727681428087408140) = box29512_15_gram127_run0 :=
  box29512_15_gram127_run0_eq

private def box29512_15_gram127_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_15_gram127_run0 0 0 0 8 (193204016330137) false).map Grid.toRows)
private def box29512_15_gram127_left : Option (Grid 12) := box29512_15_gram127_leftRows.map Grid.ofRows
private theorem box29512_15_gram127_left_eq : splitChild? row29512Orientation.signs box29512_15_gram127_run0 0 0 0 8 (193204016330137) false = box29512_15_gram127_left := by decide +kernel

private def box29512_15_gram127_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_15_gram127_run0 0 0 0 8 (193204016330137) true).map Grid.toRows)
private def box29512_15_gram127_right : Option (Grid 12) := box29512_15_gram127_rightRows.map Grid.ofRows
private theorem box29512_15_gram127_right_eq : splitChild? row29512Orientation.signs box29512_15_gram127_run0 0 0 0 8 (193204016330137) true = box29512_15_gram127_right := by decide +kernel

private def box29512_15_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_15_gram127_left.bind (run row29512Orientation.signs 21 0x86718741718661a5a165a684768486426481a65161a5a684a18471846184647287428642648142808140))).map Grid.toRows)
private def box29512_15_gram128_run0 : Option (Grid 12) := box29512_15_gram128_run0Rows.map Grid.ofRows
private theorem box29512_15_gram128_run0_eq : (box29512_15_gram127_left.bind (run row29512Orientation.signs 21 0x86718741718661a5a165a684768486426481a65161a5a684a18471846184647287428642648142808140)) = box29512_15_gram128_run0 := by decide +kernel

private theorem box29512_15_gram128_run : box29512_15_gram127_left.bind (run row29512Orientation.signs 21 0x86718741718661a5a165a684768486426481a65161a5a684a18471846184647287428642648142808140) = box29512_15_gram128_run0 :=
  box29512_15_gram128_run0_eq

def box29512_15_gram128 : Tree 12 := .close 21 0x86718741718661a5a165a684768486426481a65161a5a684a18471846184647287428642648142808140
private theorem box29512_15_gram128_checked : box29512_15_gram128.checkToFrom row29512Orientation.signs (fun _ => false) box29512_15_gram127_left = true :=
  Tree.checkToFrom_close_eq box29512_15_gram128_run (by decide +kernel)

private def box29512_15_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_15_gram127_right.bind (run row29512Orientation.signs 32 0xb187b18661a5a165a68471846184867287b1b891b1867684b183b891b381b186b183b891b381b1868642b891b186b8916481b18661a5b16561848642b8916481a651b58661a5b165618485a386426481a651534154a0b58661a550a3864254a1a651a340a18471846184a08491836472874286426481b8714280874083408140))).map Grid.toRows)
private def box29512_15_gram129_run0 : Option (Grid 12) := box29512_15_gram129_run0Rows.map Grid.ofRows
private theorem box29512_15_gram129_run0_eq : (box29512_15_gram127_right.bind (run row29512Orientation.signs 32 0xb187b18661a5a165a68471846184867287b1b891b1867684b183b891b381b186b183b891b381b1868642b891b186b8916481b18661a5b16561848642b8916481a651b58661a5b165618485a386426481a651534154a0b58661a550a3864254a1a651a340a18471846184a08491836472874286426481b8714280874083408140)) = box29512_15_gram129_run0 := by decide +kernel

private def box29512_15_gram129_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_15_gram129_run0.bind (run row29512Orientation.signs 32 0xb187b18661a5a165a68471846184867287b1b891b1867684b183b891b381b186b183b891b381b1868642b891b186b8916481b18661a5b16561848642b8916481))).map Grid.toRows)
private def box29512_15_gram129_run32 : Option (Grid 12) := box29512_15_gram129_run32Rows.map Grid.ofRows
private theorem box29512_15_gram129_run32_eq : (box29512_15_gram129_run0.bind (run row29512Orientation.signs 32 0xb187b18661a5a165a68471846184867287b1b891b1867684b183b891b381b186b183b891b381b1868642b891b186b8916481b18661a5b16561848642b8916481)) = box29512_15_gram129_run32 := by decide +kernel

private theorem box29512_15_gram129_run : box29512_15_gram127_right.bind (run row29512Orientation.signs 64 0xb187b18661a5a165a68471846184867287b1b891b1867684b183b891b381b186b183b891b381b1868642b891b186b8916481b18661a5b16561848642b8916481a651b58661a5b165618485a386426481a651534154a0b58661a550a3864254a1a651a340a18471846184a08491836472874286426481b8714280874083408140) = box29512_15_gram129_run32 :=
  run_from_eq row29512Orientation.signs 32 32 0xb187b18661a5a165a68471846184867287b1b891b1867684b183b891b381b186b183b891b381b1868642b891b186b8916481b18661a5b16561848642b8916481a651b58661a5b165618485a386426481a651534154a0b58661a550a3864254a1a651a340a18471846184a08491836472874286426481b8714280874083408140 box29512_15_gram129_run0_eq (box29512_15_gram129_run32_eq)

def box29512_15_gram129 : Tree 12 := .close 64 0xb187b18661a5a165a68471846184867287b1b891b1867684b183b891b381b186b183b891b381b1868642b891b186b8916481b18661a5b16561848642b8916481a651b58661a5b165618485a386426481a651534154a0b58661a550a3864254a1a651a340a18471846184a08491836472874286426481b8714280874083408140
private theorem box29512_15_gram129_checked : box29512_15_gram129.checkToFrom row29512Orientation.signs (fun _ => false) box29512_15_gram127_right = true :=
  Tree.checkToFrom_close_eq box29512_15_gram129_run (by decide +kernel)

def box29512_15_gram127 : Tree 12 := .split 11 0x61a5a65161a5a651a184618464727681428087408140 0 8 (193204016330137) box29512_15_gram128 box29512_15_gram129
private theorem box29512_15_gram127_checked : box29512_15_gram127.checkToFrom row29512Orientation.signs (fun _ => false) box29512_15_gram123_right = true :=
  Tree.checkToFrom_split_eq box29512_15_gram127_run box29512_15_gram127_left_eq box29512_15_gram127_right_eq box29512_15_gram128_checked box29512_15_gram129_checked

def box29512_15_gram123 : Tree 12 := .split 11 0x61a5a184a074a1322130a784a2848742428032808140 4 8 (-102929256767537) box29512_15_gram124 box29512_15_gram127
private theorem box29512_15_gram123_checked : box29512_15_gram123.checkToFrom row29512Orientation.signs (fun _ => false) box29512_15_gram122_left = true :=
  Tree.checkToFrom_split_eq box29512_15_gram123_run box29512_15_gram123_left_eq box29512_15_gram123_right_eq box29512_15_gram124_checked box29512_15_gram127_checked

private def box29512_15_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_15_gram122_right.bind (run row29512Orientation.signs 9 0xa041a184a1322130a2848791428032808140))).map Grid.toRows)
private def box29512_15_gram130_run0 : Option (Grid 12) := box29512_15_gram130_run0Rows.map Grid.ofRows
private theorem box29512_15_gram130_run0_eq : (box29512_15_gram122_right.bind (run row29512Orientation.signs 9 0xa041a184a1322130a2848791428032808140)) = box29512_15_gram130_run0 := by decide +kernel

private theorem box29512_15_gram130_run : box29512_15_gram122_right.bind (run row29512Orientation.signs 9 0xa041a184a1322130a2848791428032808140) = box29512_15_gram130_run0 :=
  box29512_15_gram130_run0_eq

private def box29512_15_gram130_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_15_gram130_run0 0 0 4 8 (-102929256767537) false).map Grid.toRows)
private def box29512_15_gram130_left : Option (Grid 12) := box29512_15_gram130_leftRows.map Grid.ofRows
private theorem box29512_15_gram130_left_eq : splitChild? row29512Orientation.signs box29512_15_gram130_run0 0 0 4 8 (-102929256767537) false = box29512_15_gram130_left := by decide +kernel

private def box29512_15_gram130_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_15_gram130_run0 0 0 4 8 (-102929256767537) true).map Grid.toRows)
private def box29512_15_gram130_right : Option (Grid 12) := box29512_15_gram130_rightRows.map Grid.ofRows
private theorem box29512_15_gram130_right_eq : splitChild? row29512Orientation.signs box29512_15_gram130_run0 0 0 4 8 (-102929256767537) true = box29512_15_gram130_right := by decide +kernel

private def box29512_15_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_15_gram130_left.bind (run row29512Orientation.signs 8 0x213032102130321061a5218383408140))).map Grid.toRows)
private def box29512_15_gram131_run0 : Option (Grid 12) := box29512_15_gram131_run0Rows.map Grid.ofRows
private theorem box29512_15_gram131_run0_eq : (box29512_15_gram130_left.bind (run row29512Orientation.signs 8 0x213032102130321061a5218383408140)) = box29512_15_gram131_run0 := by decide +kernel

private theorem box29512_15_gram131_run : box29512_15_gram130_left.bind (run row29512Orientation.signs 8 0x213032102130321061a5218383408140) = box29512_15_gram131_run0 :=
  box29512_15_gram131_run0_eq

private def box29512_15_gram131_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_15_gram131_run0 0 0 0 8 (204200577209671) false).map Grid.toRows)
private def box29512_15_gram131_left : Option (Grid 12) := box29512_15_gram131_leftRows.map Grid.ofRows
private theorem box29512_15_gram131_left_eq : splitChild? row29512Orientation.signs box29512_15_gram131_run0 0 0 0 8 (204200577209671) false = box29512_15_gram131_left := by decide +kernel

private def box29512_15_gram131_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_15_gram131_run0 0 0 0 8 (204200577209671) true).map Grid.toRows)
private def box29512_15_gram131_right : Option (Grid 12) := box29512_15_gram131_rightRows.map Grid.ofRows
private theorem box29512_15_gram131_right_eq : splitChild? row29512Orientation.signs box29512_15_gram131_run0 0 0 0 8 (204200577209671) true = box29512_15_gram131_right := by decide +kernel

private def box29512_15_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_15_gram131_left.bind (run row29512Orientation.signs 32 0x436163b996b7648797b6b37661a5a165a684768461848672978196817681648163818761a6518740714096b763b7648797b6b3a661a5a68476846184ba7370828642978196816481638163b7648761a5a684768486726481a651ba70874073407140648761a5a68476846184b093708286726481a6518740648761a5768461847082a672867276816481a74087407140648761a576846184b0747082a672867276816481a651a7408740714061a561847082a672867276816481a7408740ba8661a5a685a284a1846184a084908370826472874276814280874083408140))).map Grid.toRows)
private def box29512_15_gram132_run0 : Option (Grid 12) := box29512_15_gram132_run0Rows.map Grid.ofRows
private theorem box29512_15_gram132_run0_eq : (box29512_15_gram131_left.bind (run row29512Orientation.signs 32 0x436163b996b7648797b6b37661a5a165a684768461848672978196817681648163818761a6518740714096b763b7648797b6b3a661a5a68476846184ba7370828642978196816481638163b7648761a5a684768486726481a651ba70874073407140648761a5a68476846184b093708286726481a6518740648761a5768461847082a672867276816481a74087407140648761a576846184b0747082a672867276816481a651a7408740714061a561847082a672867276816481a7408740ba8661a5a685a284a1846184a084908370826472874276814280874083408140)) = box29512_15_gram132_run0 := by decide +kernel

private def box29512_15_gram132_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_15_gram132_run0.bind (run row29512Orientation.signs 32 0x436163b996b7648797b6b37661a5a165a684768461848672978196817681648163818761a6518740714096b763b7648797b6b3a661a5a68476846184ba7370828642978196816481638163b7648761a5a684768486726481a651ba70874073407140648761a5a68476846184b093708286726481a6518740648761a5768461847082a672867276816481a74087407140648761a576846184b0747082a672))).map Grid.toRows)
private def box29512_15_gram132_run32 : Option (Grid 12) := box29512_15_gram132_run32Rows.map Grid.ofRows
private theorem box29512_15_gram132_run32_eq : (box29512_15_gram132_run0.bind (run row29512Orientation.signs 32 0x436163b996b7648797b6b37661a5a165a684768461848672978196817681648163818761a6518740714096b763b7648797b6b3a661a5a68476846184ba7370828642978196816481638163b7648761a5a684768486726481a651ba70874073407140648761a5a68476846184b093708286726481a6518740648761a5768461847082a672867276816481a74087407140648761a576846184b0747082a672)) = box29512_15_gram132_run32 := by decide +kernel

private def box29512_15_gram132_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_15_gram132_run32.bind (run row29512Orientation.signs 32 0x436163b996b7648797b6b37661a5a165a684768461848672978196817681648163818761a6518740714096b763b7648797b6b3a661a5a68476846184ba7370828642978196816481638163b7648761a5a684768486726481a651ba708740))).map Grid.toRows)
private def box29512_15_gram132_run64 : Option (Grid 12) := box29512_15_gram132_run64Rows.map Grid.ofRows
private theorem box29512_15_gram132_run64_eq : (box29512_15_gram132_run32.bind (run row29512Orientation.signs 32 0x436163b996b7648797b6b37661a5a165a684768461848672978196817681648163818761a6518740714096b763b7648797b6b3a661a5a68476846184ba7370828642978196816481638163b7648761a5a684768486726481a651ba708740)) = box29512_15_gram132_run64 := by decide +kernel

private def box29512_15_gram132_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_15_gram132_run64.bind (run row29512Orientation.signs 15 0x436163b996b7648797b6b37661a5a165a684768461848672978196817681))).map Grid.toRows)
private def box29512_15_gram132_run96 : Option (Grid 12) := box29512_15_gram132_run96Rows.map Grid.ofRows
private theorem box29512_15_gram132_run96_eq : (box29512_15_gram132_run64.bind (run row29512Orientation.signs 15 0x436163b996b7648797b6b37661a5a165a684768461848672978196817681)) = box29512_15_gram132_run96 := by decide +kernel

private theorem box29512_15_gram132_run : box29512_15_gram131_left.bind (run row29512Orientation.signs 111 0x436163b996b7648797b6b37661a5a165a684768461848672978196817681648163818761a6518740714096b763b7648797b6b3a661a5a68476846184ba7370828642978196816481638163b7648761a5a684768486726481a651ba70874073407140648761a5a68476846184b093708286726481a6518740648761a5768461847082a672867276816481a74087407140648761a576846184b0747082a672867276816481a651a7408740714061a561847082a672867276816481a7408740ba8661a5a685a284a1846184a084908370826472874276814280874083408140) = box29512_15_gram132_run96 :=
  run_from_eq row29512Orientation.signs 32 79 0x436163b996b7648797b6b37661a5a165a684768461848672978196817681648163818761a6518740714096b763b7648797b6b3a661a5a68476846184ba7370828642978196816481638163b7648761a5a684768486726481a651ba70874073407140648761a5a68476846184b093708286726481a6518740648761a5768461847082a672867276816481a74087407140648761a576846184b0747082a672867276816481a651a7408740714061a561847082a672867276816481a7408740ba8661a5a685a284a1846184a084908370826472874276814280874083408140 box29512_15_gram132_run0_eq (run_from_eq row29512Orientation.signs 32 47 0x436163b996b7648797b6b37661a5a165a684768461848672978196817681648163818761a6518740714096b763b7648797b6b3a661a5a68476846184ba7370828642978196816481638163b7648761a5a684768486726481a651ba70874073407140648761a5a68476846184b093708286726481a6518740648761a5768461847082a672867276816481a74087407140648761a576846184b0747082a672 box29512_15_gram132_run32_eq (run_from_eq row29512Orientation.signs 32 15 0x436163b996b7648797b6b37661a5a165a684768461848672978196817681648163818761a6518740714096b763b7648797b6b3a661a5a68476846184ba7370828642978196816481638163b7648761a5a684768486726481a651ba708740 box29512_15_gram132_run64_eq (box29512_15_gram132_run96_eq)))

def box29512_15_gram132 : Tree 12 := .close 111 0x436163b996b7648797b6b37661a5a165a684768461848672978196817681648163818761a6518740714096b763b7648797b6b3a661a5a68476846184ba7370828642978196816481638163b7648761a5a684768486726481a651ba70874073407140648761a5a68476846184b093708286726481a6518740648761a5768461847082a672867276816481a74087407140648761a576846184b0747082a672867276816481a651a7408740714061a561847082a672867276816481a7408740ba8661a5a685a284a1846184a084908370826472874276814280874083408140
private theorem box29512_15_gram132_checked : box29512_15_gram132.checkToFrom row29512Orientation.signs (fun _ => false) box29512_15_gram131_left = true :=
  Tree.checkToFrom_close_eq box29512_15_gram132_run (by decide +kernel)

private def box29512_15_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_15_gram131_right.bind (run row29512Orientation.signs 32 0xa165a68486726172768164818721714021303210648761a57082a67286726172768164818721714021303210a784a284a184708242318721a74071408130213061a5a685a184a084218370828721428032808740834081408320))).map Grid.toRows)
private def box29512_15_gram133_run0 : Option (Grid 12) := box29512_15_gram133_run0Rows.map Grid.ofRows
private theorem box29512_15_gram133_run0_eq : (box29512_15_gram131_right.bind (run row29512Orientation.signs 32 0xa165a68486726172768164818721714021303210648761a57082a67286726172768164818721714021303210a784a284a184708242318721a74071408130213061a5a685a184a084218370828721428032808740834081408320)) = box29512_15_gram133_run0 := by decide +kernel

private def box29512_15_gram133_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_15_gram133_run0.bind (run row29512Orientation.signs 13 0xa165a68486726172768164818721714021303210648761a57082))).map Grid.toRows)
private def box29512_15_gram133_run32 : Option (Grid 12) := box29512_15_gram133_run32Rows.map Grid.ofRows
private theorem box29512_15_gram133_run32_eq : (box29512_15_gram133_run0.bind (run row29512Orientation.signs 13 0xa165a68486726172768164818721714021303210648761a57082)) = box29512_15_gram133_run32 := by decide +kernel

private theorem box29512_15_gram133_run : box29512_15_gram131_right.bind (run row29512Orientation.signs 45 0xa165a68486726172768164818721714021303210648761a57082a67286726172768164818721714021303210a784a284a184708242318721a74071408130213061a5a685a184a084218370828721428032808740834081408320) = box29512_15_gram133_run32 :=
  run_from_eq row29512Orientation.signs 32 13 0xa165a68486726172768164818721714021303210648761a57082a67286726172768164818721714021303210a784a284a184708242318721a74071408130213061a5a685a184a084218370828721428032808740834081408320 box29512_15_gram133_run0_eq (box29512_15_gram133_run32_eq)

def box29512_15_gram133 : Tree 12 := .close 45 0xa165a68486726172768164818721714021303210648761a57082a67286726172768164818721714021303210a784a284a184708242318721a74071408130213061a5a685a184a084218370828721428032808740834081408320
private theorem box29512_15_gram133_checked : box29512_15_gram133.checkToFrom row29512Orientation.signs (fun _ => false) box29512_15_gram131_right = true :=
  Tree.checkToFrom_close_eq box29512_15_gram133_run (by decide +kernel)

def box29512_15_gram131 : Tree 12 := .split 8 0x213032102130321061a5218383408140 0 8 (204200577209671) box29512_15_gram132 box29512_15_gram133
private theorem box29512_15_gram131_checked : box29512_15_gram131.checkToFrom row29512Orientation.signs (fun _ => false) box29512_15_gram130_left = true :=
  Tree.checkToFrom_split_eq box29512_15_gram131_run box29512_15_gram131_left_eq box29512_15_gram131_right_eq box29512_15_gram132_checked box29512_15_gram133_checked

private def box29512_15_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_15_gram130_right.bind (run row29512Orientation.signs 1 0x61a5))).map Grid.toRows)
private def box29512_15_gram134_run0 : Option (Grid 12) := box29512_15_gram134_run0Rows.map Grid.ofRows
private theorem box29512_15_gram134_run0_eq : (box29512_15_gram130_right.bind (run row29512Orientation.signs 1 0x61a5)) = box29512_15_gram134_run0 := by decide +kernel

private theorem box29512_15_gram134_run : box29512_15_gram130_right.bind (run row29512Orientation.signs 1 0x61a5) = box29512_15_gram134_run0 :=
  box29512_15_gram134_run0_eq

private def box29512_15_gram134_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_15_gram134_run0 0 0 0 8 (204200577209671) false).map Grid.toRows)
private def box29512_15_gram134_left : Option (Grid 12) := box29512_15_gram134_leftRows.map Grid.ofRows
private theorem box29512_15_gram134_left_eq : splitChild? row29512Orientation.signs box29512_15_gram134_run0 0 0 0 8 (204200577209671) false = box29512_15_gram134_left := by decide +kernel

private def box29512_15_gram134_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_15_gram134_run0 0 0 0 8 (204200577209671) true).map Grid.toRows)
private def box29512_15_gram134_right : Option (Grid 12) := box29512_15_gram134_rightRows.map Grid.ofRows
private theorem box29512_15_gram134_right_eq : splitChild? row29512Orientation.signs box29512_15_gram134_run0 0 0 0 8 (204200577209671) true = box29512_15_gram134_right := by decide +kernel

private def box29512_15_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_15_gram134_left.bind (run row29512Orientation.signs 15 0x61a586426481a65161a561846481a6516184a18464727681428087408140))).map Grid.toRows)
private def box29512_15_gram135_run0 : Option (Grid 12) := box29512_15_gram135_run0Rows.map Grid.ofRows
private theorem box29512_15_gram135_run0_eq : (box29512_15_gram134_left.bind (run row29512Orientation.signs 15 0x61a586426481a65161a561846481a6516184a18464727681428087408140)) = box29512_15_gram135_run0 := by decide +kernel

private theorem box29512_15_gram135_run : box29512_15_gram134_left.bind (run row29512Orientation.signs 15 0x61a586426481a65161a561846481a6516184a18464727681428087408140) = box29512_15_gram135_run0 :=
  box29512_15_gram135_run0_eq

private def box29512_15_gram135_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_15_gram135_run0 0 0 4 8 (-100119530428540) false).map Grid.toRows)
private def box29512_15_gram135_left : Option (Grid 12) := box29512_15_gram135_leftRows.map Grid.ofRows
private theorem box29512_15_gram135_left_eq : splitChild? row29512Orientation.signs box29512_15_gram135_run0 0 0 4 8 (-100119530428540) false = box29512_15_gram135_left := by decide +kernel

private def box29512_15_gram135_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_15_gram135_run0 0 0 4 8 (-100119530428540) true).map Grid.toRows)
private def box29512_15_gram135_right : Option (Grid 12) := box29512_15_gram135_rightRows.map Grid.ofRows
private theorem box29512_15_gram135_right_eq : splitChild? row29512Orientation.signs box29512_15_gram135_run0 0 0 4 8 (-100119530428540) true = box29512_15_gram135_right := by decide +kernel

private def box29512_15_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_15_gram135_left.bind (run row29512Orientation.signs 21 0x7041718661a5a684864276816481a6518740714061a5a684a18470826472874286426481428087408140))).map Grid.toRows)
private def box29512_15_gram136_run0 : Option (Grid 12) := box29512_15_gram136_run0Rows.map Grid.ofRows
private theorem box29512_15_gram136_run0_eq : (box29512_15_gram135_left.bind (run row29512Orientation.signs 21 0x7041718661a5a684864276816481a6518740714061a5a684a18470826472874286426481428087408140)) = box29512_15_gram136_run0 := by decide +kernel

private theorem box29512_15_gram136_run : box29512_15_gram135_left.bind (run row29512Orientation.signs 21 0x7041718661a5a684864276816481a6518740714061a5a684a18470826472874286426481428087408140) = box29512_15_gram136_run0 :=
  box29512_15_gram136_run0_eq

def box29512_15_gram136 : Tree 12 := .close 21 0x7041718661a5a684864276816481a6518740714061a5a684a18470826472874286426481428087408140
private theorem box29512_15_gram136_checked : box29512_15_gram136.checkToFrom row29512Orientation.signs (fun _ => false) box29512_15_gram135_left = true :=
  Tree.checkToFrom_close_eq box29512_15_gram136_run (by decide +kernel)

private def box29512_15_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_15_gram135_right.bind (run row29512Orientation.signs 16 0xa165a68461848642648161a5a6726487a7847684a28487428642648142808140))).map Grid.toRows)
private def box29512_15_gram137_run0 : Option (Grid 12) := box29512_15_gram137_run0Rows.map Grid.ofRows
private theorem box29512_15_gram137_run0_eq : (box29512_15_gram135_right.bind (run row29512Orientation.signs 16 0xa165a68461848642648161a5a6726487a7847684a28487428642648142808140)) = box29512_15_gram137_run0 := by decide +kernel

private theorem box29512_15_gram137_run : box29512_15_gram135_right.bind (run row29512Orientation.signs 16 0xa165a68461848642648161a5a6726487a7847684a28487428642648142808140) = box29512_15_gram137_run0 :=
  box29512_15_gram137_run0_eq

def box29512_15_gram137 : Tree 12 := .close 16 0xa165a68461848642648161a5a6726487a7847684a28487428642648142808140
private theorem box29512_15_gram137_checked : box29512_15_gram137.checkToFrom row29512Orientation.signs (fun _ => false) box29512_15_gram135_right = true :=
  Tree.checkToFrom_close_eq box29512_15_gram137_run (by decide +kernel)

def box29512_15_gram135 : Tree 12 := .split 15 0x61a586426481a65161a561846481a6516184a18464727681428087408140 4 8 (-100119530428540) box29512_15_gram136 box29512_15_gram137
private theorem box29512_15_gram135_checked : box29512_15_gram135.checkToFrom row29512Orientation.signs (fun _ => false) box29512_15_gram134_left = true :=
  Tree.checkToFrom_split_eq box29512_15_gram135_run box29512_15_gram135_left_eq box29512_15_gram135_right_eq box29512_15_gram136_checked box29512_15_gram137_checked

private def box29512_15_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_15_gram134_right.bind (run row29512Orientation.signs 22 0x708286728721714064877082768187217140213061a5a685a184218370828742428032808740834081408320))).map Grid.toRows)
private def box29512_15_gram138_run0 : Option (Grid 12) := box29512_15_gram138_run0Rows.map Grid.ofRows
private theorem box29512_15_gram138_run0_eq : (box29512_15_gram134_right.bind (run row29512Orientation.signs 22 0x708286728721714064877082768187217140213061a5a685a184218370828742428032808740834081408320)) = box29512_15_gram138_run0 := by decide +kernel

private theorem box29512_15_gram138_run : box29512_15_gram134_right.bind (run row29512Orientation.signs 22 0x708286728721714064877082768187217140213061a5a685a184218370828742428032808740834081408320) = box29512_15_gram138_run0 :=
  box29512_15_gram138_run0_eq

private def box29512_15_gram138_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_15_gram138_run0 0 0 4 8 (-100119530428540) false).map Grid.toRows)
private def box29512_15_gram138_left : Option (Grid 12) := box29512_15_gram138_leftRows.map Grid.ofRows
private theorem box29512_15_gram138_left_eq : splitChild? row29512Orientation.signs box29512_15_gram138_run0 0 0 4 8 (-100119530428540) false = box29512_15_gram138_left := by decide +kernel

private def box29512_15_gram138_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_15_gram138_run0 0 0 4 8 (-100119530428540) true).map Grid.toRows)
private def box29512_15_gram138_right : Option (Grid 12) := box29512_15_gram138_rightRows.map Grid.ofRows
private theorem box29512_15_gram138_right_eq : splitChild? row29512Orientation.signs box29512_15_gram138_run0 0 0 4 8 (-100119530428540) true = box29512_15_gram138_right := by decide +kernel

private def box29512_15_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_15_gram138_left.bind (run row29512Orientation.signs 32 0xa165a68461848674648186718721714021303210648761a57082a672867261728721a740714021303210a284a184a08421837082648187214280874083408140))).map Grid.toRows)
private def box29512_15_gram139_run0 : Option (Grid 12) := box29512_15_gram139_run0Rows.map Grid.ofRows
private theorem box29512_15_gram139_run0_eq : (box29512_15_gram138_left.bind (run row29512Orientation.signs 32 0xa165a68461848674648186718721714021303210648761a57082a672867261728721a740714021303210a284a184a08421837082648187214280874083408140)) = box29512_15_gram139_run0 := by decide +kernel

private theorem box29512_15_gram139_run : box29512_15_gram138_left.bind (run row29512Orientation.signs 32 0xa165a68461848674648186718721714021303210648761a57082a672867261728721a740714021303210a284a184a08421837082648187214280874083408140) = box29512_15_gram139_run0 :=
  box29512_15_gram139_run0_eq

def box29512_15_gram139 : Tree 12 := .close 32 0xa165a68461848674648186718721714021303210648761a57082a672867261728721a740714021303210a284a184a08421837082648187214280874083408140
private theorem box29512_15_gram139_checked : box29512_15_gram139.checkToFrom row29512Orientation.signs (fun _ => false) box29512_15_gram138_left = true :=
  Tree.checkToFrom_close_eq box29512_15_gram139_run (by decide +kernel)

private def box29512_15_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_15_gram138_right.bind (run row29512Orientation.signs 32 0x607470826481867187616041718661a5a684768461846084864264817140648761a5768461847082a6728672a74087407684a284a184a084708264726481428087408140))).map Grid.toRows)
private def box29512_15_gram140_run0 : Option (Grid 12) := box29512_15_gram140_run0Rows.map Grid.ofRows
private theorem box29512_15_gram140_run0_eq : (box29512_15_gram138_right.bind (run row29512Orientation.signs 32 0x607470826481867187616041718661a5a684768461846084864264817140648761a5768461847082a6728672a74087407684a284a184a084708264726481428087408140)) = box29512_15_gram140_run0 := by decide +kernel

private def box29512_15_gram140_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_15_gram140_run0.bind (run row29512Orientation.signs 2 0x60747082))).map Grid.toRows)
private def box29512_15_gram140_run32 : Option (Grid 12) := box29512_15_gram140_run32Rows.map Grid.ofRows
private theorem box29512_15_gram140_run32_eq : (box29512_15_gram140_run0.bind (run row29512Orientation.signs 2 0x60747082)) = box29512_15_gram140_run32 := by decide +kernel

private theorem box29512_15_gram140_run : box29512_15_gram138_right.bind (run row29512Orientation.signs 34 0x607470826481867187616041718661a5a684768461846084864264817140648761a5768461847082a6728672a74087407684a284a184a084708264726481428087408140) = box29512_15_gram140_run32 :=
  run_from_eq row29512Orientation.signs 32 2 0x607470826481867187616041718661a5a684768461846084864264817140648761a5768461847082a6728672a74087407684a284a184a084708264726481428087408140 box29512_15_gram140_run0_eq (box29512_15_gram140_run32_eq)

def box29512_15_gram140 : Tree 12 := .close 34 0x607470826481867187616041718661a5a684768461846084864264817140648761a5768461847082a6728672a74087407684a284a184a084708264726481428087408140
private theorem box29512_15_gram140_checked : box29512_15_gram140.checkToFrom row29512Orientation.signs (fun _ => false) box29512_15_gram138_right = true :=
  Tree.checkToFrom_close_eq box29512_15_gram140_run (by decide +kernel)

def box29512_15_gram138 : Tree 12 := .split 22 0x708286728721714064877082768187217140213061a5a685a184218370828742428032808740834081408320 4 8 (-100119530428540) box29512_15_gram139 box29512_15_gram140
private theorem box29512_15_gram138_checked : box29512_15_gram138.checkToFrom row29512Orientation.signs (fun _ => false) box29512_15_gram134_right = true :=
  Tree.checkToFrom_split_eq box29512_15_gram138_run box29512_15_gram138_left_eq box29512_15_gram138_right_eq box29512_15_gram139_checked box29512_15_gram140_checked

def box29512_15_gram134 : Tree 12 := .split 1 0x61a5 0 8 (204200577209671) box29512_15_gram135 box29512_15_gram138
private theorem box29512_15_gram134_checked : box29512_15_gram134.checkToFrom row29512Orientation.signs (fun _ => false) box29512_15_gram130_right = true :=
  Tree.checkToFrom_split_eq box29512_15_gram134_run box29512_15_gram134_left_eq box29512_15_gram134_right_eq box29512_15_gram135_checked box29512_15_gram138_checked

def box29512_15_gram130 : Tree 12 := .split 9 0xa041a184a1322130a2848791428032808140 4 8 (-102929256767537) box29512_15_gram131 box29512_15_gram134
private theorem box29512_15_gram130_checked : box29512_15_gram130.checkToFrom row29512Orientation.signs (fun _ => false) box29512_15_gram122_right = true :=
  Tree.checkToFrom_split_eq box29512_15_gram130_run box29512_15_gram130_left_eq box29512_15_gram130_right_eq box29512_15_gram131_checked box29512_15_gram134_checked

def box29512_15_gram122 : Tree 12 := .split 0 0x0 0 8 (198702296769904) box29512_15_gram123 box29512_15_gram130
private theorem box29512_15_gram122_checked : box29512_15_gram122.checkToFrom row29512Orientation.signs (fun _ => false) box29512_15_gram108_right = true :=
  Tree.checkToFrom_split_eq box29512_15_gram122_run box29512_15_gram122_left_eq box29512_15_gram122_right_eq box29512_15_gram123_checked box29512_15_gram130_checked

def box29512_15_gram108 : Tree 12 := .split 3 0x813083408320 4 8 (-108548709445532) box29512_15_gram109 box29512_15_gram122
theorem box29512_15_gram108_checked : box29512_15_gram108.checkToFrom row29512Orientation.signs (fun _ => false) box29512_15_gram76_right = true :=
  Tree.checkToFrom_split_eq box29512_15_gram108_run box29512_15_gram108_left_eq box29512_15_gram108_right_eq box29512_15_gram109_checked box29512_15_gram122_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
