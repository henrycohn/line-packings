module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Data

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 17503 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box17503_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row17503Pattern row17503Cuts (195937194194333, 196367059260328)))).map Grid.toRows)
def box17503_4_start : Option (Grid 11) := box17503_4_startRows.map Grid.ofRows
theorem box17503_4_start_eq : (some (angleStart row17503Pattern row17503Cuts (195937194194333, 196367059260328))) = box17503_4_start := by decide +kernel

def box17503_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_start.bind (run row17503Orientation.signs 8 0x612021303210213032102130321021303210213032102130321040312130))).map Grid.toRows)
def box17503_4_gram0_run0 : Option (Grid 11) := box17503_4_gram0_run0Rows.map Grid.ofRows
theorem box17503_4_gram0_run0_eq : (box17503_4_start.bind (run row17503Orientation.signs 8 0x612021303210213032102130321021303210213032102130321040312130)) = box17503_4_gram0_run0 := by decide +kernel

def box17503_4_gram0_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram0_run0.bind (run row17503Orientation.signs 7 0x6120213032102130321021303210))).map Grid.toRows)
def box17503_4_gram0_run8 : Option (Grid 11) := box17503_4_gram0_run8Rows.map Grid.ofRows
theorem box17503_4_gram0_run8_eq : (box17503_4_gram0_run0.bind (run row17503Orientation.signs 7 0x6120213032102130321021303210)) = box17503_4_gram0_run8 := by decide +kernel

theorem box17503_4_gram0_run : box17503_4_start.bind (run row17503Orientation.signs 15 0x612021303210213032102130321021303210213032102130321040312130) = box17503_4_gram0_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x612021303210213032102130321021303210213032102130321040312130 box17503_4_gram0_run0_eq (box17503_4_gram0_run8_eq)

def box17503_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram0_run8 0 0 1 10 (93839636603959) false).map Grid.toRows)
def box17503_4_gram0_left : Option (Grid 11) := box17503_4_gram0_leftRows.map Grid.ofRows
theorem box17503_4_gram0_left_eq : splitChild? row17503Orientation.signs box17503_4_gram0_run8 0 0 1 10 (93839636603959) false = box17503_4_gram0_left := by decide +kernel

def box17503_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram0_run8 0 0 1 10 (93839636603959) true).map Grid.toRows)
def box17503_4_gram0_right : Option (Grid 11) := box17503_4_gram0_rightRows.map Grid.ofRows
theorem box17503_4_gram0_right_eq : splitChild? row17503Orientation.signs box17503_4_gram0_run8 0 0 1 10 (93839636603959) true = box17503_4_gram0_right := by decide +kernel

theorem box17503_4_gram1_run : box17503_4_gram0_left.bind (run row17503Orientation.signs 0 0x0) = box17503_4_gram0_left :=
  run_from_zero row17503Orientation.signs 0 box17503_4_gram0_left

def box17503_4_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram0_left 0 0 8 10 (-93839636603959) false).map Grid.toRows)
def box17503_4_gram1_left : Option (Grid 11) := box17503_4_gram1_leftRows.map Grid.ofRows
theorem box17503_4_gram1_left_eq : splitChild? row17503Orientation.signs box17503_4_gram0_left 0 0 8 10 (-93839636603959) false = box17503_4_gram1_left := by decide +kernel

def box17503_4_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram0_left 0 0 8 10 (-93839636603959) true).map Grid.toRows)
def box17503_4_gram1_right : Option (Grid 11) := box17503_4_gram1_rightRows.map Grid.ofRows
theorem box17503_4_gram1_right_eq : splitChild? row17503Orientation.signs box17503_4_gram0_left 0 0 8 10 (-93839636603959) true = box17503_4_gram1_right := by decide +kernel

theorem box17503_4_gram2_run : box17503_4_gram1_left.bind (run row17503Orientation.signs 0 0x0) = box17503_4_gram1_left :=
  run_from_zero row17503Orientation.signs 0 box17503_4_gram1_left

def box17503_4_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram1_left 0 0 1 8 (97124048803928) false).map Grid.toRows)
def box17503_4_gram2_left : Option (Grid 11) := box17503_4_gram2_leftRows.map Grid.ofRows
theorem box17503_4_gram2_left_eq : splitChild? row17503Orientation.signs box17503_4_gram1_left 0 0 1 8 (97124048803928) false = box17503_4_gram2_left := by decide +kernel

def box17503_4_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram1_left 0 0 1 8 (97124048803928) true).map Grid.toRows)
def box17503_4_gram2_right : Option (Grid 11) := box17503_4_gram2_rightRows.map Grid.ofRows
theorem box17503_4_gram2_right_eq : splitChild? row17503Orientation.signs box17503_4_gram1_left 0 0 1 8 (97124048803928) true = box17503_4_gram2_right := by decide +kernel

theorem box17503_4_gram24_run : box17503_4_gram2_right.bind (run row17503Orientation.signs 0 0x0) = box17503_4_gram2_right :=
  run_from_zero row17503Orientation.signs 0 box17503_4_gram2_right

def box17503_4_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram2_right 0 0 1 10 (42575925275774) false).map Grid.toRows)
def box17503_4_gram24_left : Option (Grid 11) := box17503_4_gram24_leftRows.map Grid.ofRows
theorem box17503_4_gram24_left_eq : splitChild? row17503Orientation.signs box17503_4_gram2_right 0 0 1 10 (42575925275774) false = box17503_4_gram24_left := by decide +kernel

def box17503_4_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram2_right 0 0 1 10 (42575925275774) true).map Grid.toRows)
def box17503_4_gram24_right : Option (Grid 11) := box17503_4_gram24_rightRows.map Grid.ofRows
theorem box17503_4_gram24_right_eq : splitChild? row17503Orientation.signs box17503_4_gram2_right 0 0 1 10 (42575925275774) true = box17503_4_gram24_right := by decide +kernel

def box17503_4_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram24_left.bind (run row17503Orientation.signs 1 0xa371))).map Grid.toRows)
def box17503_4_gram25_run0 : Option (Grid 11) := box17503_4_gram25_run0Rows.map Grid.ofRows
theorem box17503_4_gram25_run0_eq : (box17503_4_gram24_left.bind (run row17503Orientation.signs 1 0xa371)) = box17503_4_gram25_run0 := by decide +kernel

theorem box17503_4_gram25_run : box17503_4_gram24_left.bind (run row17503Orientation.signs 1 0xa371) = box17503_4_gram25_run0 :=
  box17503_4_gram25_run0_eq

def box17503_4_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram25_run0 0 0 8 10 (-145103347932144) false).map Grid.toRows)
def box17503_4_gram25_left : Option (Grid 11) := box17503_4_gram25_leftRows.map Grid.ofRows
theorem box17503_4_gram25_left_eq : splitChild? row17503Orientation.signs box17503_4_gram25_run0 0 0 8 10 (-145103347932144) false = box17503_4_gram25_left := by decide +kernel

def box17503_4_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram25_run0 0 0 8 10 (-145103347932144) true).map Grid.toRows)
def box17503_4_gram25_right : Option (Grid 11) := box17503_4_gram25_rightRows.map Grid.ofRows
theorem box17503_4_gram25_right_eq : splitChild? row17503Orientation.signs box17503_4_gram25_run0 0 0 8 10 (-145103347932144) true = box17503_4_gram25_right := by decide +kernel

theorem box17503_4_gram80_run : box17503_4_gram24_right.bind (run row17503Orientation.signs 0 0x0) = box17503_4_gram24_right :=
  run_from_zero row17503Orientation.signs 0 box17503_4_gram24_right

def box17503_4_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram24_right 0 0 8 10 (-145103347932144) false).map Grid.toRows)
def box17503_4_gram80_left : Option (Grid 11) := box17503_4_gram80_leftRows.map Grid.ofRows
theorem box17503_4_gram80_left_eq : splitChild? row17503Orientation.signs box17503_4_gram24_right 0 0 8 10 (-145103347932144) false = box17503_4_gram80_left := by decide +kernel

def box17503_4_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram24_right 0 0 8 10 (-145103347932144) true).map Grid.toRows)
def box17503_4_gram80_right : Option (Grid 11) := box17503_4_gram80_rightRows.map Grid.ofRows
theorem box17503_4_gram80_right_eq : splitChild? row17503Orientation.signs box17503_4_gram24_right 0 0 8 10 (-145103347932144) true = box17503_4_gram80_right := by decide +kernel

def box17503_4_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram80_left.bind (run row17503Orientation.signs 8 0xa28582a5a28582a5a28582a5a28582a5a285))).map Grid.toRows)
def box17503_4_gram81_run0 : Option (Grid 11) := box17503_4_gram81_run0Rows.map Grid.ofRows
theorem box17503_4_gram81_run0_eq : (box17503_4_gram80_left.bind (run row17503Orientation.signs 8 0xa28582a5a28582a5a28582a5a28582a5a285)) = box17503_4_gram81_run0 := by decide +kernel

def box17503_4_gram81_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram81_run0.bind (run row17503Orientation.signs 1 0xa285))).map Grid.toRows)
def box17503_4_gram81_run8 : Option (Grid 11) := box17503_4_gram81_run8Rows.map Grid.ofRows
theorem box17503_4_gram81_run8_eq : (box17503_4_gram81_run0.bind (run row17503Orientation.signs 1 0xa285)) = box17503_4_gram81_run8 := by decide +kernel

theorem box17503_4_gram81_run : box17503_4_gram80_left.bind (run row17503Orientation.signs 9 0xa28582a5a28582a5a28582a5a28582a5a285) = box17503_4_gram81_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0xa28582a5a28582a5a28582a5a28582a5a285 box17503_4_gram81_run0_eq (box17503_4_gram81_run8_eq)

def box17503_4_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram81_run8 0 0 1 8 (146745554032128) false).map Grid.toRows)
def box17503_4_gram81_left : Option (Grid 11) := box17503_4_gram81_leftRows.map Grid.ofRows
theorem box17503_4_gram81_left_eq : splitChild? row17503Orientation.signs box17503_4_gram81_run8 0 0 1 8 (146745554032128) false = box17503_4_gram81_left := by decide +kernel

def box17503_4_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram81_run8 0 0 1 8 (146745554032128) true).map Grid.toRows)
def box17503_4_gram81_right : Option (Grid 11) := box17503_4_gram81_rightRows.map Grid.ofRows
theorem box17503_4_gram81_right_eq : splitChild? row17503Orientation.signs box17503_4_gram81_run8 0 0 1 8 (146745554032128) true = box17503_4_gram81_right := by decide +kernel

theorem box17503_4_gram156_run : box17503_4_gram80_right.bind (run row17503Orientation.signs 0 0x0) = box17503_4_gram80_right :=
  run_from_zero row17503Orientation.signs 0 box17503_4_gram80_right

def box17503_4_gram156_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram80_right 0 0 1 8 (146745554032128) false).map Grid.toRows)
def box17503_4_gram156_left : Option (Grid 11) := box17503_4_gram156_leftRows.map Grid.ofRows
theorem box17503_4_gram156_left_eq : splitChild? row17503Orientation.signs box17503_4_gram80_right 0 0 1 8 (146745554032128) false = box17503_4_gram156_left := by decide +kernel

def box17503_4_gram156_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram80_right 0 0 1 8 (146745554032128) true).map Grid.toRows)
def box17503_4_gram156_right : Option (Grid 11) := box17503_4_gram156_rightRows.map Grid.ofRows
theorem box17503_4_gram156_right_eq : splitChild? row17503Orientation.signs box17503_4_gram80_right 0 0 1 8 (146745554032128) true = box17503_4_gram156_right := by decide +kernel

def box17503_4_gram176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram156_right.bind (run row17503Orientation.signs 1 0x8431))).map Grid.toRows)
def box17503_4_gram176_run0 : Option (Grid 11) := box17503_4_gram176_run0Rows.map Grid.ofRows
theorem box17503_4_gram176_run0_eq : (box17503_4_gram156_right.bind (run row17503Orientation.signs 1 0x8431)) = box17503_4_gram176_run0 := by decide +kernel

theorem box17503_4_gram176_run : box17503_4_gram156_right.bind (run row17503Orientation.signs 1 0x8431) = box17503_4_gram176_run0 :=
  box17503_4_gram176_run0_eq

def box17503_4_gram176_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram176_run0 0 0 1 10 (68207780939866) false).map Grid.toRows)
def box17503_4_gram176_left : Option (Grid 11) := box17503_4_gram176_leftRows.map Grid.ofRows
theorem box17503_4_gram176_left_eq : splitChild? row17503Orientation.signs box17503_4_gram176_run0 0 0 1 10 (68207780939866) false = box17503_4_gram176_left := by decide +kernel

def box17503_4_gram176_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram176_run0 0 0 1 10 (68207780939866) true).map Grid.toRows)
def box17503_4_gram176_right : Option (Grid 11) := box17503_4_gram176_rightRows.map Grid.ofRows
theorem box17503_4_gram176_right_eq : splitChild? row17503Orientation.signs box17503_4_gram176_run0 0 0 1 10 (68207780939866) true = box17503_4_gram176_right := by decide +kernel

def box17503_4_gram206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram176_right.bind (run row17503Orientation.signs 1 0x51a4))).map Grid.toRows)
def box17503_4_gram206_run0 : Option (Grid 11) := box17503_4_gram206_run0Rows.map Grid.ofRows
theorem box17503_4_gram206_run0_eq : (box17503_4_gram176_right.bind (run row17503Orientation.signs 1 0x51a4)) = box17503_4_gram206_run0 := by decide +kernel

theorem box17503_4_gram206_run : box17503_4_gram176_right.bind (run row17503Orientation.signs 1 0x51a4) = box17503_4_gram206_run0 :=
  box17503_4_gram206_run0_eq

def box17503_4_gram206_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram206_run0 0 0 8 10 (-119471492268052) false).map Grid.toRows)
def box17503_4_gram206_left : Option (Grid 11) := box17503_4_gram206_leftRows.map Grid.ofRows
theorem box17503_4_gram206_left_eq : splitChild? row17503Orientation.signs box17503_4_gram206_run0 0 0 8 10 (-119471492268052) false = box17503_4_gram206_left := by decide +kernel

def box17503_4_gram206_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram206_run0 0 0 8 10 (-119471492268052) true).map Grid.toRows)
def box17503_4_gram206_right : Option (Grid 11) := box17503_4_gram206_rightRows.map Grid.ofRows
theorem box17503_4_gram206_right_eq : splitChild? row17503Orientation.signs box17503_4_gram206_run0 0 0 8 10 (-119471492268052) true = box17503_4_gram206_right := by decide +kernel

def box17503_4_gram310_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram0_right.bind (run row17503Orientation.signs 3 0x91a451a4a041))).map Grid.toRows)
def box17503_4_gram310_run0 : Option (Grid 11) := box17503_4_gram310_run0Rows.map Grid.ofRows
theorem box17503_4_gram310_run0_eq : (box17503_4_gram0_right.bind (run row17503Orientation.signs 3 0x91a451a4a041)) = box17503_4_gram310_run0 := by decide +kernel

theorem box17503_4_gram310_run : box17503_4_gram0_right.bind (run row17503Orientation.signs 3 0x91a451a4a041) = box17503_4_gram310_run0 :=
  box17503_4_gram310_run0_eq

def box17503_4_gram310_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram310_run0 0 0 8 10 (-93839636603959) false).map Grid.toRows)
def box17503_4_gram310_left : Option (Grid 11) := box17503_4_gram310_leftRows.map Grid.ofRows
theorem box17503_4_gram310_left_eq : splitChild? row17503Orientation.signs box17503_4_gram310_run0 0 0 8 10 (-93839636603959) false = box17503_4_gram310_left := by decide +kernel

def box17503_4_gram310_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram310_run0 0 0 8 10 (-93839636603959) true).map Grid.toRows)
def box17503_4_gram310_right : Option (Grid 11) := box17503_4_gram310_rightRows.map Grid.ofRows
theorem box17503_4_gram310_right_eq : splitChild? row17503Orientation.signs box17503_4_gram310_run0 0 0 8 10 (-93839636603959) true = box17503_4_gram310_right := by decide +kernel

def box17503_4_gram311_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram310_left.bind (run row17503Orientation.signs 2 0x82a5a285))).map Grid.toRows)
def box17503_4_gram311_run0 : Option (Grid 11) := box17503_4_gram311_run0Rows.map Grid.ofRows
theorem box17503_4_gram311_run0_eq : (box17503_4_gram310_left.bind (run row17503Orientation.signs 2 0x82a5a285)) = box17503_4_gram311_run0 := by decide +kernel

theorem box17503_4_gram311_run : box17503_4_gram310_left.bind (run row17503Orientation.signs 2 0x82a5a285) = box17503_4_gram311_run0 :=
  box17503_4_gram311_run0_eq

def box17503_4_gram311_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram311_run0 0 0 1 8 (97124048803928) false).map Grid.toRows)
def box17503_4_gram311_left : Option (Grid 11) := box17503_4_gram311_leftRows.map Grid.ofRows
theorem box17503_4_gram311_left_eq : splitChild? row17503Orientation.signs box17503_4_gram311_run0 0 0 1 8 (97124048803928) false = box17503_4_gram311_left := by decide +kernel

def box17503_4_gram311_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram311_run0 0 0 1 8 (97124048803928) true).map Grid.toRows)
def box17503_4_gram311_right : Option (Grid 11) := box17503_4_gram311_rightRows.map Grid.ofRows
theorem box17503_4_gram311_right_eq : splitChild? row17503Orientation.signs box17503_4_gram311_run0 0 0 1 8 (97124048803928) true = box17503_4_gram311_right := by decide +kernel

def box17503_4_gram312_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram311_left.bind (run row17503Orientation.signs 1 0x8731))).map Grid.toRows)
def box17503_4_gram312_run0 : Option (Grid 11) := box17503_4_gram312_run0Rows.map Grid.ofRows
theorem box17503_4_gram312_run0_eq : (box17503_4_gram311_left.bind (run row17503Orientation.signs 1 0x8731)) = box17503_4_gram312_run0 := by decide +kernel

theorem box17503_4_gram312_run : box17503_4_gram311_left.bind (run row17503Orientation.signs 1 0x8731) = box17503_4_gram312_run0 :=
  box17503_4_gram312_run0_eq

def box17503_4_gram312_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram312_run0 0 0 1 10 (145103347932143) false).map Grid.toRows)
def box17503_4_gram312_left : Option (Grid 11) := box17503_4_gram312_leftRows.map Grid.ofRows
theorem box17503_4_gram312_left_eq : splitChild? row17503Orientation.signs box17503_4_gram312_run0 0 0 1 10 (145103347932143) false = box17503_4_gram312_left := by decide +kernel

def box17503_4_gram312_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram312_run0 0 0 1 10 (145103347932143) true).map Grid.toRows)
def box17503_4_gram312_right : Option (Grid 11) := box17503_4_gram312_rightRows.map Grid.ofRows
theorem box17503_4_gram312_right_eq : splitChild? row17503Orientation.signs box17503_4_gram312_run0 0 0 1 10 (145103347932143) true = box17503_4_gram312_right := by decide +kernel

def box17503_4_gram360_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram312_right.bind (run row17503Orientation.signs 1 0xa041))).map Grid.toRows)
def box17503_4_gram360_run0 : Option (Grid 11) := box17503_4_gram360_run0Rows.map Grid.ofRows
theorem box17503_4_gram360_run0_eq : (box17503_4_gram312_right.bind (run row17503Orientation.signs 1 0xa041)) = box17503_4_gram360_run0 := by decide +kernel

theorem box17503_4_gram360_run : box17503_4_gram312_right.bind (run row17503Orientation.signs 1 0xa041) = box17503_4_gram360_run0 :=
  box17503_4_gram360_run0_eq

def box17503_4_gram360_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram360_run0 0 0 8 10 (-145103347932144) false).map Grid.toRows)
def box17503_4_gram360_left : Option (Grid 11) := box17503_4_gram360_leftRows.map Grid.ofRows
theorem box17503_4_gram360_left_eq : splitChild? row17503Orientation.signs box17503_4_gram360_run0 0 0 8 10 (-145103347932144) false = box17503_4_gram360_left := by decide +kernel

def box17503_4_gram360_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram360_run0 0 0 8 10 (-145103347932144) true).map Grid.toRows)
def box17503_4_gram360_right : Option (Grid 11) := box17503_4_gram360_rightRows.map Grid.ofRows
theorem box17503_4_gram360_right_eq : splitChild? row17503Orientation.signs box17503_4_gram360_run0 0 0 8 10 (-145103347932144) true = box17503_4_gram360_right := by decide +kernel

theorem box17503_4_gram423_run : box17503_4_gram311_right.bind (run row17503Orientation.signs 0 0x0) = box17503_4_gram311_right :=
  run_from_zero row17503Orientation.signs 0 box17503_4_gram311_right

def box17503_4_gram423_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram311_right 0 0 1 10 (145103347932143) false).map Grid.toRows)
def box17503_4_gram423_left : Option (Grid 11) := box17503_4_gram423_leftRows.map Grid.ofRows
theorem box17503_4_gram423_left_eq : splitChild? row17503Orientation.signs box17503_4_gram311_right 0 0 1 10 (145103347932143) false = box17503_4_gram423_left := by decide +kernel

def box17503_4_gram423_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram311_right 0 0 1 10 (145103347932143) true).map Grid.toRows)
def box17503_4_gram423_right : Option (Grid 11) := box17503_4_gram423_rightRows.map Grid.ofRows
theorem box17503_4_gram423_right_eq : splitChild? row17503Orientation.signs box17503_4_gram311_right 0 0 1 10 (145103347932143) true = box17503_4_gram423_right := by decide +kernel

theorem box17503_4_gram424_run : box17503_4_gram423_left.bind (run row17503Orientation.signs 0 0x0) = box17503_4_gram423_left :=
  run_from_zero row17503Orientation.signs 0 box17503_4_gram423_left

def box17503_4_gram424_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram423_left 0 0 8 10 (-145103347932144) false).map Grid.toRows)
def box17503_4_gram424_left : Option (Grid 11) := box17503_4_gram424_leftRows.map Grid.ofRows
theorem box17503_4_gram424_left_eq : splitChild? row17503Orientation.signs box17503_4_gram423_left 0 0 8 10 (-145103347932144) false = box17503_4_gram424_left := by decide +kernel

def box17503_4_gram424_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram423_left 0 0 8 10 (-145103347932144) true).map Grid.toRows)
def box17503_4_gram424_right : Option (Grid 11) := box17503_4_gram424_rightRows.map Grid.ofRows
theorem box17503_4_gram424_right_eq : splitChild? row17503Orientation.signs box17503_4_gram423_left 0 0 8 10 (-145103347932144) true = box17503_4_gram424_right := by decide +kernel

theorem box17503_4_gram468_run : box17503_4_gram424_right.bind (run row17503Orientation.signs 0 0x0) = box17503_4_gram424_right :=
  run_from_zero row17503Orientation.signs 0 box17503_4_gram424_right

def box17503_4_gram468_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram424_right 0 0 1 8 (146745554032128) false).map Grid.toRows)
def box17503_4_gram468_left : Option (Grid 11) := box17503_4_gram468_leftRows.map Grid.ofRows
theorem box17503_4_gram468_left_eq : splitChild? row17503Orientation.signs box17503_4_gram424_right 0 0 1 8 (146745554032128) false = box17503_4_gram468_left := by decide +kernel

def box17503_4_gram468_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram424_right 0 0 1 8 (146745554032128) true).map Grid.toRows)
def box17503_4_gram468_right : Option (Grid 11) := box17503_4_gram468_rightRows.map Grid.ofRows
theorem box17503_4_gram468_right_eq : splitChild? row17503Orientation.signs box17503_4_gram424_right 0 0 1 8 (146745554032128) true = box17503_4_gram468_right := by decide +kernel

theorem box17503_4_gram469_run : box17503_4_gram468_left.bind (run row17503Orientation.signs 0 0x0) = box17503_4_gram468_left :=
  run_from_zero row17503Orientation.signs 0 box17503_4_gram468_left

def box17503_4_gram469_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram468_left 0 0 8 10 (-119471492268052) false).map Grid.toRows)
def box17503_4_gram469_left : Option (Grid 11) := box17503_4_gram469_leftRows.map Grid.ofRows
theorem box17503_4_gram469_left_eq : splitChild? row17503Orientation.signs box17503_4_gram468_left 0 0 8 10 (-119471492268052) false = box17503_4_gram469_left := by decide +kernel

def box17503_4_gram469_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram468_left 0 0 8 10 (-119471492268052) true).map Grid.toRows)
def box17503_4_gram469_right : Option (Grid 11) := box17503_4_gram469_rightRows.map Grid.ofRows
theorem box17503_4_gram469_right_eq : splitChild? row17503Orientation.signs box17503_4_gram468_left 0 0 8 10 (-119471492268052) true = box17503_4_gram469_right := by decide +kernel

def box17503_4_gram470_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram469_left.bind (run row17503Orientation.signs 2 0x82a5a285))).map Grid.toRows)
def box17503_4_gram470_run0 : Option (Grid 11) := box17503_4_gram470_run0Rows.map Grid.ofRows
theorem box17503_4_gram470_run0_eq : (box17503_4_gram469_left.bind (run row17503Orientation.signs 2 0x82a5a285)) = box17503_4_gram470_run0 := by decide +kernel

theorem box17503_4_gram470_run : box17503_4_gram469_left.bind (run row17503Orientation.signs 2 0x82a5a285) = box17503_4_gram470_run0 :=
  box17503_4_gram470_run0_eq

def box17503_4_gram470_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram470_run0 0 0 1 10 (119471492268051) false).map Grid.toRows)
def box17503_4_gram470_left : Option (Grid 11) := box17503_4_gram470_leftRows.map Grid.ofRows
theorem box17503_4_gram470_left_eq : splitChild? row17503Orientation.signs box17503_4_gram470_run0 0 0 1 10 (119471492268051) false = box17503_4_gram470_left := by decide +kernel

def box17503_4_gram470_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram470_run0 0 0 1 10 (119471492268051) true).map Grid.toRows)
def box17503_4_gram470_right : Option (Grid 11) := box17503_4_gram470_rightRows.map Grid.ofRows
theorem box17503_4_gram470_right_eq : splitChild? row17503Orientation.signs box17503_4_gram470_run0 0 0 1 10 (119471492268051) true = box17503_4_gram470_right := by decide +kernel

def box17503_4_gram540_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram468_right.bind (run row17503Orientation.signs 1 0x8431))).map Grid.toRows)
def box17503_4_gram540_run0 : Option (Grid 11) := box17503_4_gram540_run0Rows.map Grid.ofRows
theorem box17503_4_gram540_run0_eq : (box17503_4_gram468_right.bind (run row17503Orientation.signs 1 0x8431)) = box17503_4_gram540_run0 := by decide +kernel

theorem box17503_4_gram540_run : box17503_4_gram468_right.bind (run row17503Orientation.signs 1 0x8431) = box17503_4_gram540_run0 :=
  box17503_4_gram540_run0_eq

def box17503_4_gram540_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram540_run0 0 0 8 10 (-119471492268052) false).map Grid.toRows)
def box17503_4_gram540_left : Option (Grid 11) := box17503_4_gram540_leftRows.map Grid.ofRows
theorem box17503_4_gram540_left_eq : splitChild? row17503Orientation.signs box17503_4_gram540_run0 0 0 8 10 (-119471492268052) false = box17503_4_gram540_left := by decide +kernel

def box17503_4_gram540_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram540_run0 0 0 8 10 (-119471492268052) true).map Grid.toRows)
def box17503_4_gram540_right : Option (Grid 11) := box17503_4_gram540_rightRows.map Grid.ofRows
theorem box17503_4_gram540_right_eq : splitChild? row17503Orientation.signs box17503_4_gram540_run0 0 0 8 10 (-119471492268052) true = box17503_4_gram540_right := by decide +kernel

theorem box17503_4_gram611_run : box17503_4_gram423_right.bind (run row17503Orientation.signs 0 0x0) = box17503_4_gram423_right :=
  run_from_zero row17503Orientation.signs 0 box17503_4_gram423_right

def box17503_4_gram611_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram423_right 0 0 8 10 (-145103347932144) false).map Grid.toRows)
def box17503_4_gram611_left : Option (Grid 11) := box17503_4_gram611_leftRows.map Grid.ofRows
theorem box17503_4_gram611_left_eq : splitChild? row17503Orientation.signs box17503_4_gram423_right 0 0 8 10 (-145103347932144) false = box17503_4_gram611_left := by decide +kernel

def box17503_4_gram611_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram423_right 0 0 8 10 (-145103347932144) true).map Grid.toRows)
def box17503_4_gram611_right : Option (Grid 11) := box17503_4_gram611_rightRows.map Grid.ofRows
theorem box17503_4_gram611_right_eq : splitChild? row17503Orientation.signs box17503_4_gram423_right 0 0 8 10 (-145103347932144) true = box17503_4_gram611_right := by decide +kernel

theorem box17503_4_gram621_run : box17503_4_gram611_right.bind (run row17503Orientation.signs 0 0x0) = box17503_4_gram611_right :=
  run_from_zero row17503Orientation.signs 0 box17503_4_gram611_right

def box17503_4_gram621_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram611_right 0 0 1 8 (146745554032128) false).map Grid.toRows)
def box17503_4_gram621_left : Option (Grid 11) := box17503_4_gram621_leftRows.map Grid.ofRows
theorem box17503_4_gram621_left_eq : splitChild? row17503Orientation.signs box17503_4_gram611_right 0 0 1 8 (146745554032128) false = box17503_4_gram621_left := by decide +kernel

def box17503_4_gram621_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram611_right 0 0 1 8 (146745554032128) true).map Grid.toRows)
def box17503_4_gram621_right : Option (Grid 11) := box17503_4_gram621_rightRows.map Grid.ofRows
theorem box17503_4_gram621_right_eq : splitChild? row17503Orientation.signs box17503_4_gram611_right 0 0 1 8 (146745554032128) true = box17503_4_gram621_right := by decide +kernel

theorem box17503_4_gram622_run : box17503_4_gram621_left.bind (run row17503Orientation.signs 0 0x0) = box17503_4_gram621_left :=
  run_from_zero row17503Orientation.signs 0 box17503_4_gram621_left

def box17503_4_gram622_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram621_left 0 0 1 10 (170735203596235) false).map Grid.toRows)
def box17503_4_gram622_left : Option (Grid 11) := box17503_4_gram622_leftRows.map Grid.ofRows
theorem box17503_4_gram622_left_eq : splitChild? row17503Orientation.signs box17503_4_gram621_left 0 0 1 10 (170735203596235) false = box17503_4_gram622_left := by decide +kernel

def box17503_4_gram622_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram621_left 0 0 1 10 (170735203596235) true).map Grid.toRows)
def box17503_4_gram622_right : Option (Grid 11) := box17503_4_gram622_rightRows.map Grid.ofRows
theorem box17503_4_gram622_right_eq : splitChild? row17503Orientation.signs box17503_4_gram621_left 0 0 1 10 (170735203596235) true = box17503_4_gram622_right := by decide +kernel

theorem box17503_4_gram623_run : box17503_4_gram622_left.bind (run row17503Orientation.signs 0 0x0) = box17503_4_gram622_left :=
  run_from_zero row17503Orientation.signs 0 box17503_4_gram622_left

def box17503_4_gram623_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram622_left 0 0 8 10 (-119471492268052) false).map Grid.toRows)
def box17503_4_gram623_left : Option (Grid 11) := box17503_4_gram623_leftRows.map Grid.ofRows
theorem box17503_4_gram623_left_eq : splitChild? row17503Orientation.signs box17503_4_gram622_left 0 0 8 10 (-119471492268052) false = box17503_4_gram623_left := by decide +kernel

def box17503_4_gram623_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram622_left 0 0 8 10 (-119471492268052) true).map Grid.toRows)
def box17503_4_gram623_right : Option (Grid 11) := box17503_4_gram623_rightRows.map Grid.ofRows
theorem box17503_4_gram623_right_eq : splitChild? row17503Orientation.signs box17503_4_gram622_left 0 0 8 10 (-119471492268052) true = box17503_4_gram623_right := by decide +kernel

theorem box17503_4_gram686_run : box17503_4_gram310_right.bind (run row17503Orientation.signs 0 0x0) = box17503_4_gram310_right :=
  run_from_zero row17503Orientation.signs 0 box17503_4_gram310_right

def box17503_4_gram686_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram310_right 0 0 1 8 (97124048803928) false).map Grid.toRows)
def box17503_4_gram686_left : Option (Grid 11) := box17503_4_gram686_leftRows.map Grid.ofRows
theorem box17503_4_gram686_left_eq : splitChild? row17503Orientation.signs box17503_4_gram310_right 0 0 1 8 (97124048803928) false = box17503_4_gram686_left := by decide +kernel

def box17503_4_gram686_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram310_right 0 0 1 8 (97124048803928) true).map Grid.toRows)
def box17503_4_gram686_right : Option (Grid 11) := box17503_4_gram686_rightRows.map Grid.ofRows
theorem box17503_4_gram686_right_eq : splitChild? row17503Orientation.signs box17503_4_gram310_right 0 0 1 8 (97124048803928) true = box17503_4_gram686_right := by decide +kernel

theorem box17503_4_gram724_run : box17503_4_gram686_right.bind (run row17503Orientation.signs 0 0x0) = box17503_4_gram686_right :=
  run_from_zero row17503Orientation.signs 0 box17503_4_gram686_right

def box17503_4_gram724_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram686_right 0 0 1 10 (145103347932143) false).map Grid.toRows)
def box17503_4_gram724_left : Option (Grid 11) := box17503_4_gram724_leftRows.map Grid.ofRows
theorem box17503_4_gram724_left_eq : splitChild? row17503Orientation.signs box17503_4_gram686_right 0 0 1 10 (145103347932143) false = box17503_4_gram724_left := by decide +kernel

def box17503_4_gram724_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram686_right 0 0 1 10 (145103347932143) true).map Grid.toRows)
def box17503_4_gram724_right : Option (Grid 11) := box17503_4_gram724_rightRows.map Grid.ofRows
theorem box17503_4_gram724_right_eq : splitChild? row17503Orientation.signs box17503_4_gram686_right 0 0 1 10 (145103347932143) true = box17503_4_gram724_right := by decide +kernel

theorem box17503_4_gram725_run : box17503_4_gram724_left.bind (run row17503Orientation.signs 0 0x0) = box17503_4_gram724_left :=
  run_from_zero row17503Orientation.signs 0 box17503_4_gram724_left

def box17503_4_gram725_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram724_left 0 0 8 10 (-42575925275775) false).map Grid.toRows)
def box17503_4_gram725_left : Option (Grid 11) := box17503_4_gram725_leftRows.map Grid.ofRows
theorem box17503_4_gram725_left_eq : splitChild? row17503Orientation.signs box17503_4_gram724_left 0 0 8 10 (-42575925275775) false = box17503_4_gram725_left := by decide +kernel

def box17503_4_gram725_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram724_left 0 0 8 10 (-42575925275775) true).map Grid.toRows)
def box17503_4_gram725_right : Option (Grid 11) := box17503_4_gram725_rightRows.map Grid.ofRows
theorem box17503_4_gram725_right_eq : splitChild? row17503Orientation.signs box17503_4_gram724_left 0 0 8 10 (-42575925275775) true = box17503_4_gram725_right := by decide +kernel

theorem box17503_4_gram726_run : box17503_4_gram725_left.bind (run row17503Orientation.signs 0 0x0) = box17503_4_gram725_left :=
  run_from_zero row17503Orientation.signs 0 box17503_4_gram725_left

def box17503_4_gram726_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram725_left 0 0 1 8 (146745554032128) false).map Grid.toRows)
def box17503_4_gram726_left : Option (Grid 11) := box17503_4_gram726_leftRows.map Grid.ofRows
theorem box17503_4_gram726_left_eq : splitChild? row17503Orientation.signs box17503_4_gram725_left 0 0 1 8 (146745554032128) false = box17503_4_gram726_left := by decide +kernel

def box17503_4_gram726_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram725_left 0 0 1 8 (146745554032128) true).map Grid.toRows)
def box17503_4_gram726_right : Option (Grid 11) := box17503_4_gram726_rightRows.map Grid.ofRows
theorem box17503_4_gram726_right_eq : splitChild? row17503Orientation.signs box17503_4_gram725_left 0 0 1 8 (146745554032128) true = box17503_4_gram726_right := by decide +kernel

def box17503_4_gram762_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram726_right.bind (run row17503Orientation.signs 1 0x8431))).map Grid.toRows)
def box17503_4_gram762_run0 : Option (Grid 11) := box17503_4_gram762_run0Rows.map Grid.ofRows
theorem box17503_4_gram762_run0_eq : (box17503_4_gram726_right.bind (run row17503Orientation.signs 1 0x8431)) = box17503_4_gram762_run0 := by decide +kernel

theorem box17503_4_gram762_run : box17503_4_gram726_right.bind (run row17503Orientation.signs 1 0x8431) = box17503_4_gram762_run0 :=
  box17503_4_gram762_run0_eq

def box17503_4_gram762_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram762_run0 0 0 1 10 (119471492268051) false).map Grid.toRows)
def box17503_4_gram762_left : Option (Grid 11) := box17503_4_gram762_leftRows.map Grid.ofRows
theorem box17503_4_gram762_left_eq : splitChild? row17503Orientation.signs box17503_4_gram762_run0 0 0 1 10 (119471492268051) false = box17503_4_gram762_left := by decide +kernel

def box17503_4_gram762_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram762_run0 0 0 1 10 (119471492268051) true).map Grid.toRows)
def box17503_4_gram762_right : Option (Grid 11) := box17503_4_gram762_rightRows.map Grid.ofRows
theorem box17503_4_gram762_right_eq : splitChild? row17503Orientation.signs box17503_4_gram762_run0 0 0 1 10 (119471492268051) true = box17503_4_gram762_right := by decide +kernel

theorem box17503_4_gram763_run : box17503_4_gram762_left.bind (run row17503Orientation.signs 0 0x0) = box17503_4_gram762_left :=
  run_from_zero row17503Orientation.signs 0 box17503_4_gram762_left

def box17503_4_gram763_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram762_left 0 0 8 10 (-68207780939867) false).map Grid.toRows)
def box17503_4_gram763_left : Option (Grid 11) := box17503_4_gram763_leftRows.map Grid.ofRows
theorem box17503_4_gram763_left_eq : splitChild? row17503Orientation.signs box17503_4_gram762_left 0 0 8 10 (-68207780939867) false = box17503_4_gram763_left := by decide +kernel

def box17503_4_gram763_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram762_left 0 0 8 10 (-68207780939867) true).map Grid.toRows)
def box17503_4_gram763_right : Option (Grid 11) := box17503_4_gram763_rightRows.map Grid.ofRows
theorem box17503_4_gram763_right_eq : splitChild? row17503Orientation.signs box17503_4_gram762_left 0 0 8 10 (-68207780939867) true = box17503_4_gram763_right := by decide +kernel

def box17503_4_gram804_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram762_right.bind (run row17503Orientation.signs 3 0x91a451a4a041))).map Grid.toRows)
def box17503_4_gram804_run0 : Option (Grid 11) := box17503_4_gram804_run0Rows.map Grid.ofRows
theorem box17503_4_gram804_run0_eq : (box17503_4_gram762_right.bind (run row17503Orientation.signs 3 0x91a451a4a041)) = box17503_4_gram804_run0 := by decide +kernel

theorem box17503_4_gram804_run : box17503_4_gram762_right.bind (run row17503Orientation.signs 3 0x91a451a4a041) = box17503_4_gram804_run0 :=
  box17503_4_gram804_run0_eq

def box17503_4_gram804_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram804_run0 0 0 8 10 (-68207780939867) false).map Grid.toRows)
def box17503_4_gram804_left : Option (Grid 11) := box17503_4_gram804_leftRows.map Grid.ofRows
theorem box17503_4_gram804_left_eq : splitChild? row17503Orientation.signs box17503_4_gram804_run0 0 0 8 10 (-68207780939867) false = box17503_4_gram804_left := by decide +kernel

def box17503_4_gram804_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram804_run0 0 0 8 10 (-68207780939867) true).map Grid.toRows)
def box17503_4_gram804_right : Option (Grid 11) := box17503_4_gram804_rightRows.map Grid.ofRows
theorem box17503_4_gram804_right_eq : splitChild? row17503Orientation.signs box17503_4_gram804_run0 0 0 8 10 (-68207780939867) true = box17503_4_gram804_right := by decide +kernel

theorem box17503_4_gram859_run : box17503_4_gram725_right.bind (run row17503Orientation.signs 0 0x0) = box17503_4_gram725_right :=
  run_from_zero row17503Orientation.signs 0 box17503_4_gram725_right

def box17503_4_gram859_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram725_right 0 0 1 8 (146745554032128) false).map Grid.toRows)
def box17503_4_gram859_left : Option (Grid 11) := box17503_4_gram859_leftRows.map Grid.ofRows
theorem box17503_4_gram859_left_eq : splitChild? row17503Orientation.signs box17503_4_gram725_right 0 0 1 8 (146745554032128) false = box17503_4_gram859_left := by decide +kernel

def box17503_4_gram859_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram725_right 0 0 1 8 (146745554032128) true).map Grid.toRows)
def box17503_4_gram859_right : Option (Grid 11) := box17503_4_gram859_rightRows.map Grid.ofRows
theorem box17503_4_gram859_right_eq : splitChild? row17503Orientation.signs box17503_4_gram725_right 0 0 1 8 (146745554032128) true = box17503_4_gram859_right := by decide +kernel

def box17503_4_gram875_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram859_right.bind (run row17503Orientation.signs 1 0x8431))).map Grid.toRows)
def box17503_4_gram875_run0 : Option (Grid 11) := box17503_4_gram875_run0Rows.map Grid.ofRows
theorem box17503_4_gram875_run0_eq : (box17503_4_gram859_right.bind (run row17503Orientation.signs 1 0x8431)) = box17503_4_gram875_run0 := by decide +kernel

theorem box17503_4_gram875_run : box17503_4_gram859_right.bind (run row17503Orientation.signs 1 0x8431) = box17503_4_gram875_run0 :=
  box17503_4_gram875_run0_eq

def box17503_4_gram875_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram875_run0 0 0 8 10 (-16944069611683) false).map Grid.toRows)
def box17503_4_gram875_left : Option (Grid 11) := box17503_4_gram875_leftRows.map Grid.ofRows
theorem box17503_4_gram875_left_eq : splitChild? row17503Orientation.signs box17503_4_gram875_run0 0 0 8 10 (-16944069611683) false = box17503_4_gram875_left := by decide +kernel

def box17503_4_gram875_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram875_run0 0 0 8 10 (-16944069611683) true).map Grid.toRows)
def box17503_4_gram875_right : Option (Grid 11) := box17503_4_gram875_rightRows.map Grid.ofRows
theorem box17503_4_gram875_right_eq : splitChild? row17503Orientation.signs box17503_4_gram875_run0 0 0 8 10 (-16944069611683) true = box17503_4_gram875_right := by decide +kernel

def box17503_4_gram932_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram724_right.bind (run row17503Orientation.signs 1 0xa041))).map Grid.toRows)
def box17503_4_gram932_run0 : Option (Grid 11) := box17503_4_gram932_run0Rows.map Grid.ofRows
theorem box17503_4_gram932_run0_eq : (box17503_4_gram724_right.bind (run row17503Orientation.signs 1 0xa041)) = box17503_4_gram932_run0 := by decide +kernel

theorem box17503_4_gram932_run : box17503_4_gram724_right.bind (run row17503Orientation.signs 1 0xa041) = box17503_4_gram932_run0 :=
  box17503_4_gram932_run0_eq

def box17503_4_gram932_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram932_run0 0 0 8 10 (-42575925275775) false).map Grid.toRows)
def box17503_4_gram932_left : Option (Grid 11) := box17503_4_gram932_leftRows.map Grid.ofRows
theorem box17503_4_gram932_left_eq : splitChild? row17503Orientation.signs box17503_4_gram932_run0 0 0 8 10 (-42575925275775) false = box17503_4_gram932_left := by decide +kernel

def box17503_4_gram932_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram932_run0 0 0 8 10 (-42575925275775) true).map Grid.toRows)
def box17503_4_gram932_right : Option (Grid 11) := box17503_4_gram932_rightRows.map Grid.ofRows
theorem box17503_4_gram932_right_eq : splitChild? row17503Orientation.signs box17503_4_gram932_run0 0 0 8 10 (-42575925275775) true = box17503_4_gram932_right := by decide +kernel

theorem box17503_4_gram933_run : box17503_4_gram932_left.bind (run row17503Orientation.signs 0 0x0) = box17503_4_gram932_left :=
  run_from_zero row17503Orientation.signs 0 box17503_4_gram932_left

def box17503_4_gram933_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram932_left 0 0 1 8 (146745554032128) false).map Grid.toRows)
def box17503_4_gram933_left : Option (Grid 11) := box17503_4_gram933_leftRows.map Grid.ofRows
theorem box17503_4_gram933_left_eq : splitChild? row17503Orientation.signs box17503_4_gram932_left 0 0 1 8 (146745554032128) false = box17503_4_gram933_left := by decide +kernel

def box17503_4_gram933_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram932_left 0 0 1 8 (146745554032128) true).map Grid.toRows)
def box17503_4_gram933_right : Option (Grid 11) := box17503_4_gram933_rightRows.map Grid.ofRows
theorem box17503_4_gram933_right_eq : splitChild? row17503Orientation.signs box17503_4_gram932_left 0 0 1 8 (146745554032128) true = box17503_4_gram933_right := by decide +kernel

theorem box17503_4_gram934_run : box17503_4_gram933_left.bind (run row17503Orientation.signs 0 0x0) = box17503_4_gram933_left :=
  run_from_zero row17503Orientation.signs 0 box17503_4_gram933_left

def box17503_4_gram934_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram933_left 0 0 1 10 (170735203596235) false).map Grid.toRows)
def box17503_4_gram934_left : Option (Grid 11) := box17503_4_gram934_leftRows.map Grid.ofRows
theorem box17503_4_gram934_left_eq : splitChild? row17503Orientation.signs box17503_4_gram933_left 0 0 1 10 (170735203596235) false = box17503_4_gram934_left := by decide +kernel

def box17503_4_gram934_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram933_left 0 0 1 10 (170735203596235) true).map Grid.toRows)
def box17503_4_gram934_right : Option (Grid 11) := box17503_4_gram934_rightRows.map Grid.ofRows
theorem box17503_4_gram934_right_eq : splitChild? row17503Orientation.signs box17503_4_gram933_left 0 0 1 10 (170735203596235) true = box17503_4_gram934_right := by decide +kernel

def box17503_4_gram978_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram934_right.bind (run row17503Orientation.signs 1 0xa041))).map Grid.toRows)
def box17503_4_gram978_run0 : Option (Grid 11) := box17503_4_gram978_run0Rows.map Grid.ofRows
theorem box17503_4_gram978_run0_eq : (box17503_4_gram934_right.bind (run row17503Orientation.signs 1 0xa041)) = box17503_4_gram978_run0 := by decide +kernel

theorem box17503_4_gram978_run : box17503_4_gram934_right.bind (run row17503Orientation.signs 1 0xa041) = box17503_4_gram978_run0 :=
  box17503_4_gram978_run0_eq

def box17503_4_gram978_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram978_run0 0 0 8 10 (-68207780939867) false).map Grid.toRows)
def box17503_4_gram978_left : Option (Grid 11) := box17503_4_gram978_leftRows.map Grid.ofRows
theorem box17503_4_gram978_left_eq : splitChild? row17503Orientation.signs box17503_4_gram978_run0 0 0 8 10 (-68207780939867) false = box17503_4_gram978_left := by decide +kernel

def box17503_4_gram978_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram978_run0 0 0 8 10 (-68207780939867) true).map Grid.toRows)
def box17503_4_gram978_right : Option (Grid 11) := box17503_4_gram978_rightRows.map Grid.ofRows
theorem box17503_4_gram978_right_eq : splitChild? row17503Orientation.signs box17503_4_gram978_run0 0 0 8 10 (-68207780939867) true = box17503_4_gram978_right := by decide +kernel

def box17503_4_gram1023_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram933_right.bind (run row17503Orientation.signs 1 0x8431))).map Grid.toRows)
def box17503_4_gram1023_run0 : Option (Grid 11) := box17503_4_gram1023_run0Rows.map Grid.ofRows
theorem box17503_4_gram1023_run0_eq : (box17503_4_gram933_right.bind (run row17503Orientation.signs 1 0x8431)) = box17503_4_gram1023_run0 := by decide +kernel

theorem box17503_4_gram1023_run : box17503_4_gram933_right.bind (run row17503Orientation.signs 1 0x8431) = box17503_4_gram1023_run0 :=
  box17503_4_gram1023_run0_eq

def box17503_4_gram1023_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram1023_run0 0 0 1 10 (170735203596235) false).map Grid.toRows)
def box17503_4_gram1023_left : Option (Grid 11) := box17503_4_gram1023_leftRows.map Grid.ofRows
theorem box17503_4_gram1023_left_eq : splitChild? row17503Orientation.signs box17503_4_gram1023_run0 0 0 1 10 (170735203596235) false = box17503_4_gram1023_left := by decide +kernel

def box17503_4_gram1023_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram1023_run0 0 0 1 10 (170735203596235) true).map Grid.toRows)
def box17503_4_gram1023_right : Option (Grid 11) := box17503_4_gram1023_rightRows.map Grid.ofRows
theorem box17503_4_gram1023_right_eq : splitChild? row17503Orientation.signs box17503_4_gram1023_run0 0 0 1 10 (170735203596235) true = box17503_4_gram1023_right := by decide +kernel

theorem box17503_4_gram1070_run : box17503_4_gram932_right.bind (run row17503Orientation.signs 0 0x0) = box17503_4_gram932_right :=
  run_from_zero row17503Orientation.signs 0 box17503_4_gram932_right

def box17503_4_gram1070_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram932_right 0 0 1 8 (146745554032128) false).map Grid.toRows)
def box17503_4_gram1070_left : Option (Grid 11) := box17503_4_gram1070_leftRows.map Grid.ofRows
theorem box17503_4_gram1070_left_eq : splitChild? row17503Orientation.signs box17503_4_gram932_right 0 0 1 8 (146745554032128) false = box17503_4_gram1070_left := by decide +kernel

def box17503_4_gram1070_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram932_right 0 0 1 8 (146745554032128) true).map Grid.toRows)
def box17503_4_gram1070_right : Option (Grid 11) := box17503_4_gram1070_rightRows.map Grid.ofRows
theorem box17503_4_gram1070_right_eq : splitChild? row17503Orientation.signs box17503_4_gram932_right 0 0 1 8 (146745554032128) true = box17503_4_gram1070_right := by decide +kernel

theorem box17503_4_gram1110_run : box17503_4_gram1070_right.bind (run row17503Orientation.signs 0 0x0) = box17503_4_gram1070_right :=
  run_from_zero row17503Orientation.signs 0 box17503_4_gram1070_right

def box17503_4_gram1110_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram1070_right 0 0 1 10 (170735203596235) false).map Grid.toRows)
def box17503_4_gram1110_left : Option (Grid 11) := box17503_4_gram1110_leftRows.map Grid.ofRows
theorem box17503_4_gram1110_left_eq : splitChild? row17503Orientation.signs box17503_4_gram1070_right 0 0 1 10 (170735203596235) false = box17503_4_gram1110_left := by decide +kernel

def box17503_4_gram1110_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram1070_right 0 0 1 10 (170735203596235) true).map Grid.toRows)
def box17503_4_gram1110_right : Option (Grid 11) := box17503_4_gram1110_rightRows.map Grid.ofRows
theorem box17503_4_gram1110_right_eq : splitChild? row17503Orientation.signs box17503_4_gram1070_right 0 0 1 10 (170735203596235) true = box17503_4_gram1110_right := by decide +kernel

def box17503_4_gram1111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1110_left.bind (run row17503Orientation.signs 1 0xa371))).map Grid.toRows)
def box17503_4_gram1111_run0 : Option (Grid 11) := box17503_4_gram1111_run0Rows.map Grid.ofRows
theorem box17503_4_gram1111_run0_eq : (box17503_4_gram1110_left.bind (run row17503Orientation.signs 1 0xa371)) = box17503_4_gram1111_run0 := by decide +kernel

theorem box17503_4_gram1111_run : box17503_4_gram1110_left.bind (run row17503Orientation.signs 1 0xa371) = box17503_4_gram1111_run0 :=
  box17503_4_gram1111_run0_eq

def box17503_4_gram1111_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram1111_run0 0 0 8 10 (-16944069611683) false).map Grid.toRows)
def box17503_4_gram1111_left : Option (Grid 11) := box17503_4_gram1111_leftRows.map Grid.ofRows
theorem box17503_4_gram1111_left_eq : splitChild? row17503Orientation.signs box17503_4_gram1111_run0 0 0 8 10 (-16944069611683) false = box17503_4_gram1111_left := by decide +kernel

def box17503_4_gram1111_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram1111_run0 0 0 8 10 (-16944069611683) true).map Grid.toRows)
def box17503_4_gram1111_right : Option (Grid 11) := box17503_4_gram1111_rightRows.map Grid.ofRows
theorem box17503_4_gram1111_right_eq : splitChild? row17503Orientation.signs box17503_4_gram1111_run0 0 0 8 10 (-16944069611683) true = box17503_4_gram1111_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order11StressFaces
