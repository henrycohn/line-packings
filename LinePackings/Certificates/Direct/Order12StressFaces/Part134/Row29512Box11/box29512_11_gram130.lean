module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29512Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29512Box11.Bounds

/-! # Gram checks for row 29512 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box29512_11_gram130_run : box29512_11_gram54_right.bind (run row29512Orientation.signs 0 0x0) = box29512_11_gram54_right :=
  run_from_zero row29512Orientation.signs 0 box29512_11_gram54_right

private def box29512_11_gram130_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_11_gram54_right 0 0 0 8 (163571857746970) false).map Grid.toRows)
private def box29512_11_gram130_left : Option (Grid 12) := box29512_11_gram130_leftRows.map Grid.ofRows
private theorem box29512_11_gram130_left_eq : splitChild? row29512Orientation.signs box29512_11_gram54_right 0 0 0 8 (163571857746970) false = box29512_11_gram130_left := by decide +kernel

private def box29512_11_gram130_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_11_gram54_right 0 0 0 8 (163571857746970) true).map Grid.toRows)
private def box29512_11_gram130_right : Option (Grid 12) := box29512_11_gram130_rightRows.map Grid.ofRows
private theorem box29512_11_gram130_right_eq : splitChild? row29512Orientation.signs box29512_11_gram54_right 0 0 0 8 (163571857746970) true = box29512_11_gram130_right := by decide +kernel

private def box29512_11_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_11_gram130_left.bind (run row29512Orientation.signs 5 0x87a4a740a082a2844280))).map Grid.toRows)
private def box29512_11_gram131_run0 : Option (Grid 12) := box29512_11_gram131_run0Rows.map Grid.ofRows
private theorem box29512_11_gram131_run0_eq : (box29512_11_gram130_left.bind (run row29512Orientation.signs 5 0x87a4a740a082a2844280)) = box29512_11_gram131_run0 := by decide +kernel

private theorem box29512_11_gram131_run : box29512_11_gram130_left.bind (run row29512Orientation.signs 5 0x87a4a740a082a2844280) = box29512_11_gram131_run0 :=
  box29512_11_gram131_run0_eq

private def box29512_11_gram131_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_11_gram131_run0 0 0 4 8 (-48336613357175) false).map Grid.toRows)
private def box29512_11_gram131_left : Option (Grid 12) := box29512_11_gram131_leftRows.map Grid.ofRows
private theorem box29512_11_gram131_left_eq : splitChild? row29512Orientation.signs box29512_11_gram131_run0 0 0 4 8 (-48336613357175) false = box29512_11_gram131_left := by decide +kernel

private def box29512_11_gram131_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_11_gram131_run0 0 0 4 8 (-48336613357175) true).map Grid.toRows)
private def box29512_11_gram131_right : Option (Grid 12) := box29512_11_gram131_rightRows.map Grid.ofRows
private theorem box29512_11_gram131_right_eq : splitChild? row29512Orientation.signs box29512_11_gram131_run0 0 0 4 8 (-48336613357175) true = box29512_11_gram131_right := by decide +kernel

private def box29512_11_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_11_gram131_left.bind (run row29512Orientation.signs 6 0x8072874087a4a740a082a284))).map Grid.toRows)
private def box29512_11_gram132_run0 : Option (Grid 12) := box29512_11_gram132_run0Rows.map Grid.ofRows
private theorem box29512_11_gram132_run0_eq : (box29512_11_gram131_left.bind (run row29512Orientation.signs 6 0x8072874087a4a740a082a284)) = box29512_11_gram132_run0 := by decide +kernel

private theorem box29512_11_gram132_run : box29512_11_gram131_left.bind (run row29512Orientation.signs 6 0x8072874087a4a740a082a284) = box29512_11_gram132_run0 :=
  box29512_11_gram132_run0_eq

def box29512_11_gram132 : Tree 12 := .close 6 0x8072874087a4a740a082a284
private theorem box29512_11_gram132_checked : box29512_11_gram132.checkToFrom row29512Orientation.signs (fun _ => false) box29512_11_gram131_left = true :=
  Tree.checkToFrom_close_eq box29512_11_gram132_run (by decide +kernel)

private def box29512_11_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_11_gram131_right.bind (run row29512Orientation.signs 3 0x874284708740))).map Grid.toRows)
private def box29512_11_gram133_run0 : Option (Grid 12) := box29512_11_gram133_run0Rows.map Grid.ofRows
private theorem box29512_11_gram133_run0_eq : (box29512_11_gram131_right.bind (run row29512Orientation.signs 3 0x874284708740)) = box29512_11_gram133_run0 := by decide +kernel

private theorem box29512_11_gram133_run : box29512_11_gram131_right.bind (run row29512Orientation.signs 3 0x874284708740) = box29512_11_gram133_run0 :=
  box29512_11_gram133_run0_eq

def box29512_11_gram133 : Tree 12 := .close 3 0x874284708740
private theorem box29512_11_gram133_checked : box29512_11_gram133.checkToFrom row29512Orientation.signs (fun _ => false) box29512_11_gram131_right = true :=
  Tree.checkToFrom_close_eq box29512_11_gram133_run (by decide +kernel)

def box29512_11_gram131 : Tree 12 := .split 5 0x87a4a740a082a2844280 4 8 (-48336613357175) box29512_11_gram132 box29512_11_gram133
private theorem box29512_11_gram131_checked : box29512_11_gram131.checkToFrom row29512Orientation.signs (fun _ => false) box29512_11_gram130_left = true :=
  Tree.checkToFrom_split_eq box29512_11_gram131_run box29512_11_gram131_left_eq box29512_11_gram131_right_eq box29512_11_gram132_checked box29512_11_gram133_checked

private theorem box29512_11_gram134_run : box29512_11_gram130_right.bind (run row29512Orientation.signs 0 0x0) = box29512_11_gram130_right :=
  run_from_zero row29512Orientation.signs 0 box29512_11_gram130_right

private def box29512_11_gram134_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_11_gram130_right 0 0 4 8 (-48336613357175) false).map Grid.toRows)
private def box29512_11_gram134_left : Option (Grid 12) := box29512_11_gram134_leftRows.map Grid.ofRows
private theorem box29512_11_gram134_left_eq : splitChild? row29512Orientation.signs box29512_11_gram130_right 0 0 4 8 (-48336613357175) false = box29512_11_gram134_left := by decide +kernel

private def box29512_11_gram134_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_11_gram130_right 0 0 4 8 (-48336613357175) true).map Grid.toRows)
private def box29512_11_gram134_right : Option (Grid 12) := box29512_11_gram134_rightRows.map Grid.ofRows
private theorem box29512_11_gram134_right_eq : splitChild? row29512Orientation.signs box29512_11_gram130_right 0 0 4 8 (-48336613357175) true = box29512_11_gram134_right := by decide +kernel

private theorem box29512_11_gram135_run : box29512_11_gram134_left.bind (run row29512Orientation.signs 0 0x0) = box29512_11_gram134_left :=
  run_from_zero row29512Orientation.signs 0 box29512_11_gram134_left

private def box29512_11_gram135_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_11_gram134_left 0 0 0 8 (185896485884338) false).map Grid.toRows)
private def box29512_11_gram135_left : Option (Grid 12) := box29512_11_gram135_leftRows.map Grid.ofRows
private theorem box29512_11_gram135_left_eq : splitChild? row29512Orientation.signs box29512_11_gram134_left 0 0 0 8 (185896485884338) false = box29512_11_gram135_left := by decide +kernel

private def box29512_11_gram135_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_11_gram134_left 0 0 0 8 (185896485884338) true).map Grid.toRows)
private def box29512_11_gram135_right : Option (Grid 12) := box29512_11_gram135_rightRows.map Grid.ofRows
private theorem box29512_11_gram135_right_eq : splitChild? row29512Orientation.signs box29512_11_gram134_left 0 0 0 8 (185896485884338) true = box29512_11_gram135_right := by decide +kernel

private def box29512_11_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_11_gram135_left.bind (run row29512Orientation.signs 32 0x91b7b1659781b581b87190718561b521b19785a6b276b16581a45263904397b1b89197817681a6515341b5216310b198b27661a5b165a16581a49473526354a1b89176819481b87153416340a140631064876187b586b18661a5b165a16581a454a176816481b8718561a041a1406187b58661a5b165a16581a4b8718561a041a1406187b896b586b18661a5b165a16581a476818561a041a14096b76187b586a16581a476818561a041618761a5a16597817681a140618781a45261a651a041328061a5a165837460727340a140a187618721876087a784a6847184a08470847682a0828740a284a2536482874242803280834081408130))).map Grid.toRows)
private def box29512_11_gram136_run0 : Option (Grid 12) := box29512_11_gram136_run0Rows.map Grid.ofRows
private theorem box29512_11_gram136_run0_eq : (box29512_11_gram135_left.bind (run row29512Orientation.signs 32 0x91b7b1659781b581b87190718561b521b19785a6b276b16581a45263904397b1b89197817681a6515341b5216310b198b27661a5b165a16581a49473526354a1b89176819481b87153416340a140631064876187b586b18661a5b165a16581a454a176816481b8718561a041a1406187b58661a5b165a16581a4b8718561a041a1406187b896b586b18661a5b165a16581a476818561a041a14096b76187b586a16581a476818561a041618761a5a16597817681a140618781a45261a651a041328061a5a165837460727340a140a187618721876087a784a6847184a08470847682a0828740a284a2536482874242803280834081408130)) = box29512_11_gram136_run0 := by decide +kernel

private def box29512_11_gram136_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_11_gram136_run0.bind (run row29512Orientation.signs 32 0x91b7b1659781b581b87190718561b521b19785a6b276b16581a45263904397b1b89197817681a6515341b5216310b198b27661a5b165a16581a49473526354a1b89176819481b87153416340a140631064876187b586b18661a5b165a16581a454a176816481b8718561a041a1406187b58661a5b165a16581a4b8718561a041a1406187b896b586b18661a5b165a16581a476818561a041a14096b76187b586a16581a476818561a041618761a5a16597817681a1406187))).map Grid.toRows)
private def box29512_11_gram136_run32 : Option (Grid 12) := box29512_11_gram136_run32Rows.map Grid.ofRows
private theorem box29512_11_gram136_run32_eq : (box29512_11_gram136_run0.bind (run row29512Orientation.signs 32 0x91b7b1659781b581b87190718561b521b19785a6b276b16581a45263904397b1b89197817681a6515341b5216310b198b27661a5b165a16581a49473526354a1b89176819481b87153416340a140631064876187b586b18661a5b165a16581a454a176816481b8718561a041a1406187b58661a5b165a16581a4b8718561a041a1406187b896b586b18661a5b165a16581a476818561a041a14096b76187b586a16581a476818561a041618761a5a16597817681a1406187)) = box29512_11_gram136_run32 := by decide +kernel

private def box29512_11_gram136_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_11_gram136_run32.bind (run row29512Orientation.signs 32 0x91b7b1659781b581b87190718561b521b19785a6b276b16581a45263904397b1b89197817681a6515341b5216310b198b27661a5b165a16581a49473526354a1b89176819481b87153416340a140631064876187b586b18661a5b165a16581a454a176816481b8718561a041a1406187b58661a5b165a165))).map Grid.toRows)
private def box29512_11_gram136_run64 : Option (Grid 12) := box29512_11_gram136_run64Rows.map Grid.ofRows
private theorem box29512_11_gram136_run64_eq : (box29512_11_gram136_run32.bind (run row29512Orientation.signs 32 0x91b7b1659781b581b87190718561b521b19785a6b276b16581a45263904397b1b89197817681a6515341b5216310b198b27661a5b165a16581a49473526354a1b89176819481b87153416340a140631064876187b586b18661a5b165a16581a454a176816481b8718561a041a1406187b58661a5b165a165)) = box29512_11_gram136_run64 := by decide +kernel

private def box29512_11_gram136_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_11_gram136_run64.bind (run row29512Orientation.signs 28 0x91b7b1659781b581b87190718561b521b19785a6b276b16581a45263904397b1b89197817681a6515341b5216310b198b27661a5b165a165))).map Grid.toRows)
private def box29512_11_gram136_run96 : Option (Grid 12) := box29512_11_gram136_run96Rows.map Grid.ofRows
private theorem box29512_11_gram136_run96_eq : (box29512_11_gram136_run64.bind (run row29512Orientation.signs 28 0x91b7b1659781b581b87190718561b521b19785a6b276b16581a45263904397b1b89197817681a6515341b5216310b198b27661a5b165a165)) = box29512_11_gram136_run96 := by decide +kernel

private theorem box29512_11_gram136_run : box29512_11_gram135_left.bind (run row29512Orientation.signs 124 0x91b7b1659781b581b87190718561b521b19785a6b276b16581a45263904397b1b89197817681a6515341b5216310b198b27661a5b165a16581a49473526354a1b89176819481b87153416340a140631064876187b586b18661a5b165a16581a454a176816481b8718561a041a1406187b58661a5b165a16581a4b8718561a041a1406187b896b586b18661a5b165a16581a476818561a041a14096b76187b586a16581a476818561a041618761a5a16597817681a140618781a45261a651a041328061a5a165837460727340a140a187618721876087a784a6847184a08470847682a0828740a284a2536482874242803280834081408130) = box29512_11_gram136_run96 :=
  run_from_eq row29512Orientation.signs 32 92 0x91b7b1659781b581b87190718561b521b19785a6b276b16581a45263904397b1b89197817681a6515341b5216310b198b27661a5b165a16581a49473526354a1b89176819481b87153416340a140631064876187b586b18661a5b165a16581a454a176816481b8718561a041a1406187b58661a5b165a16581a4b8718561a041a1406187b896b586b18661a5b165a16581a476818561a041a14096b76187b586a16581a476818561a041618761a5a16597817681a140618781a45261a651a041328061a5a165837460727340a140a187618721876087a784a6847184a08470847682a0828740a284a2536482874242803280834081408130 box29512_11_gram136_run0_eq (run_from_eq row29512Orientation.signs 32 60 0x91b7b1659781b581b87190718561b521b19785a6b276b16581a45263904397b1b89197817681a6515341b5216310b198b27661a5b165a16581a49473526354a1b89176819481b87153416340a140631064876187b586b18661a5b165a16581a454a176816481b8718561a041a1406187b58661a5b165a16581a4b8718561a041a1406187b896b586b18661a5b165a16581a476818561a041a14096b76187b586a16581a476818561a041618761a5a16597817681a1406187 box29512_11_gram136_run32_eq (run_from_eq row29512Orientation.signs 32 28 0x91b7b1659781b581b87190718561b521b19785a6b276b16581a45263904397b1b89197817681a6515341b5216310b198b27661a5b165a16581a49473526354a1b89176819481b87153416340a140631064876187b586b18661a5b165a16581a454a176816481b8718561a041a1406187b58661a5b165a165 box29512_11_gram136_run64_eq (box29512_11_gram136_run96_eq)))

private def box29512_11_gram136_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_11_gram136_run96 0 0 4 8 (-59756934833213) false).map Grid.toRows)
private def box29512_11_gram136_left : Option (Grid 12) := box29512_11_gram136_leftRows.map Grid.ofRows
private theorem box29512_11_gram136_left_eq : splitChild? row29512Orientation.signs box29512_11_gram136_run96 0 0 4 8 (-59756934833213) false = box29512_11_gram136_left := by decide +kernel

private def box29512_11_gram136_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_11_gram136_run96 0 0 4 8 (-59756934833213) true).map Grid.toRows)
private def box29512_11_gram136_right : Option (Grid 12) := box29512_11_gram136_rightRows.map Grid.ofRows
private theorem box29512_11_gram136_right_eq : splitChild? row29512Orientation.signs box29512_11_gram136_run96 0 0 4 8 (-59756934833213) true = box29512_11_gram136_right := by decide +kernel

private def box29512_11_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_11_gram136_left.bind (run row29512Orientation.signs 1 0x9031))).map Grid.toRows)
private def box29512_11_gram137_run0 : Option (Grid 12) := box29512_11_gram137_run0Rows.map Grid.ofRows
private theorem box29512_11_gram137_run0_eq : (box29512_11_gram136_left.bind (run row29512Orientation.signs 1 0x9031)) = box29512_11_gram137_run0 := by decide +kernel

private theorem box29512_11_gram137_run : box29512_11_gram136_left.bind (run row29512Orientation.signs 1 0x9031) = box29512_11_gram137_run0 :=
  box29512_11_gram137_run0_eq

def box29512_11_gram137 : Tree 12 := .close 1 0x9031
private theorem box29512_11_gram137_checked : box29512_11_gram137.checkToFrom row29512Orientation.signs (fun _ => false) box29512_11_gram136_left = true :=
  Tree.checkToFrom_close_eq box29512_11_gram137_run (by decide +kernel)

private def box29512_11_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_11_gram136_right.bind (run row29512Orientation.signs 1 0x9031))).map Grid.toRows)
private def box29512_11_gram138_run0 : Option (Grid 12) := box29512_11_gram138_run0Rows.map Grid.ofRows
private theorem box29512_11_gram138_run0_eq : (box29512_11_gram136_right.bind (run row29512Orientation.signs 1 0x9031)) = box29512_11_gram138_run0 := by decide +kernel

private theorem box29512_11_gram138_run : box29512_11_gram136_right.bind (run row29512Orientation.signs 1 0x9031) = box29512_11_gram138_run0 :=
  box29512_11_gram138_run0_eq

def box29512_11_gram138 : Tree 12 := .close 1 0x9031
private theorem box29512_11_gram138_checked : box29512_11_gram138.checkToFrom row29512Orientation.signs (fun _ => false) box29512_11_gram136_right = true :=
  Tree.checkToFrom_close_eq box29512_11_gram138_run (by decide +kernel)

def box29512_11_gram136 : Tree 12 := .split 124 0x91b7b1659781b581b87190718561b521b19785a6b276b16581a45263904397b1b89197817681a6515341b5216310b198b27661a5b165a16581a49473526354a1b89176819481b87153416340a140631064876187b586b18661a5b165a16581a454a176816481b8718561a041a1406187b58661a5b165a16581a4b8718561a041a1406187b896b586b18661a5b165a16581a476818561a041a14096b76187b586a16581a476818561a041618761a5a16597817681a140618781a45261a651a041328061a5a165837460727340a140a187618721876087a784a6847184a08470847682a0828740a284a2536482874242803280834081408130 4 8 (-59756934833213) box29512_11_gram137 box29512_11_gram138
private theorem box29512_11_gram136_checked : box29512_11_gram136.checkToFrom row29512Orientation.signs (fun _ => false) box29512_11_gram135_left = true :=
  Tree.checkToFrom_split_eq box29512_11_gram136_run box29512_11_gram136_left_eq box29512_11_gram136_right_eq box29512_11_gram137_checked box29512_11_gram138_checked

private def box29512_11_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_11_gram135_right.bind (run row29512Orientation.signs 2 0x81308320))).map Grid.toRows)
private def box29512_11_gram139_run0 : Option (Grid 12) := box29512_11_gram139_run0Rows.map Grid.ofRows
private theorem box29512_11_gram139_run0_eq : (box29512_11_gram135_right.bind (run row29512Orientation.signs 2 0x81308320)) = box29512_11_gram139_run0 := by decide +kernel

private theorem box29512_11_gram139_run : box29512_11_gram135_right.bind (run row29512Orientation.signs 2 0x81308320) = box29512_11_gram139_run0 :=
  box29512_11_gram139_run0_eq

private def box29512_11_gram139_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_11_gram139_run0 0 0 4 8 (-59756934833213) false).map Grid.toRows)
private def box29512_11_gram139_left : Option (Grid 12) := box29512_11_gram139_leftRows.map Grid.ofRows
private theorem box29512_11_gram139_left_eq : splitChild? row29512Orientation.signs box29512_11_gram139_run0 0 0 4 8 (-59756934833213) false = box29512_11_gram139_left := by decide +kernel

private def box29512_11_gram139_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_11_gram139_run0 0 0 4 8 (-59756934833213) true).map Grid.toRows)
private def box29512_11_gram139_right : Option (Grid 12) := box29512_11_gram139_rightRows.map Grid.ofRows
private theorem box29512_11_gram139_right_eq : splitChild? row29512Orientation.signs box29512_11_gram139_run0 0 0 4 8 (-59756934833213) true = box29512_11_gram139_right := by decide +kernel

private def box29512_11_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_11_gram139_left.bind (run row29512Orientation.signs 12 0x648761a5a184a074a1876187a78476818740874242808140))).map Grid.toRows)
private def box29512_11_gram140_run0 : Option (Grid 12) := box29512_11_gram140_run0Rows.map Grid.ofRows
private theorem box29512_11_gram140_run0_eq : (box29512_11_gram139_left.bind (run row29512Orientation.signs 12 0x648761a5a184a074a1876187a78476818740874242808140)) = box29512_11_gram140_run0 := by decide +kernel

private theorem box29512_11_gram140_run : box29512_11_gram139_left.bind (run row29512Orientation.signs 12 0x648761a5a184a074a1876187a78476818740874242808140) = box29512_11_gram140_run0 :=
  box29512_11_gram140_run0_eq

private def box29512_11_gram140_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_11_gram140_run0 0 0 0 8 (197058799953022) false).map Grid.toRows)
private def box29512_11_gram140_left : Option (Grid 12) := box29512_11_gram140_leftRows.map Grid.ofRows
private theorem box29512_11_gram140_left_eq : splitChild? row29512Orientation.signs box29512_11_gram140_run0 0 0 0 8 (197058799953022) false = box29512_11_gram140_left := by decide +kernel

private def box29512_11_gram140_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_11_gram140_run0 0 0 0 8 (197058799953022) true).map Grid.toRows)
private def box29512_11_gram140_right : Option (Grid 12) := box29512_11_gram140_rightRows.map Grid.ofRows
private theorem box29512_11_gram140_right_eq : splitChild? row29512Orientation.signs box29512_11_gram140_run0 0 0 0 8 (197058799953022) true = box29512_11_gram140_right := by decide +kernel

private def box29512_11_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_11_gram140_left.bind (run row29512Orientation.signs 14 0x76b996b797b6978196817681618761a5a684a1847184648187408140))).map Grid.toRows)
private def box29512_11_gram141_run0 : Option (Grid 12) := box29512_11_gram141_run0Rows.map Grid.ofRows
private theorem box29512_11_gram141_run0_eq : (box29512_11_gram140_left.bind (run row29512Orientation.signs 14 0x76b996b797b6978196817681618761a5a684a1847184648187408140)) = box29512_11_gram141_run0 := by decide +kernel

private theorem box29512_11_gram141_run : box29512_11_gram140_left.bind (run row29512Orientation.signs 14 0x76b996b797b6978196817681618761a5a684a1847184648187408140) = box29512_11_gram141_run0 :=
  box29512_11_gram141_run0_eq

def box29512_11_gram141 : Tree 12 := .close 14 0x76b996b797b6978196817681618761a5a684a1847184648187408140
private theorem box29512_11_gram141_checked : box29512_11_gram141.checkToFrom row29512Orientation.signs (fun _ => false) box29512_11_gram140_left = true :=
  Tree.checkToFrom_close_eq box29512_11_gram141_run (by decide +kernel)

private def box29512_11_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_11_gram140_right.bind (run row29512Orientation.signs 29 0x96b797b696b797b696b797b696b797b696b797b696b797b696b797b696b776849681648161a561849781a651a140648776847184a08464818140))).map Grid.toRows)
private def box29512_11_gram142_run0 : Option (Grid 12) := box29512_11_gram142_run0Rows.map Grid.ofRows
private theorem box29512_11_gram142_run0_eq : (box29512_11_gram140_right.bind (run row29512Orientation.signs 29 0x96b797b696b797b696b797b696b797b696b797b696b797b696b797b696b776849681648161a561849781a651a140648776847184a08464818140)) = box29512_11_gram142_run0 := by decide +kernel

private theorem box29512_11_gram142_run : box29512_11_gram140_right.bind (run row29512Orientation.signs 29 0x96b797b696b797b696b797b696b797b696b797b696b797b696b797b696b776849681648161a561849781a651a140648776847184a08464818140) = box29512_11_gram142_run0 :=
  box29512_11_gram142_run0_eq

private def box29512_11_gram142_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_11_gram142_run0 0 0 4 8 (-65467095571232) false).map Grid.toRows)
private def box29512_11_gram142_left : Option (Grid 12) := box29512_11_gram142_leftRows.map Grid.ofRows
private theorem box29512_11_gram142_left_eq : splitChild? row29512Orientation.signs box29512_11_gram142_run0 0 0 4 8 (-65467095571232) false = box29512_11_gram142_left := by decide +kernel

private def box29512_11_gram142_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_11_gram142_run0 0 0 4 8 (-65467095571232) true).map Grid.toRows)
private def box29512_11_gram142_right : Option (Grid 12) := box29512_11_gram142_rightRows.map Grid.ofRows
private theorem box29512_11_gram142_right_eq : splitChild? row29512Orientation.signs box29512_11_gram142_run0 0 0 4 8 (-65467095571232) true = box29512_11_gram142_right := by decide +kernel

private def box29512_11_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_11_gram142_left.bind (run row29512Orientation.signs 12 0x76b996b797b676849781968161a5a1847184918383408140))).map Grid.toRows)
private def box29512_11_gram143_run0 : Option (Grid 12) := box29512_11_gram143_run0Rows.map Grid.ofRows
private theorem box29512_11_gram143_run0_eq : (box29512_11_gram142_left.bind (run row29512Orientation.signs 12 0x76b996b797b676849781968161a5a1847184918383408140)) = box29512_11_gram143_run0 := by decide +kernel

private theorem box29512_11_gram143_run : box29512_11_gram142_left.bind (run row29512Orientation.signs 12 0x76b996b797b676849781968161a5a1847184918383408140) = box29512_11_gram143_run0 :=
  box29512_11_gram143_run0_eq

def box29512_11_gram143 : Tree 12 := .close 12 0x76b996b797b676849781968161a5a1847184918383408140
private theorem box29512_11_gram143_checked : box29512_11_gram143.checkToFrom row29512Orientation.signs (fun _ => false) box29512_11_gram142_left = true :=
  Tree.checkToFrom_close_eq box29512_11_gram143_run (by decide +kernel)

private def box29512_11_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_11_gram142_right.bind (run row29512Orientation.signs 14 0x876176b996b797b661a57684a1847184618497819681648187408140))).map Grid.toRows)
private def box29512_11_gram144_run0 : Option (Grid 12) := box29512_11_gram144_run0Rows.map Grid.ofRows
private theorem box29512_11_gram144_run0_eq : (box29512_11_gram142_right.bind (run row29512Orientation.signs 14 0x876176b996b797b661a57684a1847184618497819681648187408140)) = box29512_11_gram144_run0 := by decide +kernel

private theorem box29512_11_gram144_run : box29512_11_gram142_right.bind (run row29512Orientation.signs 14 0x876176b996b797b661a57684a1847184618497819681648187408140) = box29512_11_gram144_run0 :=
  box29512_11_gram144_run0_eq

def box29512_11_gram144 : Tree 12 := .close 14 0x876176b996b797b661a57684a1847184618497819681648187408140
private theorem box29512_11_gram144_checked : box29512_11_gram144.checkToFrom row29512Orientation.signs (fun _ => false) box29512_11_gram142_right = true :=
  Tree.checkToFrom_close_eq box29512_11_gram144_run (by decide +kernel)

def box29512_11_gram142 : Tree 12 := .split 29 0x96b797b696b797b696b797b696b797b696b797b696b797b696b797b696b776849681648161a561849781a651a140648776847184a08464818140 4 8 (-65467095571232) box29512_11_gram143 box29512_11_gram144
private theorem box29512_11_gram142_checked : box29512_11_gram142.checkToFrom row29512Orientation.signs (fun _ => false) box29512_11_gram140_right = true :=
  Tree.checkToFrom_split_eq box29512_11_gram142_run box29512_11_gram142_left_eq box29512_11_gram142_right_eq box29512_11_gram143_checked box29512_11_gram144_checked

def box29512_11_gram140 : Tree 12 := .split 12 0x648761a5a184a074a1876187a78476818740874242808140 0 8 (197058799953022) box29512_11_gram141 box29512_11_gram142
private theorem box29512_11_gram140_checked : box29512_11_gram140.checkToFrom row29512Orientation.signs (fun _ => false) box29512_11_gram139_left = true :=
  Tree.checkToFrom_split_eq box29512_11_gram140_run box29512_11_gram140_left_eq box29512_11_gram140_right_eq box29512_11_gram141_checked box29512_11_gram142_checked

private def box29512_11_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_11_gram139_right.bind (run row29512Orientation.signs 20 0x96b776846184648776846481648761a5a18497816481a1876187a784718476818740874242808140))).map Grid.toRows)
private def box29512_11_gram145_run0 : Option (Grid 12) := box29512_11_gram145_run0Rows.map Grid.ofRows
private theorem box29512_11_gram145_run0_eq : (box29512_11_gram139_right.bind (run row29512Orientation.signs 20 0x96b776846184648776846481648761a5a18497816481a1876187a784718476818740874242808140)) = box29512_11_gram145_run0 := by decide +kernel

private theorem box29512_11_gram145_run : box29512_11_gram139_right.bind (run row29512Orientation.signs 20 0x96b776846184648776846481648761a5a18497816481a1876187a784718476818740874242808140) = box29512_11_gram145_run0 :=
  box29512_11_gram145_run0_eq

private def box29512_11_gram145_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_11_gram145_run0 0 0 0 8 (197058799953022) false).map Grid.toRows)
private def box29512_11_gram145_left : Option (Grid 12) := box29512_11_gram145_leftRows.map Grid.ofRows
private theorem box29512_11_gram145_left_eq : splitChild? row29512Orientation.signs box29512_11_gram145_run0 0 0 0 8 (197058799953022) false = box29512_11_gram145_left := by decide +kernel

private def box29512_11_gram145_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_11_gram145_run0 0 0 0 8 (197058799953022) true).map Grid.toRows)
private def box29512_11_gram145_right : Option (Grid 12) := box29512_11_gram145_rightRows.map Grid.ofRows
private theorem box29512_11_gram145_right_eq : splitChild? row29512Orientation.signs box29512_11_gram145_run0 0 0 0 8 (197058799953022) true = box29512_11_gram145_right := by decide +kernel

private def box29512_11_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_11_gram145_left.bind (run row29512Orientation.signs 20 0x97b697819681768176b996b7618797b661a5a6847684a18471849143978196819481648187408140))).map Grid.toRows)
private def box29512_11_gram146_run0 : Option (Grid 12) := box29512_11_gram146_run0Rows.map Grid.ofRows
private theorem box29512_11_gram146_run0_eq : (box29512_11_gram145_left.bind (run row29512Orientation.signs 20 0x97b697819681768176b996b7618797b661a5a6847684a18471849143978196819481648187408140)) = box29512_11_gram146_run0 := by decide +kernel

private theorem box29512_11_gram146_run : box29512_11_gram145_left.bind (run row29512Orientation.signs 20 0x97b697819681768176b996b7618797b661a5a6847684a18471849143978196819481648187408140) = box29512_11_gram146_run0 :=
  box29512_11_gram146_run0_eq

def box29512_11_gram146 : Tree 12 := .close 20 0x97b697819681768176b996b7618797b661a5a6847684a18471849143978196819481648187408140
private theorem box29512_11_gram146_checked : box29512_11_gram146.checkToFrom row29512Orientation.signs (fun _ => false) box29512_11_gram145_left = true :=
  Tree.checkToFrom_close_eq box29512_11_gram146_run (by decide +kernel)

private def box29512_11_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_11_gram145_right.bind (run row29512Orientation.signs 29 0x76b996b797b6768497819681874076b996b7648797b676846184706297819681648176b996b797b661a57684a184718460849781968164818140))).map Grid.toRows)
private def box29512_11_gram147_run0 : Option (Grid 12) := box29512_11_gram147_run0Rows.map Grid.ofRows
private theorem box29512_11_gram147_run0_eq : (box29512_11_gram145_right.bind (run row29512Orientation.signs 29 0x76b996b797b6768497819681874076b996b7648797b676846184706297819681648176b996b797b661a57684a184718460849781968164818140)) = box29512_11_gram147_run0 := by decide +kernel

private theorem box29512_11_gram147_run : box29512_11_gram145_right.bind (run row29512Orientation.signs 29 0x76b996b797b6768497819681874076b996b7648797b676846184706297819681648176b996b797b661a57684a184718460849781968164818140) = box29512_11_gram147_run0 :=
  box29512_11_gram147_run0_eq

def box29512_11_gram147 : Tree 12 := .close 29 0x76b996b797b6768497819681874076b996b7648797b676846184706297819681648176b996b797b661a57684a184718460849781968164818140
private theorem box29512_11_gram147_checked : box29512_11_gram147.checkToFrom row29512Orientation.signs (fun _ => false) box29512_11_gram145_right = true :=
  Tree.checkToFrom_close_eq box29512_11_gram147_run (by decide +kernel)

def box29512_11_gram145 : Tree 12 := .split 20 0x96b776846184648776846481648761a5a18497816481a1876187a784718476818740874242808140 0 8 (197058799953022) box29512_11_gram146 box29512_11_gram147
private theorem box29512_11_gram145_checked : box29512_11_gram145.checkToFrom row29512Orientation.signs (fun _ => false) box29512_11_gram139_right = true :=
  Tree.checkToFrom_split_eq box29512_11_gram145_run box29512_11_gram145_left_eq box29512_11_gram145_right_eq box29512_11_gram146_checked box29512_11_gram147_checked

def box29512_11_gram139 : Tree 12 := .split 2 0x81308320 4 8 (-59756934833213) box29512_11_gram140 box29512_11_gram145
private theorem box29512_11_gram139_checked : box29512_11_gram139.checkToFrom row29512Orientation.signs (fun _ => false) box29512_11_gram135_right = true :=
  Tree.checkToFrom_split_eq box29512_11_gram139_run box29512_11_gram139_left_eq box29512_11_gram139_right_eq box29512_11_gram140_checked box29512_11_gram145_checked

def box29512_11_gram135 : Tree 12 := .split 0 0x0 0 8 (185896485884338) box29512_11_gram136 box29512_11_gram139
private theorem box29512_11_gram135_checked : box29512_11_gram135.checkToFrom row29512Orientation.signs (fun _ => false) box29512_11_gram134_left = true :=
  Tree.checkToFrom_split_eq box29512_11_gram135_run box29512_11_gram135_left_eq box29512_11_gram135_right_eq box29512_11_gram136_checked box29512_11_gram139_checked

private def box29512_11_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_11_gram134_right.bind (run row29512Orientation.signs 4 0x50a3a37464a8a784))).map Grid.toRows)
private def box29512_11_gram148_run0 : Option (Grid 12) := box29512_11_gram148_run0Rows.map Grid.ofRows
private theorem box29512_11_gram148_run0_eq : (box29512_11_gram134_right.bind (run row29512Orientation.signs 4 0x50a3a37464a8a784)) = box29512_11_gram148_run0 := by decide +kernel

private theorem box29512_11_gram148_run : box29512_11_gram134_right.bind (run row29512Orientation.signs 4 0x50a3a37464a8a784) = box29512_11_gram148_run0 :=
  box29512_11_gram148_run0_eq

private def box29512_11_gram148_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_11_gram148_run0 0 0 0 8 (185896485884338) false).map Grid.toRows)
private def box29512_11_gram148_left : Option (Grid 12) := box29512_11_gram148_leftRows.map Grid.ofRows
private theorem box29512_11_gram148_left_eq : splitChild? row29512Orientation.signs box29512_11_gram148_run0 0 0 0 8 (185896485884338) false = box29512_11_gram148_left := by decide +kernel

private def box29512_11_gram148_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_11_gram148_run0 0 0 0 8 (185896485884338) true).map Grid.toRows)
private def box29512_11_gram148_right : Option (Grid 12) := box29512_11_gram148_rightRows.map Grid.ofRows
private theorem box29512_11_gram148_right_eq : splitChild? row29512Orientation.signs box29512_11_gram148_run0 0 0 0 8 (185896485884338) true = box29512_11_gram148_right := by decide +kernel

private def box29512_11_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_11_gram148_left.bind (run row29512Orientation.signs 32 0x97b6768296329781928163803280817021708640834081406310639896b764872187718483747682708260828672807297818740608464828742428081408130))).map Grid.toRows)
private def box29512_11_gram149_run0 : Option (Grid 12) := box29512_11_gram149_run0Rows.map Grid.ofRows
private theorem box29512_11_gram149_run0_eq : (box29512_11_gram148_left.bind (run row29512Orientation.signs 32 0x97b6768296329781928163803280817021708640834081406310639896b764872187718483747682708260828672807297818740608464828742428081408130)) = box29512_11_gram149_run0 := by decide +kernel

private theorem box29512_11_gram149_run : box29512_11_gram148_left.bind (run row29512Orientation.signs 32 0x97b6768296329781928163803280817021708640834081406310639896b764872187718483747682708260828672807297818740608464828742428081408130) = box29512_11_gram149_run0 :=
  box29512_11_gram149_run0_eq

def box29512_11_gram149 : Tree 12 := .close 32 0x97b6768296329781928163803280817021708640834081406310639896b764872187718483747682708260828672807297818740608464828742428081408130
private theorem box29512_11_gram149_checked : box29512_11_gram149.checkToFrom row29512Orientation.signs (fun _ => false) box29512_11_gram148_left = true :=
  Tree.checkToFrom_close_eq box29512_11_gram149_run (by decide +kernel)

private def box29512_11_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_11_gram148_right.bind (run row29512Orientation.signs 18 0xa082a284a253328042706487708483747682874087a4a740a082a284a084428081308320))).map Grid.toRows)
private def box29512_11_gram150_run0 : Option (Grid 12) := box29512_11_gram150_run0Rows.map Grid.ofRows
private theorem box29512_11_gram150_run0_eq : (box29512_11_gram148_right.bind (run row29512Orientation.signs 18 0xa082a284a253328042706487708483747682874087a4a740a082a284a084428081308320)) = box29512_11_gram150_run0 := by decide +kernel

private theorem box29512_11_gram150_run : box29512_11_gram148_right.bind (run row29512Orientation.signs 18 0xa082a284a253328042706487708483747682874087a4a740a082a284a084428081308320) = box29512_11_gram150_run0 :=
  box29512_11_gram150_run0_eq

private def box29512_11_gram150_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_11_gram150_run0 0 0 4 8 (-36916291881137) false).map Grid.toRows)
private def box29512_11_gram150_left : Option (Grid 12) := box29512_11_gram150_leftRows.map Grid.ofRows
private theorem box29512_11_gram150_left_eq : splitChild? row29512Orientation.signs box29512_11_gram150_run0 0 0 4 8 (-36916291881137) false = box29512_11_gram150_left := by decide +kernel

private def box29512_11_gram150_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_11_gram150_run0 0 0 4 8 (-36916291881137) true).map Grid.toRows)
private def box29512_11_gram150_right : Option (Grid 12) := box29512_11_gram150_rightRows.map Grid.ofRows
private theorem box29512_11_gram150_right_eq : splitChild? row29512Orientation.signs box29512_11_gram150_run0 0 0 4 8 (-36916291881137) true = box29512_11_gram150_right := by decide +kernel

private def box29512_11_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_11_gram150_left.bind (run row29512Orientation.signs 4 0x61a5a140a130a084))).map Grid.toRows)
private def box29512_11_gram151_run0 : Option (Grid 12) := box29512_11_gram151_run0Rows.map Grid.ofRows
private theorem box29512_11_gram151_run0_eq : (box29512_11_gram150_left.bind (run row29512Orientation.signs 4 0x61a5a140a130a084)) = box29512_11_gram151_run0 := by decide +kernel

private theorem box29512_11_gram151_run : box29512_11_gram150_left.bind (run row29512Orientation.signs 4 0x61a5a140a130a084) = box29512_11_gram151_run0 :=
  box29512_11_gram151_run0_eq

private def box29512_11_gram151_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_11_gram151_run0 0 0 0 8 (197058799953022) false).map Grid.toRows)
private def box29512_11_gram151_left : Option (Grid 12) := box29512_11_gram151_leftRows.map Grid.ofRows
private theorem box29512_11_gram151_left_eq : splitChild? row29512Orientation.signs box29512_11_gram151_run0 0 0 0 8 (197058799953022) false = box29512_11_gram151_left := by decide +kernel

private def box29512_11_gram151_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_11_gram151_run0 0 0 0 8 (197058799953022) true).map Grid.toRows)
private def box29512_11_gram151_right : Option (Grid 12) := box29512_11_gram151_rightRows.map Grid.ofRows
private theorem box29512_11_gram151_right_eq : splitChild? row29512Orientation.signs box29512_11_gram151_run0 0 0 0 8 (197058799953022) true = box29512_11_gram151_right := by decide +kernel

private def box29512_11_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_11_gram151_left.bind (run row29512Orientation.signs 16 0x97b697819681768196b7618761a57684a1847184914397819481648187408140))).map Grid.toRows)
private def box29512_11_gram152_run0 : Option (Grid 12) := box29512_11_gram152_run0Rows.map Grid.ofRows
private theorem box29512_11_gram152_run0_eq : (box29512_11_gram151_left.bind (run row29512Orientation.signs 16 0x97b697819681768196b7618761a57684a1847184914397819481648187408140)) = box29512_11_gram152_run0 := by decide +kernel

private theorem box29512_11_gram152_run : box29512_11_gram151_left.bind (run row29512Orientation.signs 16 0x97b697819681768196b7618761a57684a1847184914397819481648187408140) = box29512_11_gram152_run0 :=
  box29512_11_gram152_run0_eq

def box29512_11_gram152 : Tree 12 := .close 16 0x97b697819681768196b7618761a57684a1847184914397819481648187408140
private theorem box29512_11_gram152_checked : box29512_11_gram152.checkToFrom row29512Orientation.signs (fun _ => false) box29512_11_gram151_left = true :=
  Tree.checkToFrom_close_eq box29512_11_gram152_run (by decide +kernel)

private def box29512_11_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_11_gram151_right.bind (run row29512Orientation.signs 24 0x76b996b797b6968176b996b797b676849143978196819481648196b761a57684a1847184618491439781948164818140))).map Grid.toRows)
private def box29512_11_gram153_run0 : Option (Grid 12) := box29512_11_gram153_run0Rows.map Grid.ofRows
private theorem box29512_11_gram153_run0_eq : (box29512_11_gram151_right.bind (run row29512Orientation.signs 24 0x76b996b797b6968176b996b797b676849143978196819481648196b761a57684a1847184618491439781948164818140)) = box29512_11_gram153_run0 := by decide +kernel

private theorem box29512_11_gram153_run : box29512_11_gram151_right.bind (run row29512Orientation.signs 24 0x76b996b797b6968176b996b797b676849143978196819481648196b761a57684a1847184618491439781948164818140) = box29512_11_gram153_run0 :=
  box29512_11_gram153_run0_eq

def box29512_11_gram153 : Tree 12 := .close 24 0x76b996b797b6968176b996b797b676849143978196819481648196b761a57684a1847184618491439781948164818140
private theorem box29512_11_gram153_checked : box29512_11_gram153.checkToFrom row29512Orientation.signs (fun _ => false) box29512_11_gram151_right = true :=
  Tree.checkToFrom_close_eq box29512_11_gram153_run (by decide +kernel)

def box29512_11_gram151 : Tree 12 := .split 4 0x61a5a140a130a084 0 8 (197058799953022) box29512_11_gram152 box29512_11_gram153
private theorem box29512_11_gram151_checked : box29512_11_gram151.checkToFrom row29512Orientation.signs (fun _ => false) box29512_11_gram150_left = true :=
  Tree.checkToFrom_split_eq box29512_11_gram151_run box29512_11_gram151_left_eq box29512_11_gram151_right_eq box29512_11_gram152_checked box29512_11_gram153_checked

private def box29512_11_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_11_gram150_right.bind (run row29512Orientation.signs 25 0x842042a8a2535321325052a6a684a284a374504150214270217064a854a842a8218785a6a784a68471847084648187408140))).map Grid.toRows)
private def box29512_11_gram154_run0 : Option (Grid 12) := box29512_11_gram154_run0Rows.map Grid.ofRows
private theorem box29512_11_gram154_run0_eq : (box29512_11_gram150_right.bind (run row29512Orientation.signs 25 0x842042a8a2535321325052a6a684a284a374504150214270217064a854a842a8218785a6a784a68471847084648187408140)) = box29512_11_gram154_run0 := by decide +kernel

private theorem box29512_11_gram154_run : box29512_11_gram150_right.bind (run row29512Orientation.signs 25 0x842042a8a2535321325052a6a684a284a374504150214270217064a854a842a8218785a6a784a68471847084648187408140) = box29512_11_gram154_run0 :=
  box29512_11_gram154_run0_eq

def box29512_11_gram154 : Tree 12 := .close 25 0x842042a8a2535321325052a6a684a284a374504150214270217064a854a842a8218785a6a784a68471847084648187408140
private theorem box29512_11_gram154_checked : box29512_11_gram154.checkToFrom row29512Orientation.signs (fun _ => false) box29512_11_gram150_right = true :=
  Tree.checkToFrom_close_eq box29512_11_gram154_run (by decide +kernel)

def box29512_11_gram150 : Tree 12 := .split 18 0xa082a284a253328042706487708483747682874087a4a740a082a284a084428081308320 4 8 (-36916291881137) box29512_11_gram151 box29512_11_gram154
private theorem box29512_11_gram150_checked : box29512_11_gram150.checkToFrom row29512Orientation.signs (fun _ => false) box29512_11_gram148_right = true :=
  Tree.checkToFrom_split_eq box29512_11_gram150_run box29512_11_gram150_left_eq box29512_11_gram150_right_eq box29512_11_gram151_checked box29512_11_gram154_checked

def box29512_11_gram148 : Tree 12 := .split 4 0x50a3a37464a8a784 0 8 (185896485884338) box29512_11_gram149 box29512_11_gram150
private theorem box29512_11_gram148_checked : box29512_11_gram148.checkToFrom row29512Orientation.signs (fun _ => false) box29512_11_gram134_right = true :=
  Tree.checkToFrom_split_eq box29512_11_gram148_run box29512_11_gram148_left_eq box29512_11_gram148_right_eq box29512_11_gram149_checked box29512_11_gram150_checked

def box29512_11_gram134 : Tree 12 := .split 0 0x0 4 8 (-48336613357175) box29512_11_gram135 box29512_11_gram148
private theorem box29512_11_gram134_checked : box29512_11_gram134.checkToFrom row29512Orientation.signs (fun _ => false) box29512_11_gram130_right = true :=
  Tree.checkToFrom_split_eq box29512_11_gram134_run box29512_11_gram134_left_eq box29512_11_gram134_right_eq box29512_11_gram135_checked box29512_11_gram148_checked

def box29512_11_gram130 : Tree 12 := .split 0 0x0 0 8 (163571857746970) box29512_11_gram131 box29512_11_gram134
theorem box29512_11_gram130_checked : box29512_11_gram130.checkToFrom row29512Orientation.signs (fun _ => false) box29512_11_gram54_right = true :=
  Tree.checkToFrom_split_eq box29512_11_gram130_run box29512_11_gram130_left_eq box29512_11_gram130_right_eq box29512_11_gram131_checked box29512_11_gram134_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
