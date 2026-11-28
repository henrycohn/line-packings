module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29512Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29512Box14.Bounds

/-! # Gram checks for row 29512 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box29512_14_gram193_run : box29512_14_gram192_left.bind (run row29512Orientation.signs 0 0x0) = box29512_14_gram192_left :=
  run_from_zero row29512Orientation.signs 0 box29512_14_gram192_left

private def box29512_14_gram193_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_14_gram192_left 0 0 0 8 (187252933878527) false).map Grid.toRows)
private def box29512_14_gram193_left : Option (Grid 12) := box29512_14_gram193_leftRows.map Grid.ofRows
private theorem box29512_14_gram193_left_eq : splitChild? row29512Orientation.signs box29512_14_gram192_left 0 0 0 8 (187252933878527) false = box29512_14_gram193_left := by decide +kernel

private def box29512_14_gram193_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_14_gram192_left 0 0 0 8 (187252933878527) true).map Grid.toRows)
private def box29512_14_gram193_right : Option (Grid 12) := box29512_14_gram193_rightRows.map Grid.ofRows
private theorem box29512_14_gram193_right_eq : splitChild? row29512Orientation.signs box29512_14_gram192_left 0 0 0 8 (187252933878527) true = box29512_14_gram193_right := by decide +kernel

private def box29512_14_gram194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_14_gram193_left.bind (run row29512Orientation.signs 9 0xa082a685a284a25387424280328083408130))).map Grid.toRows)
private def box29512_14_gram194_run0 : Option (Grid 12) := box29512_14_gram194_run0Rows.map Grid.ofRows
private theorem box29512_14_gram194_run0_eq : (box29512_14_gram193_left.bind (run row29512Orientation.signs 9 0xa082a685a284a25387424280328083408130)) = box29512_14_gram194_run0 := by decide +kernel

private theorem box29512_14_gram194_run : box29512_14_gram193_left.bind (run row29512Orientation.signs 9 0xa082a685a284a25387424280328083408130) = box29512_14_gram194_run0 :=
  box29512_14_gram194_run0_eq

private def box29512_14_gram194_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_14_gram194_run0 0 0 4 8 (-62631685911922) false).map Grid.toRows)
private def box29512_14_gram194_left : Option (Grid 12) := box29512_14_gram194_leftRows.map Grid.ofRows
private theorem box29512_14_gram194_left_eq : splitChild? row29512Orientation.signs box29512_14_gram194_run0 0 0 4 8 (-62631685911922) false = box29512_14_gram194_left := by decide +kernel

private def box29512_14_gram194_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_14_gram194_run0 0 0 4 8 (-62631685911922) true).map Grid.toRows)
private def box29512_14_gram194_right : Option (Grid 12) := box29512_14_gram194_rightRows.map Grid.ofRows
private theorem box29512_14_gram194_right_eq : splitChild? row29512Orientation.signs box29512_14_gram194_run0 0 0 4 8 (-62631685911922) true = box29512_14_gram194_right := by decide +kernel

private def box29512_14_gram195_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_14_gram194_left.bind (run row29512Orientation.signs 32 0xb19696b49684b193b1439143867287b1b891b4819481b37194317340b39891b7b197b48764876187b165768471847084b374947397b187b1b891b581b481b8718571b497b197618775b685a6b165768497b1b891b58194816481b871a651b1976487618785a661a5b16597b1b8919781a651a140b198b586b16585a481a4768454a354a1b8916481b871b586b18661a5b165b871a651a341a041b586b18661a5b165a16585a481a454a1b891b871a651a340a14064876187b586b18661a5b165a16585a481a4768454a354a1b8916481b871a651a341a04164876187b586b18661a5b165a16585a47684b86454a354a16481a651a340a14064876187b58661a585a4768454a16481a651a04161a5a165a18454a36487a1876187a685a7847184a08476828532874083408140))).map Grid.toRows)
private def box29512_14_gram195_run0 : Option (Grid 12) := box29512_14_gram195_run0Rows.map Grid.ofRows
private theorem box29512_14_gram195_run0_eq : (box29512_14_gram194_left.bind (run row29512Orientation.signs 32 0xb19696b49684b193b1439143867287b1b891b4819481b37194317340b39891b7b197b48764876187b165768471847084b374947397b187b1b891b581b481b8718571b497b197618775b685a6b165768497b1b891b58194816481b871a651b1976487618785a661a5b16597b1b8919781a651a140b198b586b16585a481a4768454a354a1b8916481b871b586b18661a5b165b871a651a341a041b586b18661a5b165a16585a481a454a1b891b871a651a340a14064876187b586b18661a5b165a16585a481a4768454a354a1b8916481b871a651a341a04164876187b586b18661a5b165a16585a47684b86454a354a16481a651a340a14064876187b58661a585a4768454a16481a651a04161a5a165a18454a36487a1876187a685a7847184a08476828532874083408140)) = box29512_14_gram195_run0 := by decide +kernel

private def box29512_14_gram195_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_14_gram195_run0.bind (run row29512Orientation.signs 32 0xb19696b49684b193b1439143867287b1b891b4819481b37194317340b39891b7b197b48764876187b165768471847084b374947397b187b1b891b581b481b8718571b497b197618775b685a6b165768497b1b891b58194816481b871a651b1976487618785a661a5b16597b1b8919781a651a140b198b586b16585a481a4768454a354a1b8916481b871b586b18661a5b165b871a651a341a041b586b18661a5b165a16585a481a454a1b891b871a651a340a14064876187b586b18661a5b165a16585a481a4768454a354a1b8916481b871a651a341a04164876187b586b18661a5b165a16585a47684b864))).map Grid.toRows)
private def box29512_14_gram195_run32 : Option (Grid 12) := box29512_14_gram195_run32Rows.map Grid.ofRows
private theorem box29512_14_gram195_run32_eq : (box29512_14_gram195_run0.bind (run row29512Orientation.signs 32 0xb19696b49684b193b1439143867287b1b891b4819481b37194317340b39891b7b197b48764876187b165768471847084b374947397b187b1b891b581b481b8718571b497b197618775b685a6b165768497b1b891b58194816481b871a651b1976487618785a661a5b16597b1b8919781a651a140b198b586b16585a481a4768454a354a1b8916481b871b586b18661a5b165b871a651a341a041b586b18661a5b165a16585a481a454a1b891b871a651a340a14064876187b586b18661a5b165a16585a481a4768454a354a1b8916481b871a651a341a04164876187b586b18661a5b165a16585a47684b864)) = box29512_14_gram195_run32 := by decide +kernel

private def box29512_14_gram195_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_14_gram195_run32.bind (run row29512Orientation.signs 32 0xb19696b49684b193b1439143867287b1b891b4819481b37194317340b39891b7b197b48764876187b165768471847084b374947397b187b1b891b581b481b8718571b497b197618775b685a6b165768497b1b891b58194816481b871a651b1976487618785a661a5b16597b1b8919781a651a140b198b586b16585a481a4768454a354a1b8916481b871b586b18661a5b165b871a651a341a041b586b18661a5b165a16585a481a454a1b891))).map Grid.toRows)
private def box29512_14_gram195_run64 : Option (Grid 12) := box29512_14_gram195_run64Rows.map Grid.ofRows
private theorem box29512_14_gram195_run64_eq : (box29512_14_gram195_run32.bind (run row29512Orientation.signs 32 0xb19696b49684b193b1439143867287b1b891b4819481b37194317340b39891b7b197b48764876187b165768471847084b374947397b187b1b891b581b481b8718571b497b197618775b685a6b165768497b1b891b58194816481b871a651b1976487618785a661a5b16597b1b8919781a651a140b198b586b16585a481a4768454a354a1b8916481b871b586b18661a5b165b871a651a341a041b586b18661a5b165a16585a481a454a1b891)) = box29512_14_gram195_run64 := by decide +kernel

private def box29512_14_gram195_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_14_gram195_run64.bind (run row29512Orientation.signs 32 0xb19696b49684b193b1439143867287b1b891b4819481b37194317340b39891b7b197b48764876187b165768471847084b374947397b187b1b891b581b481b8718571b497b197618775b685a6b165768497b1b891b58194816481b871a651b1976487618785a661a5b16597b1))).map Grid.toRows)
private def box29512_14_gram195_run96 : Option (Grid 12) := box29512_14_gram195_run96Rows.map Grid.ofRows
private theorem box29512_14_gram195_run96_eq : (box29512_14_gram195_run64.bind (run row29512Orientation.signs 32 0xb19696b49684b193b1439143867287b1b891b4819481b37194317340b39891b7b197b48764876187b165768471847084b374947397b187b1b891b581b481b8718571b497b197618775b685a6b165768497b1b891b58194816481b871a651b1976487618785a661a5b16597b1)) = box29512_14_gram195_run96 := by decide +kernel

private def box29512_14_gram195_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_14_gram195_run96.bind (run row29512Orientation.signs 22 0xb19696b49684b193b1439143867287b1b891b4819481b37194317340b39891b7b197b48764876187b1657684))).map Grid.toRows)
private def box29512_14_gram195_run128 : Option (Grid 12) := box29512_14_gram195_run128Rows.map Grid.ofRows
private theorem box29512_14_gram195_run128_eq : (box29512_14_gram195_run96.bind (run row29512Orientation.signs 22 0xb19696b49684b193b1439143867287b1b891b4819481b37194317340b39891b7b197b48764876187b1657684)) = box29512_14_gram195_run128 := by decide +kernel

private theorem box29512_14_gram195_run : box29512_14_gram194_left.bind (run row29512Orientation.signs 150 0xb19696b49684b193b1439143867287b1b891b4819481b37194317340b39891b7b197b48764876187b165768471847084b374947397b187b1b891b581b481b8718571b497b197618775b685a6b165768497b1b891b58194816481b871a651b1976487618785a661a5b16597b1b8919781a651a140b198b586b16585a481a4768454a354a1b8916481b871b586b18661a5b165b871a651a341a041b586b18661a5b165a16585a481a454a1b891b871a651a340a14064876187b586b18661a5b165a16585a481a4768454a354a1b8916481b871a651a341a04164876187b586b18661a5b165a16585a47684b86454a354a16481a651a340a14064876187b58661a585a4768454a16481a651a04161a5a165a18454a36487a1876187a685a7847184a08476828532874083408140) = box29512_14_gram195_run128 :=
  run_from_eq row29512Orientation.signs 32 118 0xb19696b49684b193b1439143867287b1b891b4819481b37194317340b39891b7b197b48764876187b165768471847084b374947397b187b1b891b581b481b8718571b497b197618775b685a6b165768497b1b891b58194816481b871a651b1976487618785a661a5b16597b1b8919781a651a140b198b586b16585a481a4768454a354a1b8916481b871b586b18661a5b165b871a651a341a041b586b18661a5b165a16585a481a454a1b891b871a651a340a14064876187b586b18661a5b165a16585a481a4768454a354a1b8916481b871a651a341a04164876187b586b18661a5b165a16585a47684b86454a354a16481a651a340a14064876187b58661a585a4768454a16481a651a04161a5a165a18454a36487a1876187a685a7847184a08476828532874083408140 box29512_14_gram195_run0_eq (run_from_eq row29512Orientation.signs 32 86 0xb19696b49684b193b1439143867287b1b891b4819481b37194317340b39891b7b197b48764876187b165768471847084b374947397b187b1b891b581b481b8718571b497b197618775b685a6b165768497b1b891b58194816481b871a651b1976487618785a661a5b16597b1b8919781a651a140b198b586b16585a481a4768454a354a1b8916481b871b586b18661a5b165b871a651a341a041b586b18661a5b165a16585a481a454a1b891b871a651a340a14064876187b586b18661a5b165a16585a481a4768454a354a1b8916481b871a651a341a04164876187b586b18661a5b165a16585a47684b864 box29512_14_gram195_run32_eq (run_from_eq row29512Orientation.signs 32 54 0xb19696b49684b193b1439143867287b1b891b4819481b37194317340b39891b7b197b48764876187b165768471847084b374947397b187b1b891b581b481b8718571b497b197618775b685a6b165768497b1b891b58194816481b871a651b1976487618785a661a5b16597b1b8919781a651a140b198b586b16585a481a4768454a354a1b8916481b871b586b18661a5b165b871a651a341a041b586b18661a5b165a16585a481a454a1b891 box29512_14_gram195_run64_eq (run_from_eq row29512Orientation.signs 32 22 0xb19696b49684b193b1439143867287b1b891b4819481b37194317340b39891b7b197b48764876187b165768471847084b374947397b187b1b891b581b481b8718571b497b197618775b685a6b165768497b1b891b58194816481b871a651b1976487618785a661a5b16597b1 box29512_14_gram195_run96_eq (box29512_14_gram195_run128_eq))))

def box29512_14_gram195 : Tree 12 := .close 150 0xb19696b49684b193b1439143867287b1b891b4819481b37194317340b39891b7b197b48764876187b165768471847084b374947397b187b1b891b581b481b8718571b497b197618775b685a6b165768497b1b891b58194816481b871a651b1976487618785a661a5b16597b1b8919781a651a140b198b586b16585a481a4768454a354a1b8916481b871b586b18661a5b165b871a651a341a041b586b18661a5b165a16585a481a454a1b891b871a651a340a14064876187b586b18661a5b165a16585a481a4768454a354a1b8916481b871a651a341a04164876187b586b18661a5b165a16585a47684b86454a354a16481a651a340a14064876187b58661a585a4768454a16481a651a04161a5a165a18454a36487a1876187a685a7847184a08476828532874083408140
private theorem box29512_14_gram195_checked : box29512_14_gram195.checkToFrom row29512Orientation.signs (fun _ => false) box29512_14_gram194_left = true :=
  Tree.checkToFrom_close_eq box29512_14_gram195_run (by decide +kernel)

private def box29512_14_gram196_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_14_gram194_right.bind (run row29512Orientation.signs 32 0x91b7b165914397819481b521b197b276b16581a4947397b17681b18661a5b165a1659781a1406187b58685a481a454a176815261a04161a5a165a18421707340a18761872187a7847184a0847084768287408140))).map Grid.toRows)
private def box29512_14_gram196_run0 : Option (Grid 12) := box29512_14_gram196_run0Rows.map Grid.ofRows
private theorem box29512_14_gram196_run0_eq : (box29512_14_gram194_right.bind (run row29512Orientation.signs 32 0x91b7b165914397819481b521b197b276b16581a4947397b17681b18661a5b165a1659781a1406187b58685a481a454a176815261a04161a5a165a18421707340a18761872187a7847184a0847084768287408140)) = box29512_14_gram196_run0 := by decide +kernel

private def box29512_14_gram196_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_14_gram196_run0.bind (run row29512Orientation.signs 10 0x91b7b165914397819481b521b197b276b16581a4))).map Grid.toRows)
private def box29512_14_gram196_run32 : Option (Grid 12) := box29512_14_gram196_run32Rows.map Grid.ofRows
private theorem box29512_14_gram196_run32_eq : (box29512_14_gram196_run0.bind (run row29512Orientation.signs 10 0x91b7b165914397819481b521b197b276b16581a4)) = box29512_14_gram196_run32 := by decide +kernel

private theorem box29512_14_gram196_run : box29512_14_gram194_right.bind (run row29512Orientation.signs 42 0x91b7b165914397819481b521b197b276b16581a4947397b17681b18661a5b165a1659781a1406187b58685a481a454a176815261a04161a5a165a18421707340a18761872187a7847184a0847084768287408140) = box29512_14_gram196_run32 :=
  run_from_eq row29512Orientation.signs 32 10 0x91b7b165914397819481b521b197b276b16581a4947397b17681b18661a5b165a1659781a1406187b58685a481a454a176815261a04161a5a165a18421707340a18761872187a7847184a0847084768287408140 box29512_14_gram196_run0_eq (box29512_14_gram196_run32_eq)

def box29512_14_gram196 : Tree 12 := .close 42 0x91b7b165914397819481b521b197b276b16581a4947397b17681b18661a5b165a1659781a1406187b58685a481a454a176815261a04161a5a165a18421707340a18761872187a7847184a0847084768287408140
private theorem box29512_14_gram196_checked : box29512_14_gram196.checkToFrom row29512Orientation.signs (fun _ => false) box29512_14_gram194_right = true :=
  Tree.checkToFrom_close_eq box29512_14_gram196_run (by decide +kernel)

def box29512_14_gram194 : Tree 12 := .split 9 0xa082a685a284a25387424280328083408130 4 8 (-62631685911922) box29512_14_gram195 box29512_14_gram196
private theorem box29512_14_gram194_checked : box29512_14_gram194.checkToFrom row29512Orientation.signs (fun _ => false) box29512_14_gram193_left = true :=
  Tree.checkToFrom_split_eq box29512_14_gram194_run box29512_14_gram194_left_eq box29512_14_gram194_right_eq box29512_14_gram195_checked box29512_14_gram196_checked

private def box29512_14_gram197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_14_gram193_right.bind (run row29512Orientation.signs 1 0x8320))).map Grid.toRows)
private def box29512_14_gram197_run0 : Option (Grid 12) := box29512_14_gram197_run0Rows.map Grid.ofRows
private theorem box29512_14_gram197_run0_eq : (box29512_14_gram193_right.bind (run row29512Orientation.signs 1 0x8320)) = box29512_14_gram197_run0 := by decide +kernel

private theorem box29512_14_gram197_run : box29512_14_gram193_right.bind (run row29512Orientation.signs 1 0x8320) = box29512_14_gram197_run0 :=
  box29512_14_gram197_run0_eq

private def box29512_14_gram197_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_14_gram197_run0 0 0 4 8 (-62631685911922) false).map Grid.toRows)
private def box29512_14_gram197_left : Option (Grid 12) := box29512_14_gram197_leftRows.map Grid.ofRows
private theorem box29512_14_gram197_left_eq : splitChild? row29512Orientation.signs box29512_14_gram197_run0 0 0 4 8 (-62631685911922) false = box29512_14_gram197_left := by decide +kernel

private def box29512_14_gram197_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_14_gram197_run0 0 0 4 8 (-62631685911922) true).map Grid.toRows)
private def box29512_14_gram197_right : Option (Grid 12) := box29512_14_gram197_rightRows.map Grid.ofRows
private theorem box29512_14_gram197_right_eq : splitChild? row29512Orientation.signs box29512_14_gram197_run0 0 0 4 8 (-62631685911922) true = box29512_14_gram197_right := by decide +kernel

private def box29512_14_gram198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_14_gram197_left.bind (run row29512Orientation.signs 2 0x87424280))).map Grid.toRows)
private def box29512_14_gram198_run0 : Option (Grid 12) := box29512_14_gram198_run0Rows.map Grid.ofRows
private theorem box29512_14_gram198_run0_eq : (box29512_14_gram197_left.bind (run row29512Orientation.signs 2 0x87424280)) = box29512_14_gram198_run0 := by decide +kernel

private theorem box29512_14_gram198_run : box29512_14_gram197_left.bind (run row29512Orientation.signs 2 0x87424280) = box29512_14_gram198_run0 :=
  box29512_14_gram198_run0_eq

private def box29512_14_gram198_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_14_gram198_run0 0 0 0 8 (198291177810516) false).map Grid.toRows)
private def box29512_14_gram198_left : Option (Grid 12) := box29512_14_gram198_leftRows.map Grid.ofRows
private theorem box29512_14_gram198_left_eq : splitChild? row29512Orientation.signs box29512_14_gram198_run0 0 0 0 8 (198291177810516) false = box29512_14_gram198_left := by decide +kernel

private def box29512_14_gram198_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_14_gram198_run0 0 0 0 8 (198291177810516) true).map Grid.toRows)
private def box29512_14_gram198_right : Option (Grid 12) := box29512_14_gram198_rightRows.map Grid.ofRows
private theorem box29512_14_gram198_right_eq : splitChild? row29512Orientation.signs box29512_14_gram198_run0 0 0 0 8 (198291177810516) true = box29512_14_gram198_right := by decide +kernel

private def box29512_14_gram199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_14_gram198_left.bind (run row29512Orientation.signs 11 0x648761a5a184a1876187a685a7847681874081408130))).map Grid.toRows)
private def box29512_14_gram199_run0 : Option (Grid 12) := box29512_14_gram199_run0Rows.map Grid.ofRows
private theorem box29512_14_gram199_run0_eq : (box29512_14_gram198_left.bind (run row29512Orientation.signs 11 0x648761a5a184a1876187a685a7847681874081408130)) = box29512_14_gram199_run0 := by decide +kernel

private theorem box29512_14_gram199_run : box29512_14_gram198_left.bind (run row29512Orientation.signs 11 0x648761a5a184a1876187a685a7847681874081408130) = box29512_14_gram199_run0 :=
  box29512_14_gram199_run0_eq

private def box29512_14_gram199_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_14_gram199_run0 0 0 4 8 (-68273906520791) false).map Grid.toRows)
private def box29512_14_gram199_left : Option (Grid 12) := box29512_14_gram199_leftRows.map Grid.ofRows
private theorem box29512_14_gram199_left_eq : splitChild? row29512Orientation.signs box29512_14_gram199_run0 0 0 4 8 (-68273906520791) false = box29512_14_gram199_left := by decide +kernel

private def box29512_14_gram199_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_14_gram199_run0 0 0 4 8 (-68273906520791) true).map Grid.toRows)
private def box29512_14_gram199_right : Option (Grid 12) := box29512_14_gram199_rightRows.map Grid.ofRows
private theorem box29512_14_gram199_right_eq : splitChild? row29512Orientation.signs box29512_14_gram199_run0 0 0 4 8 (-68273906520791) true = box29512_14_gram199_right := by decide +kernel

private def box29512_14_gram200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_14_gram199_left.bind (run row29512Orientation.signs 32 0x8671874076b996b797b676847184706287919681648176b996b797b661a57684608496816481a65196b797b661a576846184978196816481a65196b7648761a5a6847684a1847184618491839781648183408140))).map Grid.toRows)
private def box29512_14_gram200_run0 : Option (Grid 12) := box29512_14_gram200_run0Rows.map Grid.ofRows
private theorem box29512_14_gram200_run0_eq : (box29512_14_gram199_left.bind (run row29512Orientation.signs 32 0x8671874076b996b797b676847184706287919681648176b996b797b661a57684608496816481a65196b797b661a576846184978196816481a65196b7648761a5a6847684a1847184618491839781648183408140)) = box29512_14_gram200_run0 := by decide +kernel

private def box29512_14_gram200_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_14_gram200_run0.bind (run row29512Orientation.signs 10 0x8671874076b996b797b676847184706287919681))).map Grid.toRows)
private def box29512_14_gram200_run32 : Option (Grid 12) := box29512_14_gram200_run32Rows.map Grid.ofRows
private theorem box29512_14_gram200_run32_eq : (box29512_14_gram200_run0.bind (run row29512Orientation.signs 10 0x8671874076b996b797b676847184706287919681)) = box29512_14_gram200_run32 := by decide +kernel

private theorem box29512_14_gram200_run : box29512_14_gram199_left.bind (run row29512Orientation.signs 42 0x8671874076b996b797b676847184706287919681648176b996b797b661a57684608496816481a65196b797b661a576846184978196816481a65196b7648761a5a6847684a1847184618491839781648183408140) = box29512_14_gram200_run32 :=
  run_from_eq row29512Orientation.signs 32 10 0x8671874076b996b797b676847184706287919681648176b996b797b661a57684608496816481a65196b797b661a576846184978196816481a65196b7648761a5a6847684a1847184618491839781648183408140 box29512_14_gram200_run0_eq (box29512_14_gram200_run32_eq)

def box29512_14_gram200 : Tree 12 := .close 42 0x8671874076b996b797b676847184706287919681648176b996b797b661a57684608496816481a65196b797b661a576846184978196816481a65196b7648761a5a6847684a1847184618491839781648183408140
private theorem box29512_14_gram200_checked : box29512_14_gram200.checkToFrom row29512Orientation.signs (fun _ => false) box29512_14_gram199_left = true :=
  Tree.checkToFrom_close_eq box29512_14_gram200_run (by decide +kernel)

private def box29512_14_gram201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_14_gram199_right.bind (run row29512Orientation.signs 22 0x867176b996b797b6768497819681648196b76487618761a5a6847684a1847184918397816481874083408140))).map Grid.toRows)
private def box29512_14_gram201_run0 : Option (Grid 12) := box29512_14_gram201_run0Rows.map Grid.ofRows
private theorem box29512_14_gram201_run0_eq : (box29512_14_gram199_right.bind (run row29512Orientation.signs 22 0x867176b996b797b6768497819681648196b76487618761a5a6847684a1847184918397816481874083408140)) = box29512_14_gram201_run0 := by decide +kernel

private theorem box29512_14_gram201_run : box29512_14_gram199_right.bind (run row29512Orientation.signs 22 0x867176b996b797b6768497819681648196b76487618761a5a6847684a1847184918397816481874083408140) = box29512_14_gram201_run0 :=
  box29512_14_gram201_run0_eq

def box29512_14_gram201 : Tree 12 := .close 22 0x867176b996b797b6768497819681648196b76487618761a5a6847684a1847184918397816481874083408140
private theorem box29512_14_gram201_checked : box29512_14_gram201.checkToFrom row29512Orientation.signs (fun _ => false) box29512_14_gram199_right = true :=
  Tree.checkToFrom_close_eq box29512_14_gram201_run (by decide +kernel)

def box29512_14_gram199 : Tree 12 := .split 11 0x648761a5a184a1876187a685a7847681874081408130 4 8 (-68273906520791) box29512_14_gram200 box29512_14_gram201
private theorem box29512_14_gram199_checked : box29512_14_gram199.checkToFrom row29512Orientation.signs (fun _ => false) box29512_14_gram198_left = true :=
  Tree.checkToFrom_split_eq box29512_14_gram199_run box29512_14_gram199_left_eq box29512_14_gram199_right_eq box29512_14_gram200_checked box29512_14_gram201_checked

private def box29512_14_gram202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_14_gram198_right.bind (run row29512Orientation.signs 11 0xa130a084a082a284a253648287424280328083408130))).map Grid.toRows)
private def box29512_14_gram202_run0 : Option (Grid 12) := box29512_14_gram202_run0Rows.map Grid.ofRows
private theorem box29512_14_gram202_run0_eq : (box29512_14_gram198_right.bind (run row29512Orientation.signs 11 0xa130a084a082a284a253648287424280328083408130)) = box29512_14_gram202_run0 := by decide +kernel

private theorem box29512_14_gram202_run : box29512_14_gram198_right.bind (run row29512Orientation.signs 11 0xa130a084a082a284a253648287424280328083408130) = box29512_14_gram202_run0 :=
  box29512_14_gram202_run0_eq

private def box29512_14_gram202_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_14_gram202_run0 0 0 4 8 (-68273906520791) false).map Grid.toRows)
private def box29512_14_gram202_left : Option (Grid 12) := box29512_14_gram202_leftRows.map Grid.ofRows
private theorem box29512_14_gram202_left_eq : splitChild? row29512Orientation.signs box29512_14_gram202_run0 0 0 4 8 (-68273906520791) false = box29512_14_gram202_left := by decide +kernel

private def box29512_14_gram202_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_14_gram202_run0 0 0 4 8 (-68273906520791) true).map Grid.toRows)
private def box29512_14_gram202_right : Option (Grid 12) := box29512_14_gram202_rightRows.map Grid.ofRows
private theorem box29512_14_gram202_right_eq : splitChild? row29512Orientation.signs box29512_14_gram202_run0 0 0 4 8 (-68273906520791) true = box29512_14_gram202_right := by decide +kernel

private def box29512_14_gram203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_14_gram202_left.bind (run row29512Orientation.signs 4 0x768161a5a1848140))).map Grid.toRows)
private def box29512_14_gram203_run0 : Option (Grid 12) := box29512_14_gram203_run0Rows.map Grid.ofRows
private theorem box29512_14_gram203_run0_eq : (box29512_14_gram202_left.bind (run row29512Orientation.signs 4 0x768161a5a1848140)) = box29512_14_gram203_run0 := by decide +kernel

private theorem box29512_14_gram203_run : box29512_14_gram202_left.bind (run row29512Orientation.signs 4 0x768161a5a1848140) = box29512_14_gram203_run0 :=
  box29512_14_gram203_run0_eq

private def box29512_14_gram203_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_14_gram203_run0 0 0 0 8 (203810299776511) false).map Grid.toRows)
private def box29512_14_gram203_left : Option (Grid 12) := box29512_14_gram203_leftRows.map Grid.ofRows
private theorem box29512_14_gram203_left_eq : splitChild? row29512Orientation.signs box29512_14_gram203_run0 0 0 0 8 (203810299776511) false = box29512_14_gram203_left := by decide +kernel

private def box29512_14_gram203_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_14_gram203_run0 0 0 0 8 (203810299776511) true).map Grid.toRows)
private def box29512_14_gram203_right : Option (Grid 12) := box29512_14_gram203_rightRows.map Grid.ofRows
private theorem box29512_14_gram203_right_eq : splitChild? row29512Orientation.signs box29512_14_gram203_run0 0 0 0 8 (203810299776511) true = box29512_14_gram203_right := by decide +kernel

private def box29512_14_gram204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_14_gram203_left.bind (run row29512Orientation.signs 18 0x76b996b797b6768497819681648161a5a684a18471846184918364728742428083408140))).map Grid.toRows)
private def box29512_14_gram204_run0 : Option (Grid 12) := box29512_14_gram204_run0Rows.map Grid.ofRows
private theorem box29512_14_gram204_run0_eq : (box29512_14_gram203_left.bind (run row29512Orientation.signs 18 0x76b996b797b6768497819681648161a5a684a18471846184918364728742428083408140)) = box29512_14_gram204_run0 := by decide +kernel

private theorem box29512_14_gram204_run : box29512_14_gram203_left.bind (run row29512Orientation.signs 18 0x76b996b797b6768497819681648161a5a684a18471846184918364728742428083408140) = box29512_14_gram204_run0 :=
  box29512_14_gram204_run0_eq

def box29512_14_gram204 : Tree 12 := .close 18 0x76b996b797b6768497819681648161a5a684a18471846184918364728742428083408140
private theorem box29512_14_gram204_checked : box29512_14_gram204.checkToFrom row29512Orientation.signs (fun _ => false) box29512_14_gram203_left = true :=
  Tree.checkToFrom_close_eq box29512_14_gram204_run (by decide +kernel)

private def box29512_14_gram205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_14_gram203_right.bind (run row29512Orientation.signs 27 0x976176b996b797b676846184647276b996b797b6768497819681648161a5a684a1847184618491836472874264814280874083408140))).map Grid.toRows)
private def box29512_14_gram205_run0 : Option (Grid 12) := box29512_14_gram205_run0Rows.map Grid.ofRows
private theorem box29512_14_gram205_run0_eq : (box29512_14_gram203_right.bind (run row29512Orientation.signs 27 0x976176b996b797b676846184647276b996b797b6768497819681648161a5a684a1847184618491836472874264814280874083408140)) = box29512_14_gram205_run0 := by decide +kernel

private theorem box29512_14_gram205_run : box29512_14_gram203_right.bind (run row29512Orientation.signs 27 0x976176b996b797b676846184647276b996b797b6768497819681648161a5a684a1847184618491836472874264814280874083408140) = box29512_14_gram205_run0 :=
  box29512_14_gram205_run0_eq

def box29512_14_gram205 : Tree 12 := .close 27 0x976176b996b797b676846184647276b996b797b6768497819681648161a5a684a1847184618491836472874264814280874083408140
private theorem box29512_14_gram205_checked : box29512_14_gram205.checkToFrom row29512Orientation.signs (fun _ => false) box29512_14_gram203_right = true :=
  Tree.checkToFrom_close_eq box29512_14_gram205_run (by decide +kernel)

def box29512_14_gram203 : Tree 12 := .split 4 0x768161a5a1848140 0 8 (203810299776511) box29512_14_gram204 box29512_14_gram205
private theorem box29512_14_gram203_checked : box29512_14_gram203.checkToFrom row29512Orientation.signs (fun _ => false) box29512_14_gram202_left = true :=
  Tree.checkToFrom_split_eq box29512_14_gram203_run box29512_14_gram203_left_eq box29512_14_gram203_right_eq box29512_14_gram204_checked box29512_14_gram205_checked

private def box29512_14_gram206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_14_gram202_right.bind (run row29512Orientation.signs 17 0x96b77684618497816481648761a5a6847684a1847184618491836481874083408140))).map Grid.toRows)
private def box29512_14_gram206_run0 : Option (Grid 12) := box29512_14_gram206_run0Rows.map Grid.ofRows
private theorem box29512_14_gram206_run0_eq : (box29512_14_gram202_right.bind (run row29512Orientation.signs 17 0x96b77684618497816481648761a5a6847684a1847184618491836481874083408140)) = box29512_14_gram206_run0 := by decide +kernel

private theorem box29512_14_gram206_run : box29512_14_gram202_right.bind (run row29512Orientation.signs 17 0x96b77684618497816481648761a5a6847684a1847184618491836481874083408140) = box29512_14_gram206_run0 :=
  box29512_14_gram206_run0_eq

private def box29512_14_gram206_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_14_gram206_run0 0 0 0 8 (203810299776511) false).map Grid.toRows)
private def box29512_14_gram206_left : Option (Grid 12) := box29512_14_gram206_leftRows.map Grid.ofRows
private theorem box29512_14_gram206_left_eq : splitChild? row29512Orientation.signs box29512_14_gram206_run0 0 0 0 8 (203810299776511) false = box29512_14_gram206_left := by decide +kernel

private def box29512_14_gram206_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_14_gram206_run0 0 0 0 8 (203810299776511) true).map Grid.toRows)
private def box29512_14_gram206_right : Option (Grid 12) := box29512_14_gram206_rightRows.map Grid.ofRows
private theorem box29512_14_gram206_right_eq : splitChild? row29512Orientation.signs box29512_14_gram206_run0 0 0 0 8 (203810299776511) true = box29512_14_gram206_right := by decide +kernel

private def box29512_14_gram207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_14_gram206_left.bind (run row29512Orientation.signs 14 0x76b996b797b6768497819681648161a5a18471849183874083408140))).map Grid.toRows)
private def box29512_14_gram207_run0 : Option (Grid 12) := box29512_14_gram207_run0Rows.map Grid.ofRows
private theorem box29512_14_gram207_run0_eq : (box29512_14_gram206_left.bind (run row29512Orientation.signs 14 0x76b996b797b6768497819681648161a5a18471849183874083408140)) = box29512_14_gram207_run0 := by decide +kernel

private theorem box29512_14_gram207_run : box29512_14_gram206_left.bind (run row29512Orientation.signs 14 0x76b996b797b6768497819681648161a5a18471849183874083408140) = box29512_14_gram207_run0 :=
  box29512_14_gram207_run0_eq

def box29512_14_gram207 : Tree 12 := .close 14 0x76b996b797b6768497819681648161a5a18471849183874083408140
private theorem box29512_14_gram207_checked : box29512_14_gram207.checkToFrom row29512Orientation.signs (fun _ => false) box29512_14_gram206_left = true :=
  Tree.checkToFrom_close_eq box29512_14_gram207_run (by decide +kernel)

private def box29512_14_gram208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_14_gram206_right.bind (run row29512Orientation.signs 27 0x87627681867176b996b797b6768497819681648196b7648797b661a57684a18471846184918364728742978196816481428083408140))).map Grid.toRows)
private def box29512_14_gram208_run0 : Option (Grid 12) := box29512_14_gram208_run0Rows.map Grid.ofRows
private theorem box29512_14_gram208_run0_eq : (box29512_14_gram206_right.bind (run row29512Orientation.signs 27 0x87627681867176b996b797b6768497819681648196b7648797b661a57684a18471846184918364728742978196816481428083408140)) = box29512_14_gram208_run0 := by decide +kernel

private theorem box29512_14_gram208_run : box29512_14_gram206_right.bind (run row29512Orientation.signs 27 0x87627681867176b996b797b6768497819681648196b7648797b661a57684a18471846184918364728742978196816481428083408140) = box29512_14_gram208_run0 :=
  box29512_14_gram208_run0_eq

def box29512_14_gram208 : Tree 12 := .close 27 0x87627681867176b996b797b6768497819681648196b7648797b661a57684a18471846184918364728742978196816481428083408140
private theorem box29512_14_gram208_checked : box29512_14_gram208.checkToFrom row29512Orientation.signs (fun _ => false) box29512_14_gram206_right = true :=
  Tree.checkToFrom_close_eq box29512_14_gram208_run (by decide +kernel)

def box29512_14_gram206 : Tree 12 := .split 17 0x96b77684618497816481648761a5a6847684a1847184618491836481874083408140 0 8 (203810299776511) box29512_14_gram207 box29512_14_gram208
private theorem box29512_14_gram206_checked : box29512_14_gram206.checkToFrom row29512Orientation.signs (fun _ => false) box29512_14_gram202_right = true :=
  Tree.checkToFrom_split_eq box29512_14_gram206_run box29512_14_gram206_left_eq box29512_14_gram206_right_eq box29512_14_gram207_checked box29512_14_gram208_checked

def box29512_14_gram202 : Tree 12 := .split 11 0xa130a084a082a284a253648287424280328083408130 4 8 (-68273906520791) box29512_14_gram203 box29512_14_gram206
private theorem box29512_14_gram202_checked : box29512_14_gram202.checkToFrom row29512Orientation.signs (fun _ => false) box29512_14_gram198_right = true :=
  Tree.checkToFrom_split_eq box29512_14_gram202_run box29512_14_gram202_left_eq box29512_14_gram202_right_eq box29512_14_gram203_checked box29512_14_gram206_checked

def box29512_14_gram198 : Tree 12 := .split 2 0x87424280 0 8 (198291177810516) box29512_14_gram199 box29512_14_gram202
private theorem box29512_14_gram198_checked : box29512_14_gram198.checkToFrom row29512Orientation.signs (fun _ => false) box29512_14_gram197_left = true :=
  Tree.checkToFrom_split_eq box29512_14_gram198_run box29512_14_gram198_left_eq box29512_14_gram198_right_eq box29512_14_gram199_checked box29512_14_gram202_checked

private def box29512_14_gram209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_14_gram197_right.bind (run row29512Orientation.signs 5 0xa074a784874087424280))).map Grid.toRows)
private def box29512_14_gram209_run0 : Option (Grid 12) := box29512_14_gram209_run0Rows.map Grid.ofRows
private theorem box29512_14_gram209_run0_eq : (box29512_14_gram197_right.bind (run row29512Orientation.signs 5 0xa074a784874087424280)) = box29512_14_gram209_run0 := by decide +kernel

private theorem box29512_14_gram209_run : box29512_14_gram197_right.bind (run row29512Orientation.signs 5 0xa074a784874087424280) = box29512_14_gram209_run0 :=
  box29512_14_gram209_run0_eq

private def box29512_14_gram209_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_14_gram209_run0 0 0 0 8 (198291177810516) false).map Grid.toRows)
private def box29512_14_gram209_left : Option (Grid 12) := box29512_14_gram209_leftRows.map Grid.ofRows
private theorem box29512_14_gram209_left_eq : splitChild? row29512Orientation.signs box29512_14_gram209_run0 0 0 0 8 (198291177810516) false = box29512_14_gram209_left := by decide +kernel

private def box29512_14_gram209_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_14_gram209_run0 0 0 0 8 (198291177810516) true).map Grid.toRows)
private def box29512_14_gram209_right : Option (Grid 12) := box29512_14_gram209_rightRows.map Grid.ofRows
private theorem box29512_14_gram209_right_eq : splitChild? row29512Orientation.signs box29512_14_gram209_run0 0 0 0 8 (198291177810516) true = box29512_14_gram209_right := by decide +kernel

private def box29512_14_gram210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_14_gram209_left.bind (run row29512Orientation.signs 9 0x61a5a1846487a18761877184874081408130))).map Grid.toRows)
private def box29512_14_gram210_run0 : Option (Grid 12) := box29512_14_gram210_run0Rows.map Grid.ofRows
private theorem box29512_14_gram210_run0_eq : (box29512_14_gram209_left.bind (run row29512Orientation.signs 9 0x61a5a1846487a18761877184874081408130)) = box29512_14_gram210_run0 := by decide +kernel

private theorem box29512_14_gram210_run : box29512_14_gram209_left.bind (run row29512Orientation.signs 9 0x61a5a1846487a18761877184874081408130) = box29512_14_gram210_run0 :=
  box29512_14_gram210_run0_eq

private def box29512_14_gram210_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_14_gram210_run0 0 0 4 8 (-56989465303054) false).map Grid.toRows)
private def box29512_14_gram210_left : Option (Grid 12) := box29512_14_gram210_leftRows.map Grid.ofRows
private theorem box29512_14_gram210_left_eq : splitChild? row29512Orientation.signs box29512_14_gram210_run0 0 0 4 8 (-56989465303054) false = box29512_14_gram210_left := by decide +kernel

private def box29512_14_gram210_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_14_gram210_run0 0 0 4 8 (-56989465303054) true).map Grid.toRows)
private def box29512_14_gram210_right : Option (Grid 12) := box29512_14_gram210_rightRows.map Grid.ofRows
private theorem box29512_14_gram210_right_eq : splitChild? row29512Orientation.signs box29512_14_gram210_run0 0 0 4 8 (-56989465303054) true = box29512_14_gram210_right := by decide +kernel

private def box29512_14_gram211_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_14_gram210_left.bind (run row29512Orientation.signs 19 0x76b996b797b6768497819681648196b7648761a5a6847684a184718491439781948164818140))).map Grid.toRows)
private def box29512_14_gram211_run0 : Option (Grid 12) := box29512_14_gram211_run0Rows.map Grid.ofRows
private theorem box29512_14_gram211_run0_eq : (box29512_14_gram210_left.bind (run row29512Orientation.signs 19 0x76b996b797b6768497819681648196b7648761a5a6847684a184718491439781948164818140)) = box29512_14_gram211_run0 := by decide +kernel

private theorem box29512_14_gram211_run : box29512_14_gram210_left.bind (run row29512Orientation.signs 19 0x76b996b797b6768497819681648196b7648761a5a6847684a184718491439781948164818140) = box29512_14_gram211_run0 :=
  box29512_14_gram211_run0_eq

def box29512_14_gram211 : Tree 12 := .close 19 0x76b996b797b6768497819681648196b7648761a5a6847684a184718491439781948164818140
private theorem box29512_14_gram211_checked : box29512_14_gram211.checkToFrom row29512Orientation.signs (fun _ => false) box29512_14_gram210_left = true :=
  Tree.checkToFrom_close_eq box29512_14_gram211_run (by decide +kernel)

private def box29512_14_gram212_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_14_gram210_right.bind (run row29512Orientation.signs 17 0x76b996b797b6978196817681618761a5a6847684a184718491439481648187408140))).map Grid.toRows)
private def box29512_14_gram212_run0 : Option (Grid 12) := box29512_14_gram212_run0Rows.map Grid.ofRows
private theorem box29512_14_gram212_run0_eq : (box29512_14_gram210_right.bind (run row29512Orientation.signs 17 0x76b996b797b6978196817681618761a5a6847684a184718491439481648187408140)) = box29512_14_gram212_run0 := by decide +kernel

private theorem box29512_14_gram212_run : box29512_14_gram210_right.bind (run row29512Orientation.signs 17 0x76b996b797b6978196817681618761a5a6847684a184718491439481648187408140) = box29512_14_gram212_run0 :=
  box29512_14_gram212_run0_eq

def box29512_14_gram212 : Tree 12 := .close 17 0x76b996b797b6978196817681618761a5a6847684a184718491439481648187408140
private theorem box29512_14_gram212_checked : box29512_14_gram212.checkToFrom row29512Orientation.signs (fun _ => false) box29512_14_gram210_right = true :=
  Tree.checkToFrom_close_eq box29512_14_gram212_run (by decide +kernel)

def box29512_14_gram210 : Tree 12 := .split 9 0x61a5a1846487a18761877184874081408130 4 8 (-56989465303054) box29512_14_gram211 box29512_14_gram212
private theorem box29512_14_gram210_checked : box29512_14_gram210.checkToFrom row29512Orientation.signs (fun _ => false) box29512_14_gram209_left = true :=
  Tree.checkToFrom_split_eq box29512_14_gram210_run box29512_14_gram210_left_eq box29512_14_gram210_right_eq box29512_14_gram211_checked box29512_14_gram212_checked

private def box29512_14_gram213_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_14_gram209_right.bind (run row29512Orientation.signs 6 0x7681a1307184a08481408130))).map Grid.toRows)
private def box29512_14_gram213_run0 : Option (Grid 12) := box29512_14_gram213_run0Rows.map Grid.ofRows
private theorem box29512_14_gram213_run0_eq : (box29512_14_gram209_right.bind (run row29512Orientation.signs 6 0x7681a1307184a08481408130)) = box29512_14_gram213_run0 := by decide +kernel

private theorem box29512_14_gram213_run : box29512_14_gram209_right.bind (run row29512Orientation.signs 6 0x7681a1307184a08481408130) = box29512_14_gram213_run0 :=
  box29512_14_gram213_run0_eq

private def box29512_14_gram213_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_14_gram213_run0 0 0 4 8 (-56989465303054) false).map Grid.toRows)
private def box29512_14_gram213_left : Option (Grid 12) := box29512_14_gram213_leftRows.map Grid.ofRows
private theorem box29512_14_gram213_left_eq : splitChild? row29512Orientation.signs box29512_14_gram213_run0 0 0 4 8 (-56989465303054) false = box29512_14_gram213_left := by decide +kernel

private def box29512_14_gram213_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_14_gram213_run0 0 0 4 8 (-56989465303054) true).map Grid.toRows)
private def box29512_14_gram213_right : Option (Grid 12) := box29512_14_gram213_rightRows.map Grid.ofRows
private theorem box29512_14_gram213_right_eq : splitChild? row29512Orientation.signs box29512_14_gram213_run0 0 0 4 8 (-56989465303054) true = box29512_14_gram213_right := by decide +kernel

private def box29512_14_gram214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_14_gram213_left.bind (run row29512Orientation.signs 11 0x96b7618497817681648761a5a1847184918383408140))).map Grid.toRows)
private def box29512_14_gram214_run0 : Option (Grid 12) := box29512_14_gram214_run0Rows.map Grid.ofRows
private theorem box29512_14_gram214_run0_eq : (box29512_14_gram213_left.bind (run row29512Orientation.signs 11 0x96b7618497817681648761a5a1847184918383408140)) = box29512_14_gram214_run0 := by decide +kernel

private theorem box29512_14_gram214_run : box29512_14_gram213_left.bind (run row29512Orientation.signs 11 0x96b7618497817681648761a5a1847184918383408140) = box29512_14_gram214_run0 :=
  box29512_14_gram214_run0_eq

private def box29512_14_gram214_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_14_gram214_run0 0 0 0 8 (203810299776511) false).map Grid.toRows)
private def box29512_14_gram214_left : Option (Grid 12) := box29512_14_gram214_leftRows.map Grid.ofRows
private theorem box29512_14_gram214_left_eq : splitChild? row29512Orientation.signs box29512_14_gram214_run0 0 0 0 8 (203810299776511) false = box29512_14_gram214_left := by decide +kernel

private def box29512_14_gram214_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_14_gram214_run0 0 0 0 8 (203810299776511) true).map Grid.toRows)
private def box29512_14_gram214_right : Option (Grid 12) := box29512_14_gram214_rightRows.map Grid.ofRows
private theorem box29512_14_gram214_right_eq : splitChild? row29512Orientation.signs box29512_14_gram214_run0 0 0 0 8 (203810299776511) true = box29512_14_gram214_right := by decide +kernel

private def box29512_14_gram215_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_14_gram214_left.bind (run row29512Orientation.signs 23 0x64b996b7b49797b67684978196819481648196b7648761a5a6847684a18471846184918397816481874083408140))).map Grid.toRows)
private def box29512_14_gram215_run0 : Option (Grid 12) := box29512_14_gram215_run0Rows.map Grid.ofRows
private theorem box29512_14_gram215_run0_eq : (box29512_14_gram214_left.bind (run row29512Orientation.signs 23 0x64b996b7b49797b67684978196819481648196b7648761a5a6847684a18471846184918397816481874083408140)) = box29512_14_gram215_run0 := by decide +kernel

private theorem box29512_14_gram215_run : box29512_14_gram214_left.bind (run row29512Orientation.signs 23 0x64b996b7b49797b67684978196819481648196b7648761a5a6847684a18471846184918397816481874083408140) = box29512_14_gram215_run0 :=
  box29512_14_gram215_run0_eq

def box29512_14_gram215 : Tree 12 := .close 23 0x64b996b7b49797b67684978196819481648196b7648761a5a6847684a18471846184918397816481874083408140
private theorem box29512_14_gram215_checked : box29512_14_gram215.checkToFrom row29512Orientation.signs (fun _ => false) box29512_14_gram214_left = true :=
  Tree.checkToFrom_close_eq box29512_14_gram215_run (by decide +kernel)

private def box29512_14_gram216_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_14_gram214_right.bind (run row29512Orientation.signs 22 0x76b996b797b6768497819681648196b7648797b661a57684a184718461849183874296816481428083408140))).map Grid.toRows)
private def box29512_14_gram216_run0 : Option (Grid 12) := box29512_14_gram216_run0Rows.map Grid.ofRows
private theorem box29512_14_gram216_run0_eq : (box29512_14_gram214_right.bind (run row29512Orientation.signs 22 0x76b996b797b6768497819681648196b7648797b661a57684a184718461849183874296816481428083408140)) = box29512_14_gram216_run0 := by decide +kernel

private theorem box29512_14_gram216_run : box29512_14_gram214_right.bind (run row29512Orientation.signs 22 0x76b996b797b6768497819681648196b7648797b661a57684a184718461849183874296816481428083408140) = box29512_14_gram216_run0 :=
  box29512_14_gram216_run0_eq

def box29512_14_gram216 : Tree 12 := .close 22 0x76b996b797b6768497819681648196b7648797b661a57684a184718461849183874296816481428083408140
private theorem box29512_14_gram216_checked : box29512_14_gram216.checkToFrom row29512Orientation.signs (fun _ => false) box29512_14_gram214_right = true :=
  Tree.checkToFrom_close_eq box29512_14_gram216_run (by decide +kernel)

def box29512_14_gram214 : Tree 12 := .split 11 0x96b7618497817681648761a5a1847184918383408140 0 8 (203810299776511) box29512_14_gram215 box29512_14_gram216
private theorem box29512_14_gram214_checked : box29512_14_gram214.checkToFrom row29512Orientation.signs (fun _ => false) box29512_14_gram213_left = true :=
  Tree.checkToFrom_split_eq box29512_14_gram214_run box29512_14_gram214_left_eq box29512_14_gram214_right_eq box29512_14_gram215_checked box29512_14_gram216_checked

private def box29512_14_gram217_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_14_gram213_right.bind (run row29512Orientation.signs 32 0x903191b7b186718487b1b891b197b18697b1b891b197b18697b1b891b165b584b891b470b165b094b521b470b19797b6b094b184b891b47096b797b685a6b896b276b165b094a68496b7b49797b6b586b18685a4b06452a39681534154a096b7b49797b6768461846084b86496816481504196b764877684618454a1978194816481a340648761a5a284a18471842184b084a0849183908342803280874083408140))).map Grid.toRows)
private def box29512_14_gram217_run0 : Option (Grid 12) := box29512_14_gram217_run0Rows.map Grid.ofRows
private theorem box29512_14_gram217_run0_eq : (box29512_14_gram213_right.bind (run row29512Orientation.signs 32 0x903191b7b186718487b1b891b197b18697b1b891b197b18697b1b891b165b584b891b470b165b094b521b470b19797b6b094b184b891b47096b797b685a6b896b276b165b094a68496b7b49797b6b586b18685a4b06452a39681534154a096b7b49797b6768461846084b86496816481504196b764877684618454a1978194816481a340648761a5a284a18471842184b084a0849183908342803280874083408140)) = box29512_14_gram217_run0 := by decide +kernel

private def box29512_14_gram217_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_14_gram217_run0.bind (run row29512Orientation.signs 32 0x903191b7b186718487b1b891b197b18697b1b891b197b18697b1b891b165b584b891b470b165b094b521b470b19797b6b094b184b891b47096b797b685a6b896b276b165b094a68496b7b49797b6b586b18685a4b06452a39681534154a096b7b497))).map Grid.toRows)
private def box29512_14_gram217_run32 : Option (Grid 12) := box29512_14_gram217_run32Rows.map Grid.ofRows
private theorem box29512_14_gram217_run32_eq : (box29512_14_gram217_run0.bind (run row29512Orientation.signs 32 0x903191b7b186718487b1b891b197b18697b1b891b197b18697b1b891b165b584b891b470b165b094b521b470b19797b6b094b184b891b47096b797b685a6b896b276b165b094a68496b7b49797b6b586b18685a4b06452a39681534154a096b7b497)) = box29512_14_gram217_run32 := by decide +kernel

private def box29512_14_gram217_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_14_gram217_run32.bind (run row29512Orientation.signs 17 0x903191b7b186718487b1b891b197b18697b1b891b197b18697b1b891b165b584b891))).map Grid.toRows)
private def box29512_14_gram217_run64 : Option (Grid 12) := box29512_14_gram217_run64Rows.map Grid.ofRows
private theorem box29512_14_gram217_run64_eq : (box29512_14_gram217_run32.bind (run row29512Orientation.signs 17 0x903191b7b186718487b1b891b197b18697b1b891b197b18697b1b891b165b584b891)) = box29512_14_gram217_run64 := by decide +kernel

private theorem box29512_14_gram217_run : box29512_14_gram213_right.bind (run row29512Orientation.signs 81 0x903191b7b186718487b1b891b197b18697b1b891b197b18697b1b891b165b584b891b470b165b094b521b470b19797b6b094b184b891b47096b797b685a6b896b276b165b094a68496b7b49797b6b586b18685a4b06452a39681534154a096b7b49797b6768461846084b86496816481504196b764877684618454a1978194816481a340648761a5a284a18471842184b084a0849183908342803280874083408140) = box29512_14_gram217_run64 :=
  run_from_eq row29512Orientation.signs 32 49 0x903191b7b186718487b1b891b197b18697b1b891b197b18697b1b891b165b584b891b470b165b094b521b470b19797b6b094b184b891b47096b797b685a6b896b276b165b094a68496b7b49797b6b586b18685a4b06452a39681534154a096b7b49797b6768461846084b86496816481504196b764877684618454a1978194816481a340648761a5a284a18471842184b084a0849183908342803280874083408140 box29512_14_gram217_run0_eq (run_from_eq row29512Orientation.signs 32 17 0x903191b7b186718487b1b891b197b18697b1b891b197b18697b1b891b165b584b891b470b165b094b521b470b19797b6b094b184b891b47096b797b685a6b896b276b165b094a68496b7b49797b6b586b18685a4b06452a39681534154a096b7b497 box29512_14_gram217_run32_eq (box29512_14_gram217_run64_eq))

def box29512_14_gram217 : Tree 12 := .close 81 0x903191b7b186718487b1b891b197b18697b1b891b197b18697b1b891b165b584b891b470b165b094b521b470b19797b6b094b184b891b47096b797b685a6b896b276b165b094a68496b7b49797b6b586b18685a4b06452a39681534154a096b7b49797b6768461846084b86496816481504196b764877684618454a1978194816481a340648761a5a284a18471842184b084a0849183908342803280874083408140
private theorem box29512_14_gram217_checked : box29512_14_gram217.checkToFrom row29512Orientation.signs (fun _ => false) box29512_14_gram213_right = true :=
  Tree.checkToFrom_close_eq box29512_14_gram217_run (by decide +kernel)

def box29512_14_gram213 : Tree 12 := .split 6 0x7681a1307184a08481408130 4 8 (-56989465303054) box29512_14_gram214 box29512_14_gram217
private theorem box29512_14_gram213_checked : box29512_14_gram213.checkToFrom row29512Orientation.signs (fun _ => false) box29512_14_gram209_right = true :=
  Tree.checkToFrom_split_eq box29512_14_gram213_run box29512_14_gram213_left_eq box29512_14_gram213_right_eq box29512_14_gram214_checked box29512_14_gram217_checked

def box29512_14_gram209 : Tree 12 := .split 5 0xa074a784874087424280 0 8 (198291177810516) box29512_14_gram210 box29512_14_gram213
private theorem box29512_14_gram209_checked : box29512_14_gram209.checkToFrom row29512Orientation.signs (fun _ => false) box29512_14_gram197_right = true :=
  Tree.checkToFrom_split_eq box29512_14_gram209_run box29512_14_gram209_left_eq box29512_14_gram209_right_eq box29512_14_gram210_checked box29512_14_gram213_checked

def box29512_14_gram197 : Tree 12 := .split 1 0x8320 4 8 (-62631685911922) box29512_14_gram198 box29512_14_gram209
private theorem box29512_14_gram197_checked : box29512_14_gram197.checkToFrom row29512Orientation.signs (fun _ => false) box29512_14_gram193_right = true :=
  Tree.checkToFrom_split_eq box29512_14_gram197_run box29512_14_gram197_left_eq box29512_14_gram197_right_eq box29512_14_gram198_checked box29512_14_gram209_checked

def box29512_14_gram193 : Tree 12 := .split 0 0x0 0 8 (187252933878527) box29512_14_gram194 box29512_14_gram197
theorem box29512_14_gram193_checked : box29512_14_gram193.checkToFrom row29512Orientation.signs (fun _ => false) box29512_14_gram192_left = true :=
  Tree.checkToFrom_split_eq box29512_14_gram193_run box29512_14_gram193_left_eq box29512_14_gram193_right_eq box29512_14_gram194_checked box29512_14_gram197_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
