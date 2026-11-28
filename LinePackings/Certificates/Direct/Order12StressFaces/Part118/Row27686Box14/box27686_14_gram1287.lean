module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box14.Bounds

/-! # Gram checks for row 27686 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_14_gram1287_run : box27686_14_gram1286_left.bind (run row27686Orientation.signs 0 0x0) = box27686_14_gram1286_left :=
  run_from_zero row27686Orientation.signs 0 box27686_14_gram1286_left

private def box27686_14_gram1287_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1286_left 0 0 1 7 (-53504276493996) false).map Grid.toRows)
private def box27686_14_gram1287_left : Option (Grid 12) := box27686_14_gram1287_leftRows.map Grid.ofRows
private theorem box27686_14_gram1287_left_eq : splitChild? row27686Orientation.signs box27686_14_gram1286_left 0 0 1 7 (-53504276493996) false = box27686_14_gram1287_left := by decide +kernel

private def box27686_14_gram1287_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1286_left 0 0 1 7 (-53504276493996) true).map Grid.toRows)
private def box27686_14_gram1287_right : Option (Grid 12) := box27686_14_gram1287_rightRows.map Grid.ofRows
private theorem box27686_14_gram1287_right_eq : splitChild? row27686Orientation.signs box27686_14_gram1286_left 0 0 1 7 (-53504276493996) true = box27686_14_gram1287_right := by decide +kernel

private def box27686_14_gram1288_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1287_left.bind (run row27686Orientation.signs 11 0x82a1a281a27182718731213071a881a7827332718731))).map Grid.toRows)
private def box27686_14_gram1288_run0 : Option (Grid 12) := box27686_14_gram1288_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1288_run0_eq : (box27686_14_gram1287_left.bind (run row27686Orientation.signs 11 0x82a1a281a27182718731213071a881a7827332718731)) = box27686_14_gram1288_run0 := by decide +kernel

private theorem box27686_14_gram1288_run : box27686_14_gram1287_left.bind (run row27686Orientation.signs 11 0x82a1a281a27182718731213071a881a7827332718731) = box27686_14_gram1288_run0 :=
  box27686_14_gram1288_run0_eq

def box27686_14_gram1288 : Tree 12 := .close 11 0x82a1a281a27182718731213071a881a7827332718731
private theorem box27686_14_gram1288_checked : box27686_14_gram1288.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1287_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram1288_run (by decide +kernel)

private def box27686_14_gram1289_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1287_right.bind (run row27686Orientation.signs 3 0xa387718387a1))).map Grid.toRows)
private def box27686_14_gram1289_run0 : Option (Grid 12) := box27686_14_gram1289_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1289_run0_eq : (box27686_14_gram1287_right.bind (run row27686Orientation.signs 3 0xa387718387a1)) = box27686_14_gram1289_run0 := by decide +kernel

private theorem box27686_14_gram1289_run : box27686_14_gram1287_right.bind (run row27686Orientation.signs 3 0xa387718387a1) = box27686_14_gram1289_run0 :=
  box27686_14_gram1289_run0_eq

private def box27686_14_gram1289_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1289_run0 0 0 3 7 (134015074730947) false).map Grid.toRows)
private def box27686_14_gram1289_left : Option (Grid 12) := box27686_14_gram1289_leftRows.map Grid.ofRows
private theorem box27686_14_gram1289_left_eq : splitChild? row27686Orientation.signs box27686_14_gram1289_run0 0 0 3 7 (134015074730947) false = box27686_14_gram1289_left := by decide +kernel

private def box27686_14_gram1289_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1289_run0 0 0 3 7 (134015074730947) true).map Grid.toRows)
private def box27686_14_gram1289_right : Option (Grid 12) := box27686_14_gram1289_rightRows.map Grid.ofRows
private theorem box27686_14_gram1289_right_eq : splitChild? row27686Orientation.signs box27686_14_gram1289_run0 0 0 3 7 (134015074730947) true = box27686_14_gram1289_right := by decide +kernel

private def box27686_14_gram1290_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1289_left.bind (run row27686Orientation.signs 18 0xb783b0a8b398928398319183a0817081987182738173a073807391434371973187317031))).map Grid.toRows)
private def box27686_14_gram1290_run0 : Option (Grid 12) := box27686_14_gram1290_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1290_run0_eq : (box27686_14_gram1289_left.bind (run row27686Orientation.signs 18 0xb783b0a8b398928398319183a0817081987182738173a073807391434371973187317031)) = box27686_14_gram1290_run0 := by decide +kernel

private theorem box27686_14_gram1290_run : box27686_14_gram1289_left.bind (run row27686Orientation.signs 18 0xb783b0a8b398928398319183a0817081987182738173a073807391434371973187317031) = box27686_14_gram1290_run0 :=
  box27686_14_gram1290_run0_eq

private def box27686_14_gram1290_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1290_run0 0 0 1 10 (44323107843746) false).map Grid.toRows)
private def box27686_14_gram1290_left : Option (Grid 12) := box27686_14_gram1290_leftRows.map Grid.ofRows
private theorem box27686_14_gram1290_left_eq : splitChild? row27686Orientation.signs box27686_14_gram1290_run0 0 0 1 10 (44323107843746) false = box27686_14_gram1290_left := by decide +kernel

private def box27686_14_gram1290_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1290_run0 0 0 1 10 (44323107843746) true).map Grid.toRows)
private def box27686_14_gram1290_right : Option (Grid 12) := box27686_14_gram1290_rightRows.map Grid.ofRows
private theorem box27686_14_gram1290_right_eq : splitChild? row27686Orientation.signs box27686_14_gram1290_run0 0 0 1 10 (44323107843746) true = box27686_14_gram1290_right := by decide +kernel

private def box27686_14_gram1291_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1290_left.bind (run row27686Orientation.signs 32 0x32103287218782b6217387a1b2a1ba817381ba71a271b18032708640b0986497b19764a5b084918371838173217376536372607287a1b7817381708140815471765198319731873190318031849097803270b19391837183708384738173807387a175a184a1))).map Grid.toRows)
private def box27686_14_gram1291_run0 : Option (Grid 12) := box27686_14_gram1291_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1291_run0_eq : (box27686_14_gram1290_left.bind (run row27686Orientation.signs 32 0x32103287218782b6217387a1b2a1ba817381ba71a271b18032708640b0986497b19764a5b084918371838173217376536372607287a1b7817381708140815471765198319731873190318031849097803270b19391837183708384738173807387a175a184a1)) = box27686_14_gram1291_run0 := by decide +kernel

private def box27686_14_gram1291_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1291_run0.bind (run row27686Orientation.signs 19 0x32103287218782b6217387a1b2a1ba817381ba71a271b18032708640b0986497b19764a5b084))).map Grid.toRows)
private def box27686_14_gram1291_run32 : Option (Grid 12) := box27686_14_gram1291_run32Rows.map Grid.ofRows
private theorem box27686_14_gram1291_run32_eq : (box27686_14_gram1291_run0.bind (run row27686Orientation.signs 19 0x32103287218782b6217387a1b2a1ba817381ba71a271b18032708640b0986497b19764a5b084)) = box27686_14_gram1291_run32 := by decide +kernel

private theorem box27686_14_gram1291_run : box27686_14_gram1290_left.bind (run row27686Orientation.signs 51 0x32103287218782b6217387a1b2a1ba817381ba71a271b18032708640b0986497b19764a5b084918371838173217376536372607287a1b7817381708140815471765198319731873190318031849097803270b19391837183708384738173807387a175a184a1) = box27686_14_gram1291_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0x32103287218782b6217387a1b2a1ba817381ba71a271b18032708640b0986497b19764a5b084918371838173217376536372607287a1b7817381708140815471765198319731873190318031849097803270b19391837183708384738173807387a175a184a1 box27686_14_gram1291_run0_eq (box27686_14_gram1291_run32_eq)

def box27686_14_gram1291 : Tree 12 := .close 51 0x32103287218782b6217387a1b2a1ba817381ba71a271b18032708640b0986497b19764a5b084918371838173217376536372607287a1b7817381708140815471765198319731873190318031849097803270b19391837183708384738173807387a175a184a1
private theorem box27686_14_gram1291_checked : box27686_14_gram1291.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1290_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram1291_run (by decide +kernel)

private def box27686_14_gram1292_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1290_right.bind (run row27686Orientation.signs 15 0xb18387a14081903180318490a980b39891837183847398319031817387a1))).map Grid.toRows)
private def box27686_14_gram1292_run0 : Option (Grid 12) := box27686_14_gram1292_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1292_run0_eq : (box27686_14_gram1290_right.bind (run row27686Orientation.signs 15 0xb18387a14081903180318490a980b39891837183847398319031817387a1)) = box27686_14_gram1292_run0 := by decide +kernel

private theorem box27686_14_gram1292_run : box27686_14_gram1290_right.bind (run row27686Orientation.signs 15 0xb18387a14081903180318490a980b39891837183847398319031817387a1) = box27686_14_gram1292_run0 :=
  box27686_14_gram1292_run0_eq

private def box27686_14_gram1292_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1292_run0 0 0 1 7 (-33504774403294) false).map Grid.toRows)
private def box27686_14_gram1292_left : Option (Grid 12) := box27686_14_gram1292_leftRows.map Grid.ofRows
private theorem box27686_14_gram1292_left_eq : splitChild? row27686Orientation.signs box27686_14_gram1292_run0 0 0 1 7 (-33504774403294) false = box27686_14_gram1292_left := by decide +kernel

private def box27686_14_gram1292_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1292_run0 0 0 1 7 (-33504774403294) true).map Grid.toRows)
private def box27686_14_gram1292_right : Option (Grid 12) := box27686_14_gram1292_rightRows.map Grid.ofRows
private theorem box27686_14_gram1292_right_eq : splitChild? row27686Orientation.signs box27686_14_gram1292_run0 0 0 1 7 (-33504774403294) true = box27686_14_gram1292_right := by decide +kernel

private def box27686_14_gram1293_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1292_left.bind (run row27686Orientation.signs 14 0x4310409884a7a487807387a184a19871a47197418731703184904390))).map Grid.toRows)
private def box27686_14_gram1293_run0 : Option (Grid 12) := box27686_14_gram1293_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1293_run0_eq : (box27686_14_gram1292_left.bind (run row27686Orientation.signs 14 0x4310409884a7a487807387a184a19871a47197418731703184904390)) = box27686_14_gram1293_run0 := by decide +kernel

private theorem box27686_14_gram1293_run : box27686_14_gram1292_left.bind (run row27686Orientation.signs 14 0x4310409884a7a487807387a184a19871a47197418731703184904390) = box27686_14_gram1293_run0 :=
  box27686_14_gram1293_run0_eq

def box27686_14_gram1293 : Tree 12 := .close 14 0x4310409884a7a487807387a184a19871a47197418731703184904390
private theorem box27686_14_gram1293_checked : box27686_14_gram1293.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1292_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram1293_run (by decide +kernel)

private def box27686_14_gram1294_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1292_right.bind (run row27686Orientation.signs 31 0x4390b7814081a271b1978473217360724390b781a081708140815471765197803270b19797838473807375a1b7817081a971637143719731873170314390))).map Grid.toRows)
private def box27686_14_gram1294_run0 : Option (Grid 12) := box27686_14_gram1294_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1294_run0_eq : (box27686_14_gram1292_right.bind (run row27686Orientation.signs 31 0x4390b7814081a271b1978473217360724390b781a081708140815471765197803270b19797838473807375a1b7817081a971637143719731873170314390)) = box27686_14_gram1294_run0 := by decide +kernel

private theorem box27686_14_gram1294_run : box27686_14_gram1292_right.bind (run row27686Orientation.signs 31 0x4390b7814081a271b1978473217360724390b781a081708140815471765197803270b19797838473807375a1b7817081a971637143719731873170314390) = box27686_14_gram1294_run0 :=
  box27686_14_gram1294_run0_eq

private def box27686_14_gram1294_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1294_run0 0 0 3 7 (122423660706667) false).map Grid.toRows)
private def box27686_14_gram1294_left : Option (Grid 12) := box27686_14_gram1294_leftRows.map Grid.ofRows
private theorem box27686_14_gram1294_left_eq : splitChild? row27686Orientation.signs box27686_14_gram1294_run0 0 0 3 7 (122423660706667) false = box27686_14_gram1294_left := by decide +kernel

private def box27686_14_gram1294_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1294_run0 0 0 3 7 (122423660706667) true).map Grid.toRows)
private def box27686_14_gram1294_right : Option (Grid 12) := box27686_14_gram1294_rightRows.map Grid.ofRows
private theorem box27686_14_gram1294_right_eq : splitChild? row27686Orientation.signs box27686_14_gram1294_run0 0 0 3 7 (122423660706667) true = box27686_14_gram1294_right := by decide +kernel

private def box27686_14_gram1295_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1294_left.bind (run row27686Orientation.signs 32 0x918398b0b072b781b2812180b19782b69783b183918382738173807387a1b781708198319731b18032708640b398b098b297b19797839183847381738073645364726072b06287a1b78170814081983197319231903192a084906320b197a983978391838473427381732173a0738073a371537170313270))).map Grid.toRows)
private def box27686_14_gram1295_run0 : Option (Grid 12) := box27686_14_gram1295_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1295_run0_eq : (box27686_14_gram1294_left.bind (run row27686Orientation.signs 32 0x918398b0b072b781b2812180b19782b69783b183918382738173807387a1b781708198319731b18032708640b398b098b297b19797839183847381738073645364726072b06287a1b78170814081983197319231903192a084906320b197a983978391838473427381732173a0738073a371537170313270)) = box27686_14_gram1295_run0 := by decide +kernel

private def box27686_14_gram1295_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1295_run0.bind (run row27686Orientation.signs 28 0x918398b0b072b781b2812180b19782b69783b183918382738173807387a1b781708198319731b18032708640b398b098b297b19797839183))).map Grid.toRows)
private def box27686_14_gram1295_run32 : Option (Grid 12) := box27686_14_gram1295_run32Rows.map Grid.ofRows
private theorem box27686_14_gram1295_run32_eq : (box27686_14_gram1295_run0.bind (run row27686Orientation.signs 28 0x918398b0b072b781b2812180b19782b69783b183918382738173807387a1b781708198319731b18032708640b398b098b297b19797839183)) = box27686_14_gram1295_run32 := by decide +kernel

private theorem box27686_14_gram1295_run : box27686_14_gram1294_left.bind (run row27686Orientation.signs 60 0x918398b0b072b781b2812180b19782b69783b183918382738173807387a1b781708198319731b18032708640b398b098b297b19797839183847381738073645364726072b06287a1b78170814081983197319231903192a084906320b197a983978391838473427381732173a0738073a371537170313270) = box27686_14_gram1295_run32 :=
  run_from_eq row27686Orientation.signs 32 28 0x918398b0b072b781b2812180b19782b69783b183918382738173807387a1b781708198319731b18032708640b398b098b297b19797839183847381738073645364726072b06287a1b78170814081983197319231903192a084906320b197a983978391838473427381732173a0738073a371537170313270 box27686_14_gram1295_run0_eq (box27686_14_gram1295_run32_eq)

def box27686_14_gram1295 : Tree 12 := .close 60 0x918398b0b072b781b2812180b19782b69783b183918382738173807387a1b781708198319731b18032708640b398b098b297b19797839183847381738073645364726072b06287a1b78170814081983197319231903192a084906320b197a983978391838473427381732173a0738073a371537170313270
private theorem box27686_14_gram1295_checked : box27686_14_gram1295.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1294_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram1295_run (by decide +kernel)

private def box27686_14_gram1296_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1294_right.bind (run row27686Orientation.signs 26 0x70b2b792b072b781b281b0817081803192a021a0a980b09882a7b197a087978391837183827381738073b7819871973187317031))).map Grid.toRows)
private def box27686_14_gram1296_run0 : Option (Grid 12) := box27686_14_gram1296_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1296_run0_eq : (box27686_14_gram1294_right.bind (run row27686Orientation.signs 26 0x70b2b792b072b781b281b0817081803192a021a0a980b09882a7b197a087978391837183827381738073b7819871973187317031)) = box27686_14_gram1296_run0 := by decide +kernel

private theorem box27686_14_gram1296_run : box27686_14_gram1294_right.bind (run row27686Orientation.signs 26 0x70b2b792b072b781b281b0817081803192a021a0a980b09882a7b197a087978391837183827381738073b7819871973187317031) = box27686_14_gram1296_run0 :=
  box27686_14_gram1296_run0_eq

def box27686_14_gram1296 : Tree 12 := .close 26 0x70b2b792b072b781b281b0817081803192a021a0a980b09882a7b197a087978391837183827381738073b7819871973187317031
private theorem box27686_14_gram1296_checked : box27686_14_gram1296.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1294_right = true :=
  Tree.checkToFrom_close_eq box27686_14_gram1296_run (by decide +kernel)

def box27686_14_gram1294 : Tree 12 := .split 31 0x4390b7814081a271b1978473217360724390b781a081708140815471765197803270b19797838473807375a1b7817081a971637143719731873170314390 3 7 (122423660706667) box27686_14_gram1295 box27686_14_gram1296
private theorem box27686_14_gram1294_checked : box27686_14_gram1294.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1292_right = true :=
  Tree.checkToFrom_split_eq box27686_14_gram1294_run box27686_14_gram1294_left_eq box27686_14_gram1294_right_eq box27686_14_gram1295_checked box27686_14_gram1296_checked

def box27686_14_gram1292 : Tree 12 := .split 15 0xb18387a14081903180318490a980b39891837183847398319031817387a1 1 7 (-33504774403294) box27686_14_gram1293 box27686_14_gram1294
private theorem box27686_14_gram1292_checked : box27686_14_gram1292.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1290_right = true :=
  Tree.checkToFrom_split_eq box27686_14_gram1292_run box27686_14_gram1292_left_eq box27686_14_gram1292_right_eq box27686_14_gram1293_checked box27686_14_gram1294_checked

def box27686_14_gram1290 : Tree 12 := .split 18 0xb783b0a8b398928398319183a0817081987182738173a073807391434371973187317031 1 10 (44323107843746) box27686_14_gram1291 box27686_14_gram1292
private theorem box27686_14_gram1290_checked : box27686_14_gram1290.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1289_left = true :=
  Tree.checkToFrom_split_eq box27686_14_gram1290_run box27686_14_gram1290_left_eq box27686_14_gram1290_right_eq box27686_14_gram1291_checked box27686_14_gram1292_checked

private def box27686_14_gram1297_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1289_right.bind (run row27686Orientation.signs 1 0x8731))).map Grid.toRows)
private def box27686_14_gram1297_run0 : Option (Grid 12) := box27686_14_gram1297_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1297_run0_eq : (box27686_14_gram1289_right.bind (run row27686Orientation.signs 1 0x8731)) = box27686_14_gram1297_run0 := by decide +kernel

private theorem box27686_14_gram1297_run : box27686_14_gram1289_right.bind (run row27686Orientation.signs 1 0x8731) = box27686_14_gram1297_run0 :=
  box27686_14_gram1297_run0_eq

def box27686_14_gram1297 : Tree 12 := .close 1 0x8731
private theorem box27686_14_gram1297_checked : box27686_14_gram1297.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1289_right = true :=
  Tree.checkToFrom_close_eq box27686_14_gram1297_run (by decide +kernel)

def box27686_14_gram1289 : Tree 12 := .split 3 0xa387718387a1 3 7 (134015074730947) box27686_14_gram1290 box27686_14_gram1297
private theorem box27686_14_gram1289_checked : box27686_14_gram1289.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1287_right = true :=
  Tree.checkToFrom_split_eq box27686_14_gram1289_run box27686_14_gram1289_left_eq box27686_14_gram1289_right_eq box27686_14_gram1290_checked box27686_14_gram1297_checked

def box27686_14_gram1287 : Tree 12 := .split 0 0x0 1 7 (-53504276493996) box27686_14_gram1288 box27686_14_gram1289
theorem box27686_14_gram1287_checked : box27686_14_gram1287.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1286_left = true :=
  Tree.checkToFrom_split_eq box27686_14_gram1287_run box27686_14_gram1287_left_eq box27686_14_gram1287_right_eq box27686_14_gram1288_checked box27686_14_gram1289_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
