module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box09.Bounds

/-! # Gram checks for row 5674 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box5674_9_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram74_right.bind (run row5674Orientation.signs 4 0xa397937676939073))).map Grid.toRows)
private def box5674_9_gram108_run0 : Option (Grid 12) := box5674_9_gram108_run0Rows.map Grid.ofRows
private theorem box5674_9_gram108_run0_eq : (box5674_9_gram74_right.bind (run row5674Orientation.signs 4 0xa397937676939073)) = box5674_9_gram108_run0 := by decide +kernel

private theorem box5674_9_gram108_run : box5674_9_gram74_right.bind (run row5674Orientation.signs 4 0xa397937676939073) = box5674_9_gram108_run0 :=
  box5674_9_gram108_run0_eq

private def box5674_9_gram108_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_9_gram108_run0 0 0 1 9 (65390315839521) false).map Grid.toRows)
private def box5674_9_gram108_left : Option (Grid 12) := box5674_9_gram108_leftRows.map Grid.ofRows
private theorem box5674_9_gram108_left_eq : splitChild? row5674Orientation.signs box5674_9_gram108_run0 0 0 1 9 (65390315839521) false = box5674_9_gram108_left := by decide +kernel

private def box5674_9_gram108_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_9_gram108_run0 0 0 1 9 (65390315839521) true).map Grid.toRows)
private def box5674_9_gram108_right : Option (Grid 12) := box5674_9_gram108_rightRows.map Grid.ofRows
private theorem box5674_9_gram108_right_eq : splitChild? row5674Orientation.signs box5674_9_gram108_run0 0 0 1 9 (65390315839521) true = box5674_9_gram108_right := by decide +kernel

private def box5674_9_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram108_left.bind (run row5674Orientation.signs 4 0xa173403171964391))).map Grid.toRows)
private def box5674_9_gram109_run0 : Option (Grid 12) := box5674_9_gram109_run0Rows.map Grid.ofRows
private theorem box5674_9_gram109_run0_eq : (box5674_9_gram108_left.bind (run row5674Orientation.signs 4 0xa173403171964391)) = box5674_9_gram109_run0 := by decide +kernel

private theorem box5674_9_gram109_run : box5674_9_gram108_left.bind (run row5674Orientation.signs 4 0xa173403171964391) = box5674_9_gram109_run0 :=
  box5674_9_gram109_run0_eq

private def box5674_9_gram109_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_9_gram109_run0 0 0 3 9 (-160708676480018) false).map Grid.toRows)
private def box5674_9_gram109_left : Option (Grid 12) := box5674_9_gram109_leftRows.map Grid.ofRows
private theorem box5674_9_gram109_left_eq : splitChild? row5674Orientation.signs box5674_9_gram109_run0 0 0 3 9 (-160708676480018) false = box5674_9_gram109_left := by decide +kernel

private def box5674_9_gram109_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_9_gram109_run0 0 0 3 9 (-160708676480018) true).map Grid.toRows)
private def box5674_9_gram109_right : Option (Grid 12) := box5674_9_gram109_rightRows.map Grid.ofRows
private theorem box5674_9_gram109_right_eq : splitChild? row5674Orientation.signs box5674_9_gram109_run0 0 0 3 9 (-160708676480018) true = box5674_9_gram109_right := by decide +kernel

private def box5674_9_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram109_left.bind (run row5674Orientation.signs 8 0x7650652050975092926195a091306130a097609770969176907650927691a09192612190913061306097907676936093907397639063))).map Grid.toRows)
private def box5674_9_gram110_run0 : Option (Grid 12) := box5674_9_gram110_run0Rows.map Grid.ofRows
private theorem box5674_9_gram110_run0_eq : (box5674_9_gram109_left.bind (run row5674Orientation.signs 8 0x7650652050975092926195a091306130a097609770969176907650927691a09192612190913061306097907676936093907397639063)) = box5674_9_gram110_run0 := by decide +kernel

private def box5674_9_gram110_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram110_run0.bind (run row5674Orientation.signs 8 0x7650652050975092926195a091306130a097609770969176907650927691a091926121909130))).map Grid.toRows)
private def box5674_9_gram110_run8 : Option (Grid 12) := box5674_9_gram110_run8Rows.map Grid.ofRows
private theorem box5674_9_gram110_run8_eq : (box5674_9_gram110_run0.bind (run row5674Orientation.signs 8 0x7650652050975092926195a091306130a097609770969176907650927691a091926121909130)) = box5674_9_gram110_run8 := by decide +kernel

private def box5674_9_gram110_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram110_run8.bind (run row5674Orientation.signs 8 0x7650652050975092926195a091306130a09760977096))).map Grid.toRows)
private def box5674_9_gram110_run16 : Option (Grid 12) := box5674_9_gram110_run16Rows.map Grid.ofRows
private theorem box5674_9_gram110_run16_eq : (box5674_9_gram110_run8.bind (run row5674Orientation.signs 8 0x7650652050975092926195a091306130a09760977096)) = box5674_9_gram110_run16 := by decide +kernel

private def box5674_9_gram110_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram110_run16.bind (run row5674Orientation.signs 3 0x765065205097))).map Grid.toRows)
private def box5674_9_gram110_run24 : Option (Grid 12) := box5674_9_gram110_run24Rows.map Grid.ofRows
private theorem box5674_9_gram110_run24_eq : (box5674_9_gram110_run16.bind (run row5674Orientation.signs 3 0x765065205097)) = box5674_9_gram110_run24 := by decide +kernel

private theorem box5674_9_gram110_run : box5674_9_gram109_left.bind (run row5674Orientation.signs 27 0x7650652050975092926195a091306130a097609770969176907650927691a09192612190913061306097907676936093907397639063) = box5674_9_gram110_run24 :=
  run_from_eq row5674Orientation.signs 8 19 0x7650652050975092926195a091306130a097609770969176907650927691a09192612190913061306097907676936093907397639063 box5674_9_gram110_run0_eq (run_from_eq row5674Orientation.signs 8 11 0x7650652050975092926195a091306130a097609770969176907650927691a091926121909130 box5674_9_gram110_run8_eq (run_from_eq row5674Orientation.signs 8 3 0x7650652050975092926195a091306130a09760977096 box5674_9_gram110_run16_eq (box5674_9_gram110_run24_eq)))

def box5674_9_gram110 : Tree 12 := .close 27 0x7650652050975092926195a091306130a097609770969176907650927691a09192612190913061306097907676936093907397639063
private theorem box5674_9_gram110_checked : box5674_9_gram110.checkToFrom row5674Orientation.signs (fun _ => false) box5674_9_gram109_left = true :=
  Tree.checkToFrom_close_eq box5674_9_gram110_run (by decide +kernel)

private def box5674_9_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram109_right.bind (run row5674Orientation.signs 8 0xb073b062b796b396b276b932b796b276b932b796b276b9323261729021903210b7969076b9327691219060977693b2939063))).map Grid.toRows)
private def box5674_9_gram111_run0 : Option (Grid 12) := box5674_9_gram111_run0Rows.map Grid.ofRows
private theorem box5674_9_gram111_run0_eq : (box5674_9_gram109_right.bind (run row5674Orientation.signs 8 0xb073b062b796b396b276b932b796b276b932b796b276b9323261729021903210b7969076b9327691219060977693b2939063)) = box5674_9_gram111_run0 := by decide +kernel

private def box5674_9_gram111_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram111_run0.bind (run row5674Orientation.signs 8 0xb073b062b796b396b276b932b796b276b932b796b276b9323261729021903210b796))).map Grid.toRows)
private def box5674_9_gram111_run8 : Option (Grid 12) := box5674_9_gram111_run8Rows.map Grid.ofRows
private theorem box5674_9_gram111_run8_eq : (box5674_9_gram111_run0.bind (run row5674Orientation.signs 8 0xb073b062b796b396b276b932b796b276b932b796b276b9323261729021903210b796)) = box5674_9_gram111_run8 := by decide +kernel

private def box5674_9_gram111_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram111_run8.bind (run row5674Orientation.signs 8 0xb073b062b796b396b276b932b796b276b932))).map Grid.toRows)
private def box5674_9_gram111_run16 : Option (Grid 12) := box5674_9_gram111_run16Rows.map Grid.ofRows
private theorem box5674_9_gram111_run16_eq : (box5674_9_gram111_run8.bind (run row5674Orientation.signs 8 0xb073b062b796b396b276b932b796b276b932)) = box5674_9_gram111_run16 := by decide +kernel

private def box5674_9_gram111_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram111_run16.bind (run row5674Orientation.signs 1 0xb073))).map Grid.toRows)
private def box5674_9_gram111_run24 : Option (Grid 12) := box5674_9_gram111_run24Rows.map Grid.ofRows
private theorem box5674_9_gram111_run24_eq : (box5674_9_gram111_run16.bind (run row5674Orientation.signs 1 0xb073)) = box5674_9_gram111_run24 := by decide +kernel

private theorem box5674_9_gram111_run : box5674_9_gram109_right.bind (run row5674Orientation.signs 25 0xb073b062b796b396b276b932b796b276b932b796b276b9323261729021903210b7969076b9327691219060977693b2939063) = box5674_9_gram111_run24 :=
  run_from_eq row5674Orientation.signs 8 17 0xb073b062b796b396b276b932b796b276b932b796b276b9323261729021903210b7969076b9327691219060977693b2939063 box5674_9_gram111_run0_eq (run_from_eq row5674Orientation.signs 8 9 0xb073b062b796b396b276b932b796b276b932b796b276b9323261729021903210b796 box5674_9_gram111_run8_eq (run_from_eq row5674Orientation.signs 8 1 0xb073b062b796b396b276b932b796b276b932 box5674_9_gram111_run16_eq (box5674_9_gram111_run24_eq)))

private def box5674_9_gram111_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_9_gram111_run24 0 0 7 9 (-46338011280155) false).map Grid.toRows)
private def box5674_9_gram111_left : Option (Grid 12) := box5674_9_gram111_leftRows.map Grid.ofRows
private theorem box5674_9_gram111_left_eq : splitChild? row5674Orientation.signs box5674_9_gram111_run24 0 0 7 9 (-46338011280155) false = box5674_9_gram111_left := by decide +kernel

private def box5674_9_gram111_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_9_gram111_run24 0 0 7 9 (-46338011280155) true).map Grid.toRows)
private def box5674_9_gram111_right : Option (Grid 12) := box5674_9_gram111_rightRows.map Grid.ofRows
private theorem box5674_9_gram111_right_eq : splitChild? row5674Orientation.signs box5674_9_gram111_run24 0 0 7 9 (-46338011280155) true = box5674_9_gram111_right := by decide +kernel

private def box5674_9_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram111_left.bind (run row5674Orientation.signs 8 0xb0626097b2769076a173b073506265a7a697a3976097b796a295))).map Grid.toRows)
private def box5674_9_gram112_run0 : Option (Grid 12) := box5674_9_gram112_run0Rows.map Grid.ofRows
private theorem box5674_9_gram112_run0_eq : (box5674_9_gram111_left.bind (run row5674Orientation.signs 8 0xb0626097b2769076a173b073506265a7a697a3976097b796a295)) = box5674_9_gram112_run0 := by decide +kernel

private def box5674_9_gram112_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram112_run0.bind (run row5674Orientation.signs 5 0xb0626097b2769076a173))).map Grid.toRows)
private def box5674_9_gram112_run8 : Option (Grid 12) := box5674_9_gram112_run8Rows.map Grid.ofRows
private theorem box5674_9_gram112_run8_eq : (box5674_9_gram112_run0.bind (run row5674Orientation.signs 5 0xb0626097b2769076a173)) = box5674_9_gram112_run8 := by decide +kernel

private theorem box5674_9_gram112_run : box5674_9_gram111_left.bind (run row5674Orientation.signs 13 0xb0626097b2769076a173b073506265a7a697a3976097b796a295) = box5674_9_gram112_run8 :=
  run_from_eq row5674Orientation.signs 8 5 0xb0626097b2769076a173b073506265a7a697a3976097b796a295 box5674_9_gram112_run0_eq (box5674_9_gram112_run8_eq)

private def box5674_9_gram112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_9_gram112_run8 0 0 1 9 (44353861350717) false).map Grid.toRows)
private def box5674_9_gram112_left : Option (Grid 12) := box5674_9_gram112_leftRows.map Grid.ofRows
private theorem box5674_9_gram112_left_eq : splitChild? row5674Orientation.signs box5674_9_gram112_run8 0 0 1 9 (44353861350717) false = box5674_9_gram112_left := by decide +kernel

private def box5674_9_gram112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_9_gram112_run8 0 0 1 9 (44353861350717) true).map Grid.toRows)
private def box5674_9_gram112_right : Option (Grid 12) := box5674_9_gram112_rightRows.map Grid.ofRows
private theorem box5674_9_gram112_right_eq : splitChild? row5674Orientation.signs box5674_9_gram112_run8 0 0 1 9 (44353861350717) true = box5674_9_gram112_right := by decide +kernel

private def box5674_9_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram112_left.bind (run row5674Orientation.signs 8 0x72a5a29595a2a29172919261759021906197a17691769076a2956073716395a2a6917691a29192612190))).map Grid.toRows)
private def box5674_9_gram113_run0 : Option (Grid 12) := box5674_9_gram113_run0Rows.map Grid.ofRows
private theorem box5674_9_gram113_run0_eq : (box5674_9_gram112_left.bind (run row5674Orientation.signs 8 0x72a5a29595a2a29172919261759021906197a17691769076a2956073716395a2a6917691a29192612190)) = box5674_9_gram113_run0 := by decide +kernel

private def box5674_9_gram113_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram113_run0.bind (run row5674Orientation.signs 8 0x72a5a29595a2a29172919261759021906197a17691769076a295))).map Grid.toRows)
private def box5674_9_gram113_run8 : Option (Grid 12) := box5674_9_gram113_run8Rows.map Grid.ofRows
private theorem box5674_9_gram113_run8_eq : (box5674_9_gram113_run0.bind (run row5674Orientation.signs 8 0x72a5a29595a2a29172919261759021906197a17691769076a295)) = box5674_9_gram113_run8 := by decide +kernel

private def box5674_9_gram113_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram113_run8.bind (run row5674Orientation.signs 5 0x72a5a29595a2a2917291))).map Grid.toRows)
private def box5674_9_gram113_run16 : Option (Grid 12) := box5674_9_gram113_run16Rows.map Grid.ofRows
private theorem box5674_9_gram113_run16_eq : (box5674_9_gram113_run8.bind (run row5674Orientation.signs 5 0x72a5a29595a2a2917291)) = box5674_9_gram113_run16 := by decide +kernel

private theorem box5674_9_gram113_run : box5674_9_gram112_left.bind (run row5674Orientation.signs 21 0x72a5a29595a2a29172919261759021906197a17691769076a2956073716395a2a6917691a29192612190) = box5674_9_gram113_run16 :=
  run_from_eq row5674Orientation.signs 8 13 0x72a5a29595a2a29172919261759021906197a17691769076a2956073716395a2a6917691a29192612190 box5674_9_gram113_run0_eq (run_from_eq row5674Orientation.signs 8 5 0x72a5a29595a2a29172919261759021906197a17691769076a295 box5674_9_gram113_run8_eq (box5674_9_gram113_run16_eq))

def box5674_9_gram113 : Tree 12 := .close 21 0x72a5a29595a2a29172919261759021906197a17691769076a2956073716395a2a6917691a29192612190
private theorem box5674_9_gram113_checked : box5674_9_gram113.checkToFrom row5674Orientation.signs (fun _ => false) box5674_9_gram112_left = true :=
  Tree.checkToFrom_close_eq box5674_9_gram113_run (by decide +kernel)

private def box5674_9_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram112_right.bind (run row5674Orientation.signs 8 0x904140979076907474b87490b43043914091))).map Grid.toRows)
private def box5674_9_gram114_run0 : Option (Grid 12) := box5674_9_gram114_run0Rows.map Grid.ofRows
private theorem box5674_9_gram114_run0_eq : (box5674_9_gram112_right.bind (run row5674Orientation.signs 8 0x904140979076907474b87490b43043914091)) = box5674_9_gram114_run0 := by decide +kernel

private def box5674_9_gram114_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram114_run0.bind (run row5674Orientation.signs 1 0x9041))).map Grid.toRows)
private def box5674_9_gram114_run8 : Option (Grid 12) := box5674_9_gram114_run8Rows.map Grid.ofRows
private theorem box5674_9_gram114_run8_eq : (box5674_9_gram114_run0.bind (run row5674Orientation.signs 1 0x9041)) = box5674_9_gram114_run8 := by decide +kernel

private theorem box5674_9_gram114_run : box5674_9_gram112_right.bind (run row5674Orientation.signs 9 0x904140979076907474b87490b43043914091) = box5674_9_gram114_run8 :=
  run_from_eq row5674Orientation.signs 8 1 0x904140979076907474b87490b43043914091 box5674_9_gram114_run0_eq (box5674_9_gram114_run8_eq)

def box5674_9_gram114 : Tree 12 := .close 9 0x904140979076907474b87490b43043914091
private theorem box5674_9_gram114_checked : box5674_9_gram114.checkToFrom row5674Orientation.signs (fun _ => false) box5674_9_gram112_right = true :=
  Tree.checkToFrom_close_eq box5674_9_gram114_run (by decide +kernel)

def box5674_9_gram112 : Tree 12 := .split 13 0xb0626097b2769076a173b073506265a7a697a3976097b796a295 1 9 (44353861350717) box5674_9_gram113 box5674_9_gram114
private theorem box5674_9_gram112_checked : box5674_9_gram112.checkToFrom row5674Orientation.signs (fun _ => false) box5674_9_gram111_left = true :=
  Tree.checkToFrom_split_eq box5674_9_gram112_run box5674_9_gram112_left_eq box5674_9_gram112_right_eq box5674_9_gram113_checked box5674_9_gram114_checked

private def box5674_9_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram111_right.bind (run row5674Orientation.signs 8 0x70944091703174b8b7967196917690769073607371637691b430))).map Grid.toRows)
private def box5674_9_gram115_run0 : Option (Grid 12) := box5674_9_gram115_run0Rows.map Grid.ofRows
private theorem box5674_9_gram115_run0_eq : (box5674_9_gram111_right.bind (run row5674Orientation.signs 8 0x70944091703174b8b7967196917690769073607371637691b430)) = box5674_9_gram115_run0 := by decide +kernel

private def box5674_9_gram115_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram115_run0.bind (run row5674Orientation.signs 5 0x70944091703174b8b796))).map Grid.toRows)
private def box5674_9_gram115_run8 : Option (Grid 12) := box5674_9_gram115_run8Rows.map Grid.ofRows
private theorem box5674_9_gram115_run8_eq : (box5674_9_gram115_run0.bind (run row5674Orientation.signs 5 0x70944091703174b8b796)) = box5674_9_gram115_run8 := by decide +kernel

private theorem box5674_9_gram115_run : box5674_9_gram111_right.bind (run row5674Orientation.signs 13 0x70944091703174b8b7967196917690769073607371637691b430) = box5674_9_gram115_run8 :=
  run_from_eq row5674Orientation.signs 8 5 0x70944091703174b8b7967196917690769073607371637691b430 box5674_9_gram115_run0_eq (box5674_9_gram115_run8_eq)

def box5674_9_gram115 : Tree 12 := .close 13 0x70944091703174b8b7967196917690769073607371637691b430
private theorem box5674_9_gram115_checked : box5674_9_gram115.checkToFrom row5674Orientation.signs (fun _ => false) box5674_9_gram111_right = true :=
  Tree.checkToFrom_close_eq box5674_9_gram115_run (by decide +kernel)

def box5674_9_gram111 : Tree 12 := .split 25 0xb073b062b796b396b276b932b796b276b932b796b276b9323261729021903210b7969076b9327691219060977693b2939063 7 9 (-46338011280155) box5674_9_gram112 box5674_9_gram115
private theorem box5674_9_gram111_checked : box5674_9_gram111.checkToFrom row5674Orientation.signs (fun _ => false) box5674_9_gram109_right = true :=
  Tree.checkToFrom_split_eq box5674_9_gram111_run box5674_9_gram111_left_eq box5674_9_gram111_right_eq box5674_9_gram112_checked box5674_9_gram115_checked

def box5674_9_gram109 : Tree 12 := .split 4 0xa173403171964391 3 9 (-160708676480018) box5674_9_gram110 box5674_9_gram111
private theorem box5674_9_gram109_checked : box5674_9_gram109.checkToFrom row5674Orientation.signs (fun _ => false) box5674_9_gram108_left = true :=
  Tree.checkToFrom_split_eq box5674_9_gram109_run box5674_9_gram109_left_eq box5674_9_gram109_right_eq box5674_9_gram110_checked box5674_9_gram111_checked

private def box5674_9_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram108_right.bind (run row5674Orientation.signs 1 0x4391))).map Grid.toRows)
private def box5674_9_gram116_run0 : Option (Grid 12) := box5674_9_gram116_run0Rows.map Grid.ofRows
private theorem box5674_9_gram116_run0_eq : (box5674_9_gram108_right.bind (run row5674Orientation.signs 1 0x4391)) = box5674_9_gram116_run0 := by decide +kernel

private theorem box5674_9_gram116_run : box5674_9_gram108_right.bind (run row5674Orientation.signs 1 0x4391) = box5674_9_gram116_run0 :=
  box5674_9_gram116_run0_eq

private def box5674_9_gram116_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_9_gram116_run0 0 0 3 9 (-157893239755260) false).map Grid.toRows)
private def box5674_9_gram116_left : Option (Grid 12) := box5674_9_gram116_leftRows.map Grid.ofRows
private theorem box5674_9_gram116_left_eq : splitChild? row5674Orientation.signs box5674_9_gram116_run0 0 0 3 9 (-157893239755260) false = box5674_9_gram116_left := by decide +kernel

private def box5674_9_gram116_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_9_gram116_run0 0 0 3 9 (-157893239755260) true).map Grid.toRows)
private def box5674_9_gram116_right : Option (Grid 12) := box5674_9_gram116_rightRows.map Grid.ofRows
private theorem box5674_9_gram116_right_eq : splitChild? row5674Orientation.signs box5674_9_gram116_run0 0 0 3 9 (-157893239755260) true = box5674_9_gram116_right := by decide +kernel

private def box5674_9_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram116_left.bind (run row5674Orientation.signs 1 0x9031))).map Grid.toRows)
private def box5674_9_gram117_run0 : Option (Grid 12) := box5674_9_gram117_run0Rows.map Grid.ofRows
private theorem box5674_9_gram117_run0_eq : (box5674_9_gram116_left.bind (run row5674Orientation.signs 1 0x9031)) = box5674_9_gram117_run0 := by decide +kernel

private theorem box5674_9_gram117_run : box5674_9_gram116_left.bind (run row5674Orientation.signs 1 0x9031) = box5674_9_gram117_run0 :=
  box5674_9_gram117_run0_eq

def box5674_9_gram117 : Tree 12 := .close 1 0x9031
private theorem box5674_9_gram117_checked : box5674_9_gram117.checkToFrom row5674Orientation.signs (fun _ => false) box5674_9_gram116_left = true :=
  Tree.checkToFrom_close_eq box5674_9_gram117_run (by decide +kernel)

private def box5674_9_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram116_right.bind (run row5674Orientation.signs 8 0x907470934091904174b84097907490417490b43074b84097b43074b8b073b430b796b396b073b062b9324091b7967693b2939063b932))).map Grid.toRows)
private def box5674_9_gram118_run0 : Option (Grid 12) := box5674_9_gram118_run0Rows.map Grid.ofRows
private theorem box5674_9_gram118_run0_eq : (box5674_9_gram116_right.bind (run row5674Orientation.signs 8 0x907470934091904174b84097907490417490b43074b84097b43074b8b073b430b796b396b073b062b9324091b7967693b2939063b932)) = box5674_9_gram118_run0 := by decide +kernel

private def box5674_9_gram118_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram118_run0.bind (run row5674Orientation.signs 8 0x907470934091904174b84097907490417490b43074b84097b43074b8b073b430b796b396b073))).map Grid.toRows)
private def box5674_9_gram118_run8 : Option (Grid 12) := box5674_9_gram118_run8Rows.map Grid.ofRows
private theorem box5674_9_gram118_run8_eq : (box5674_9_gram118_run0.bind (run row5674Orientation.signs 8 0x907470934091904174b84097907490417490b43074b84097b43074b8b073b430b796b396b073)) = box5674_9_gram118_run8 := by decide +kernel

private def box5674_9_gram118_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram118_run8.bind (run row5674Orientation.signs 8 0x907470934091904174b84097907490417490b43074b8))).map Grid.toRows)
private def box5674_9_gram118_run16 : Option (Grid 12) := box5674_9_gram118_run16Rows.map Grid.ofRows
private theorem box5674_9_gram118_run16_eq : (box5674_9_gram118_run8.bind (run row5674Orientation.signs 8 0x907470934091904174b84097907490417490b43074b8)) = box5674_9_gram118_run16 := by decide +kernel

private def box5674_9_gram118_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram118_run16.bind (run row5674Orientation.signs 3 0x907470934091))).map Grid.toRows)
private def box5674_9_gram118_run24 : Option (Grid 12) := box5674_9_gram118_run24Rows.map Grid.ofRows
private theorem box5674_9_gram118_run24_eq : (box5674_9_gram118_run16.bind (run row5674Orientation.signs 3 0x907470934091)) = box5674_9_gram118_run24 := by decide +kernel

private theorem box5674_9_gram118_run : box5674_9_gram116_right.bind (run row5674Orientation.signs 27 0x907470934091904174b84097907490417490b43074b84097b43074b8b073b430b796b396b073b062b9324091b7967693b2939063b932) = box5674_9_gram118_run24 :=
  run_from_eq row5674Orientation.signs 8 19 0x907470934091904174b84097907490417490b43074b84097b43074b8b073b430b796b396b073b062b9324091b7967693b2939063b932 box5674_9_gram118_run0_eq (run_from_eq row5674Orientation.signs 8 11 0x907470934091904174b84097907490417490b43074b84097b43074b8b073b430b796b396b073 box5674_9_gram118_run8_eq (run_from_eq row5674Orientation.signs 8 3 0x907470934091904174b84097907490417490b43074b8 box5674_9_gram118_run16_eq (box5674_9_gram118_run24_eq)))

def box5674_9_gram118 : Tree 12 := .close 27 0x907470934091904174b84097907490417490b43074b84097b43074b8b073b430b796b396b073b062b9324091b7967693b2939063b932
private theorem box5674_9_gram118_checked : box5674_9_gram118.checkToFrom row5674Orientation.signs (fun _ => false) box5674_9_gram116_right = true :=
  Tree.checkToFrom_close_eq box5674_9_gram118_run (by decide +kernel)

def box5674_9_gram116 : Tree 12 := .split 1 0x4391 3 9 (-157893239755260) box5674_9_gram117 box5674_9_gram118
private theorem box5674_9_gram116_checked : box5674_9_gram116.checkToFrom row5674Orientation.signs (fun _ => false) box5674_9_gram108_right = true :=
  Tree.checkToFrom_split_eq box5674_9_gram116_run box5674_9_gram116_left_eq box5674_9_gram116_right_eq box5674_9_gram117_checked box5674_9_gram118_checked

def box5674_9_gram108 : Tree 12 := .split 4 0xa397937676939073 1 9 (65390315839521) box5674_9_gram109 box5674_9_gram116
theorem box5674_9_gram108_checked : box5674_9_gram108.checkToFrom row5674Orientation.signs (fun _ => false) box5674_9_gram74_right = true :=
  Tree.checkToFrom_split_eq box5674_9_gram108_run box5674_9_gram108_left_eq box5674_9_gram108_right_eq box5674_9_gram109_checked box5674_9_gram116_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
