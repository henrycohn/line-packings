module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part02.Row1373Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part02.Row1373Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 1373 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box1373_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row1373Pattern row1373Cuts (204896190859312, 205265626766245)))).map Grid.toRows)
private def box1373_3_start : Option (Grid 12) := box1373_3_startRows.map Grid.ofRows
private theorem box1373_3_start_eq : (some (angleStart row1373Pattern row1373Cuts (204896190859312, 205265626766245))) = box1373_3_start := by decide +kernel

private def box1373_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_3_start.bind (run row1373Orientation.signs 8 0xa285a86582658431403165a8958696a5a8653184843165a8a8653184843131846582408184313180))).map Grid.toRows)
private def box1373_3_gram0_run0 : Option (Grid 12) := box1373_3_gram0_run0Rows.map Grid.ofRows
private theorem box1373_3_gram0_run0_eq : (box1373_3_start.bind (run row1373Orientation.signs 8 0xa285a86582658431403165a8958696a5a8653184843165a8a8653184843131846582408184313180)) = box1373_3_gram0_run0 := by decide +kernel

private def box1373_3_gram0_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_3_gram0_run0.bind (run row1373Orientation.signs 8 0xa285a86582658431403165a8958696a5a8653184843165a8))).map Grid.toRows)
private def box1373_3_gram0_run8 : Option (Grid 12) := box1373_3_gram0_run8Rows.map Grid.ofRows
private theorem box1373_3_gram0_run8_eq : (box1373_3_gram0_run0.bind (run row1373Orientation.signs 8 0xa285a86582658431403165a8958696a5a8653184843165a8)) = box1373_3_gram0_run8 := by decide +kernel

private def box1373_3_gram0_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_3_gram0_run8.bind (run row1373Orientation.signs 4 0xa285a86582658431))).map Grid.toRows)
private def box1373_3_gram0_run16 : Option (Grid 12) := box1373_3_gram0_run16Rows.map Grid.ofRows
private theorem box1373_3_gram0_run16_eq : (box1373_3_gram0_run8.bind (run row1373Orientation.signs 4 0xa285a86582658431)) = box1373_3_gram0_run16 := by decide +kernel

private theorem box1373_3_gram0_run : box1373_3_start.bind (run row1373Orientation.signs 20 0xa285a86582658431403165a8958696a5a8653184843165a8a8653184843131846582408184313180) = box1373_3_gram0_run16 :=
  run_from_eq row1373Orientation.signs 8 12 0xa285a86582658431403165a8958696a5a8653184843165a8a8653184843131846582408184313180 box1373_3_gram0_run0_eq (run_from_eq row1373Orientation.signs 8 4 0xa285a86582658431403165a8958696a5a8653184843165a8 box1373_3_gram0_run8_eq (box1373_3_gram0_run16_eq))

private def box1373_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row1373Orientation.signs box1373_3_gram0_run16 0 0 0 5 (111046945961443) false).map Grid.toRows)
private def box1373_3_gram0_left : Option (Grid 12) := box1373_3_gram0_leftRows.map Grid.ofRows
private theorem box1373_3_gram0_left_eq : splitChild? row1373Orientation.signs box1373_3_gram0_run16 0 0 0 5 (111046945961443) false = box1373_3_gram0_left := by decide +kernel

private def box1373_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row1373Orientation.signs box1373_3_gram0_run16 0 0 0 5 (111046945961443) true).map Grid.toRows)
private def box1373_3_gram0_right : Option (Grid 12) := box1373_3_gram0_rightRows.map Grid.ofRows
private theorem box1373_3_gram0_right_eq : splitChild? row1373Orientation.signs box1373_3_gram0_run16 0 0 0 5 (111046945961443) true = box1373_3_gram0_right := by decide +kernel

private theorem box1373_3_gram1_run : box1373_3_gram0_left.bind (run row1373Orientation.signs 0 0x0) = box1373_3_gram0_left :=
  run_from_zero row1373Orientation.signs 0 box1373_3_gram0_left

private def box1373_3_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row1373Orientation.signs box1373_3_gram0_left 0 0 3 5 (-114732143631612) false).map Grid.toRows)
private def box1373_3_gram1_left : Option (Grid 12) := box1373_3_gram1_leftRows.map Grid.ofRows
private theorem box1373_3_gram1_left_eq : splitChild? row1373Orientation.signs box1373_3_gram0_left 0 0 3 5 (-114732143631612) false = box1373_3_gram1_left := by decide +kernel

private def box1373_3_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row1373Orientation.signs box1373_3_gram0_left 0 0 3 5 (-114732143631612) true).map Grid.toRows)
private def box1373_3_gram1_right : Option (Grid 12) := box1373_3_gram1_rightRows.map Grid.ofRows
private theorem box1373_3_gram1_right_eq : splitChild? row1373Orientation.signs box1373_3_gram0_left 0 0 3 5 (-114732143631612) true = box1373_3_gram1_right := by decide +kernel

private def box1373_3_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_3_gram1_left.bind (run row1373Orientation.signs 2 0xa3656153))).map Grid.toRows)
private def box1373_3_gram2_run0 : Option (Grid 12) := box1373_3_gram2_run0Rows.map Grid.ofRows
private theorem box1373_3_gram2_run0_eq : (box1373_3_gram1_left.bind (run row1373Orientation.signs 2 0xa3656153)) = box1373_3_gram2_run0 := by decide +kernel

private theorem box1373_3_gram2_run : box1373_3_gram1_left.bind (run row1373Orientation.signs 2 0xa3656153) = box1373_3_gram2_run0 :=
  box1373_3_gram2_run0_eq

private def box1373_3_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row1373Orientation.signs box1373_3_gram2_run0 0 0 0 5 (63937605559042) false).map Grid.toRows)
private def box1373_3_gram2_left : Option (Grid 12) := box1373_3_gram2_leftRows.map Grid.ofRows
private theorem box1373_3_gram2_left_eq : splitChild? row1373Orientation.signs box1373_3_gram2_run0 0 0 0 5 (63937605559042) false = box1373_3_gram2_left := by decide +kernel

private def box1373_3_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row1373Orientation.signs box1373_3_gram2_run0 0 0 0 5 (63937605559042) true).map Grid.toRows)
private def box1373_3_gram2_right : Option (Grid 12) := box1373_3_gram2_rightRows.map Grid.ofRows
private theorem box1373_3_gram2_right_eq : splitChild? row1373Orientation.signs box1373_3_gram2_run0 0 0 0 5 (63937605559042) true = box1373_3_gram2_right := by decide +kernel

private def box1373_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_3_gram2_left.bind (run row1373Orientation.signs 8 0x605265a1a561602161a5a174a163a3816531a450715061205486a1863175a075a865a0656053536164516531543140315021a1707150215061203175605350217150215064307120a063605350212150))).map Grid.toRows)
private def box1373_3_gram3_run0 : Option (Grid 12) := box1373_3_gram3_run0Rows.map Grid.ofRows
private theorem box1373_3_gram3_run0_eq : (box1373_3_gram2_left.bind (run row1373Orientation.signs 8 0x605265a1a561602161a5a174a163a3816531a450715061205486a1863175a075a865a0656053536164516531543140315021a1707150215061203175605350217150215064307120a063605350212150)) = box1373_3_gram3_run0 := by decide +kernel

private def box1373_3_gram3_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_3_gram3_run0.bind (run row1373Orientation.signs 8 0x605265a1a561602161a5a174a163a3816531a450715061205486a1863175a075a865a0656053536164516531543140315021a170715021506120317560535021))).map Grid.toRows)
private def box1373_3_gram3_run8 : Option (Grid 12) := box1373_3_gram3_run8Rows.map Grid.ofRows
private theorem box1373_3_gram3_run8_eq : (box1373_3_gram3_run0.bind (run row1373Orientation.signs 8 0x605265a1a561602161a5a174a163a3816531a450715061205486a1863175a075a865a0656053536164516531543140315021a170715021506120317560535021)) = box1373_3_gram3_run8 := by decide +kernel

private def box1373_3_gram3_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_3_gram3_run8.bind (run row1373Orientation.signs 8 0x605265a1a561602161a5a174a163a3816531a450715061205486a1863175a075a865a065605353616451653154314031))).map Grid.toRows)
private def box1373_3_gram3_run16 : Option (Grid 12) := box1373_3_gram3_run16Rows.map Grid.ofRows
private theorem box1373_3_gram3_run16_eq : (box1373_3_gram3_run8.bind (run row1373Orientation.signs 8 0x605265a1a561602161a5a174a163a3816531a450715061205486a1863175a075a865a065605353616451653154314031)) = box1373_3_gram3_run16 := by decide +kernel

private def box1373_3_gram3_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_3_gram3_run16.bind (run row1373Orientation.signs 8 0x605265a1a561602161a5a174a163a3816531a450715061205486a1863175a075))).map Grid.toRows)
private def box1373_3_gram3_run24 : Option (Grid 12) := box1373_3_gram3_run24Rows.map Grid.ofRows
private theorem box1373_3_gram3_run24_eq : (box1373_3_gram3_run16.bind (run row1373Orientation.signs 8 0x605265a1a561602161a5a174a163a3816531a450715061205486a1863175a075)) = box1373_3_gram3_run24 := by decide +kernel

private def box1373_3_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_3_gram3_run24.bind (run row1373Orientation.signs 8 0x605265a1a561602161a5a174a163a381))).map Grid.toRows)
private def box1373_3_gram3_run32 : Option (Grid 12) := box1373_3_gram3_run32Rows.map Grid.ofRows
private theorem box1373_3_gram3_run32_eq : (box1373_3_gram3_run24.bind (run row1373Orientation.signs 8 0x605265a1a561602161a5a174a163a381)) = box1373_3_gram3_run32 := by decide +kernel

private theorem box1373_3_gram3_run : box1373_3_gram2_left.bind (run row1373Orientation.signs 40 0x605265a1a561602161a5a174a163a3816531a450715061205486a1863175a075a865a0656053536164516531543140315021a1707150215061203175605350217150215064307120a063605350212150) = box1373_3_gram3_run32 :=
  run_from_eq row1373Orientation.signs 8 32 0x605265a1a561602161a5a174a163a3816531a450715061205486a1863175a075a865a0656053536164516531543140315021a1707150215061203175605350217150215064307120a063605350212150 box1373_3_gram3_run0_eq (run_from_eq row1373Orientation.signs 8 24 0x605265a1a561602161a5a174a163a3816531a450715061205486a1863175a075a865a0656053536164516531543140315021a170715021506120317560535021 box1373_3_gram3_run8_eq (run_from_eq row1373Orientation.signs 8 16 0x605265a1a561602161a5a174a163a3816531a450715061205486a1863175a075a865a065605353616451653154314031 box1373_3_gram3_run16_eq (run_from_eq row1373Orientation.signs 8 8 0x605265a1a561602161a5a174a163a3816531a450715061205486a1863175a075 box1373_3_gram3_run24_eq (box1373_3_gram3_run32_eq))))

def box1373_3_gram3 : Tree 12 := .close 40 0x605265a1a561602161a5a174a163a3816531a450715061205486a1863175a075a865a0656053536164516531543140315021a1707150215061203175605350217150215064307120a063605350212150
private theorem box1373_3_gram3_checked : box1373_3_gram3.checkToFrom row1373Orientation.signs (fun _ => false) box1373_3_gram2_left = true :=
  Tree.checkToFrom_close_eq box1373_3_gram3_run (by decide +kernel)

private def box1373_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_3_gram2_right.bind (run row1373Orientation.signs 8 0xa4505486a065a152645165315431a265316565316430762071206120a06360532150))).map Grid.toRows)
private def box1373_3_gram4_run0 : Option (Grid 12) := box1373_3_gram4_run0Rows.map Grid.ofRows
private theorem box1373_3_gram4_run0_eq : (box1373_3_gram2_right.bind (run row1373Orientation.signs 8 0xa4505486a065a152645165315431a265316565316430762071206120a06360532150)) = box1373_3_gram4_run0 := by decide +kernel

private def box1373_3_gram4_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_3_gram4_run0.bind (run row1373Orientation.signs 8 0xa4505486a065a152645165315431a2653165))).map Grid.toRows)
private def box1373_3_gram4_run8 : Option (Grid 12) := box1373_3_gram4_run8Rows.map Grid.ofRows
private theorem box1373_3_gram4_run8_eq : (box1373_3_gram4_run0.bind (run row1373Orientation.signs 8 0xa4505486a065a152645165315431a2653165)) = box1373_3_gram4_run8 := by decide +kernel

private def box1373_3_gram4_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_3_gram4_run8.bind (run row1373Orientation.signs 1 0xa450))).map Grid.toRows)
private def box1373_3_gram4_run16 : Option (Grid 12) := box1373_3_gram4_run16Rows.map Grid.ofRows
private theorem box1373_3_gram4_run16_eq : (box1373_3_gram4_run8.bind (run row1373Orientation.signs 1 0xa450)) = box1373_3_gram4_run16 := by decide +kernel

private theorem box1373_3_gram4_run : box1373_3_gram2_right.bind (run row1373Orientation.signs 17 0xa4505486a065a152645165315431a265316565316430762071206120a06360532150) = box1373_3_gram4_run16 :=
  run_from_eq row1373Orientation.signs 8 9 0xa4505486a065a152645165315431a265316565316430762071206120a06360532150 box1373_3_gram4_run0_eq (run_from_eq row1373Orientation.signs 8 1 0xa4505486a065a152645165315431a2653165 box1373_3_gram4_run8_eq (box1373_3_gram4_run16_eq))

private def box1373_3_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row1373Orientation.signs box1373_3_gram4_run16 0 0 3 5 (-140513589849829) false).map Grid.toRows)
private def box1373_3_gram4_left : Option (Grid 12) := box1373_3_gram4_leftRows.map Grid.ofRows
private theorem box1373_3_gram4_left_eq : splitChild? row1373Orientation.signs box1373_3_gram4_run16 0 0 3 5 (-140513589849829) false = box1373_3_gram4_left := by decide +kernel

private def box1373_3_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row1373Orientation.signs box1373_3_gram4_run16 0 0 3 5 (-140513589849829) true).map Grid.toRows)
private def box1373_3_gram4_right : Option (Grid 12) := box1373_3_gram4_rightRows.map Grid.ofRows
private theorem box1373_3_gram4_right_eq : splitChild? row1373Orientation.signs box1373_3_gram4_run16 0 0 3 5 (-140513589849829) true = box1373_3_gram4_right := by decide +kernel

private def box1373_3_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_3_gram4_left.bind (run row1373Orientation.signs 1 0x6053))).map Grid.toRows)
private def box1373_3_gram5_run0 : Option (Grid 12) := box1373_3_gram5_run0Rows.map Grid.ofRows
private theorem box1373_3_gram5_run0_eq : (box1373_3_gram4_left.bind (run row1373Orientation.signs 1 0x6053)) = box1373_3_gram5_run0 := by decide +kernel

private theorem box1373_3_gram5_run : box1373_3_gram4_left.bind (run row1373Orientation.signs 1 0x6053) = box1373_3_gram5_run0 :=
  box1373_3_gram5_run0_eq

def box1373_3_gram5 : Tree 12 := .close 1 0x6053
private theorem box1373_3_gram5_checked : box1373_3_gram5.checkToFrom row1373Orientation.signs (fun _ => false) box1373_3_gram4_left = true :=
  Tree.checkToFrom_close_eq box1373_3_gram5_run (by decide +kernel)

private def box1373_3_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_3_gram4_right.bind (run row1373Orientation.signs 8 0x31a661a5a174a35471547183a463a3815461645165315470a150541064a740a776853165a065a0516531a084a174a463406376818431643164a7a186a865a46364a776858075316571838753))).map Grid.toRows)
private def box1373_3_gram6_run0 : Option (Grid 12) := box1373_3_gram6_run0Rows.map Grid.ofRows
private theorem box1373_3_gram6_run0_eq : (box1373_3_gram4_right.bind (run row1373Orientation.signs 8 0x31a661a5a174a35471547183a463a3815461645165315470a150541064a740a776853165a065a0516531a084a174a463406376818431643164a7a186a865a46364a776858075316571838753)) = box1373_3_gram6_run0 := by decide +kernel

private def box1373_3_gram6_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_3_gram6_run0.bind (run row1373Orientation.signs 8 0x31a661a5a174a35471547183a463a3815461645165315470a150541064a740a776853165a065a0516531a084a174a463406376818431643164a7a186))).map Grid.toRows)
private def box1373_3_gram6_run8 : Option (Grid 12) := box1373_3_gram6_run8Rows.map Grid.ofRows
private theorem box1373_3_gram6_run8_eq : (box1373_3_gram6_run0.bind (run row1373Orientation.signs 8 0x31a661a5a174a35471547183a463a3815461645165315470a150541064a740a776853165a065a0516531a084a174a463406376818431643164a7a186)) = box1373_3_gram6_run8 := by decide +kernel

private def box1373_3_gram6_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_3_gram6_run8.bind (run row1373Orientation.signs 8 0x31a661a5a174a35471547183a463a3815461645165315470a150541064a740a776853165a065a0516531a084))).map Grid.toRows)
private def box1373_3_gram6_run16 : Option (Grid 12) := box1373_3_gram6_run16Rows.map Grid.ofRows
private theorem box1373_3_gram6_run16_eq : (box1373_3_gram6_run8.bind (run row1373Orientation.signs 8 0x31a661a5a174a35471547183a463a3815461645165315470a150541064a740a776853165a065a0516531a084)) = box1373_3_gram6_run16 := by decide +kernel

private def box1373_3_gram6_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_3_gram6_run16.bind (run row1373Orientation.signs 8 0x31a661a5a174a35471547183a463a3815461645165315470a1505410))).map Grid.toRows)
private def box1373_3_gram6_run24 : Option (Grid 12) := box1373_3_gram6_run24Rows.map Grid.ofRows
private theorem box1373_3_gram6_run24_eq : (box1373_3_gram6_run16.bind (run row1373Orientation.signs 8 0x31a661a5a174a35471547183a463a3815461645165315470a1505410)) = box1373_3_gram6_run24 := by decide +kernel

private def box1373_3_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_3_gram6_run24.bind (run row1373Orientation.signs 6 0x31a661a5a174a35471547183))).map Grid.toRows)
private def box1373_3_gram6_run32 : Option (Grid 12) := box1373_3_gram6_run32Rows.map Grid.ofRows
private theorem box1373_3_gram6_run32_eq : (box1373_3_gram6_run24.bind (run row1373Orientation.signs 6 0x31a661a5a174a35471547183)) = box1373_3_gram6_run32 := by decide +kernel

private theorem box1373_3_gram6_run : box1373_3_gram4_right.bind (run row1373Orientation.signs 38 0x31a661a5a174a35471547183a463a3815461645165315470a150541064a740a776853165a065a0516531a084a174a463406376818431643164a7a186a865a46364a776858075316571838753) = box1373_3_gram6_run32 :=
  run_from_eq row1373Orientation.signs 8 30 0x31a661a5a174a35471547183a463a3815461645165315470a150541064a740a776853165a065a0516531a084a174a463406376818431643164a7a186a865a46364a776858075316571838753 box1373_3_gram6_run0_eq (run_from_eq row1373Orientation.signs 8 22 0x31a661a5a174a35471547183a463a3815461645165315470a150541064a740a776853165a065a0516531a084a174a463406376818431643164a7a186 box1373_3_gram6_run8_eq (run_from_eq row1373Orientation.signs 8 14 0x31a661a5a174a35471547183a463a3815461645165315470a150541064a740a776853165a065a0516531a084 box1373_3_gram6_run16_eq (run_from_eq row1373Orientation.signs 8 6 0x31a661a5a174a35471547183a463a3815461645165315470a1505410 box1373_3_gram6_run24_eq (box1373_3_gram6_run32_eq))))

def box1373_3_gram6 : Tree 12 := .close 38 0x31a661a5a174a35471547183a463a3815461645165315470a150541064a740a776853165a065a0516531a084a174a463406376818431643164a7a186a865a46364a776858075316571838753
private theorem box1373_3_gram6_checked : box1373_3_gram6.checkToFrom row1373Orientation.signs (fun _ => false) box1373_3_gram4_right = true :=
  Tree.checkToFrom_close_eq box1373_3_gram6_run (by decide +kernel)

def box1373_3_gram4 : Tree 12 := .split 17 0xa4505486a065a152645165315431a265316565316430762071206120a06360532150 3 5 (-140513589849829) box1373_3_gram5 box1373_3_gram6
private theorem box1373_3_gram4_checked : box1373_3_gram4.checkToFrom row1373Orientation.signs (fun _ => false) box1373_3_gram2_right = true :=
  Tree.checkToFrom_split_eq box1373_3_gram4_run box1373_3_gram4_left_eq box1373_3_gram4_right_eq box1373_3_gram5_checked box1373_3_gram6_checked

def box1373_3_gram2 : Tree 12 := .split 2 0xa3656153 0 5 (63937605559042) box1373_3_gram3 box1373_3_gram4
private theorem box1373_3_gram2_checked : box1373_3_gram2.checkToFrom row1373Orientation.signs (fun _ => false) box1373_3_gram1_left = true :=
  Tree.checkToFrom_split_eq box1373_3_gram2_run box1373_3_gram2_left_eq box1373_3_gram2_right_eq box1373_3_gram3_checked box1373_3_gram4_checked

private def box1373_3_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_3_gram1_right.bind (run row1373Orientation.signs 5 0xa385a375538454738753))).map Grid.toRows)
private def box1373_3_gram7_run0 : Option (Grid 12) := box1373_3_gram7_run0Rows.map Grid.ofRows
private theorem box1373_3_gram7_run0_eq : (box1373_3_gram1_right.bind (run row1373Orientation.signs 5 0xa385a375538454738753)) = box1373_3_gram7_run0 := by decide +kernel

private theorem box1373_3_gram7_run : box1373_3_gram1_right.bind (run row1373Orientation.signs 5 0xa385a375538454738753) = box1373_3_gram7_run0 :=
  box1373_3_gram7_run0_eq

private def box1373_3_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row1373Orientation.signs box1373_3_gram7_run0 0 0 0 5 (63937605559042) false).map Grid.toRows)
private def box1373_3_gram7_left : Option (Grid 12) := box1373_3_gram7_leftRows.map Grid.ofRows
private theorem box1373_3_gram7_left_eq : splitChild? row1373Orientation.signs box1373_3_gram7_run0 0 0 0 5 (63937605559042) false = box1373_3_gram7_left := by decide +kernel

private def box1373_3_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row1373Orientation.signs box1373_3_gram7_run0 0 0 0 5 (63937605559042) true).map Grid.toRows)
private def box1373_3_gram7_right : Option (Grid 12) := box1373_3_gram7_rightRows.map Grid.ofRows
private theorem box1373_3_gram7_right_eq : splitChild? row1373Orientation.signs box1373_3_gram7_run0 0 0 0 5 (63937605559042) true = box1373_3_gram7_right := by decide +kernel

private def box1373_3_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_3_gram7_left.bind (run row1373Orientation.signs 8 0x82a5a174a453a2815471502171502150502121508175a174a453547150217150215050212150502121505021215064305021215050212150712050212150))).map Grid.toRows)
private def box1373_3_gram8_run0 : Option (Grid 12) := box1373_3_gram8_run0Rows.map Grid.ofRows
private theorem box1373_3_gram8_run0_eq : (box1373_3_gram7_left.bind (run row1373Orientation.signs 8 0x82a5a174a453a2815471502171502150502121508175a174a453547150217150215050212150502121505021215064305021215050212150712050212150)) = box1373_3_gram8_run0 := by decide +kernel

private def box1373_3_gram8_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_3_gram8_run0.bind (run row1373Orientation.signs 8 0x82a5a174a453a2815471502171502150502121508175a174a4535471502171502150502121505021215050212150))).map Grid.toRows)
private def box1373_3_gram8_run8 : Option (Grid 12) := box1373_3_gram8_run8Rows.map Grid.ofRows
private theorem box1373_3_gram8_run8_eq : (box1373_3_gram8_run0.bind (run row1373Orientation.signs 8 0x82a5a174a453a2815471502171502150502121508175a174a4535471502171502150502121505021215050212150)) = box1373_3_gram8_run8 := by decide +kernel

private def box1373_3_gram8_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_3_gram8_run8.bind (run row1373Orientation.signs 8 0x82a5a174a453a2815471502171502150502121508175a174a45354715021))).map Grid.toRows)
private def box1373_3_gram8_run16 : Option (Grid 12) := box1373_3_gram8_run16Rows.map Grid.ofRows
private theorem box1373_3_gram8_run16_eq : (box1373_3_gram8_run8.bind (run row1373Orientation.signs 8 0x82a5a174a453a2815471502171502150502121508175a174a45354715021)) = box1373_3_gram8_run16 := by decide +kernel

private def box1373_3_gram8_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_3_gram8_run16.bind (run row1373Orientation.signs 7 0x82a5a174a453a281547150217150))).map Grid.toRows)
private def box1373_3_gram8_run24 : Option (Grid 12) := box1373_3_gram8_run24Rows.map Grid.ofRows
private theorem box1373_3_gram8_run24_eq : (box1373_3_gram8_run16.bind (run row1373Orientation.signs 7 0x82a5a174a453a281547150217150)) = box1373_3_gram8_run24 := by decide +kernel

private theorem box1373_3_gram8_run : box1373_3_gram7_left.bind (run row1373Orientation.signs 31 0x82a5a174a453a2815471502171502150502121508175a174a453547150217150215050212150502121505021215064305021215050212150712050212150) = box1373_3_gram8_run24 :=
  run_from_eq row1373Orientation.signs 8 23 0x82a5a174a453a2815471502171502150502121508175a174a453547150217150215050212150502121505021215064305021215050212150712050212150 box1373_3_gram8_run0_eq (run_from_eq row1373Orientation.signs 8 15 0x82a5a174a453a2815471502171502150502121508175a174a4535471502171502150502121505021215050212150 box1373_3_gram8_run8_eq (run_from_eq row1373Orientation.signs 8 7 0x82a5a174a453a2815471502171502150502121508175a174a45354715021 box1373_3_gram8_run16_eq (box1373_3_gram8_run24_eq)))

private def box1373_3_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row1373Orientation.signs box1373_3_gram8_run24 0 0 3 5 (-72921182739801) false).map Grid.toRows)
private def box1373_3_gram8_left : Option (Grid 12) := box1373_3_gram8_leftRows.map Grid.ofRows
private theorem box1373_3_gram8_left_eq : splitChild? row1373Orientation.signs box1373_3_gram8_run24 0 0 3 5 (-72921182739801) false = box1373_3_gram8_left := by decide +kernel

private def box1373_3_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row1373Orientation.signs box1373_3_gram8_run24 0 0 3 5 (-72921182739801) true).map Grid.toRows)
private def box1373_3_gram8_right : Option (Grid 12) := box1373_3_gram8_rightRows.map Grid.ofRows
private theorem box1373_3_gram8_right_eq : splitChild? row1373Orientation.signs box1373_3_gram8_run24 0 0 3 5 (-72921182739801) true = box1373_3_gram8_right := by decide +kernel

private def box1373_3_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_3_gram8_left.bind (run row1373Orientation.signs 8 0x31a661a5a174a3546542425164315470a450a150642061205410421061a843a740a7a186a174a054a873a063a453603264814251843140315470a35061205410321040a781753175a354a054a453a062a28154715021547082507150215064a740a782a5a17470838053a062a0526032a28180314031502171502150321076a8a48782a5a375817531758075a1748753a453a2815471502171502150))).map Grid.toRows)
private def box1373_3_gram9_run0 : Option (Grid 12) := box1373_3_gram9_run0Rows.map Grid.ofRows
private theorem box1373_3_gram9_run0_eq : (box1373_3_gram8_left.bind (run row1373Orientation.signs 8 0x31a661a5a174a3546542425164315470a450a150642061205410421061a843a740a7a186a174a054a873a063a453603264814251843140315470a35061205410321040a781753175a354a054a453a062a28154715021547082507150215064a740a782a5a17470838053a062a0526032a28180314031502171502150321076a8a48782a5a375817531758075a1748753a453a2815471502171502150)) = box1373_3_gram9_run0 := by decide +kernel

private def box1373_3_gram9_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_3_gram9_run0.bind (run row1373Orientation.signs 8 0x31a661a5a174a3546542425164315470a450a150642061205410421061a843a740a7a186a174a054a873a063a453603264814251843140315470a35061205410321040a781753175a354a054a453a062a28154715021547082507150215064a740a782a5a17470838053a062a0526032a28180314031502171502150321076a8a48782a5a375817531758075))).map Grid.toRows)
private def box1373_3_gram9_run8 : Option (Grid 12) := box1373_3_gram9_run8Rows.map Grid.ofRows
private theorem box1373_3_gram9_run8_eq : (box1373_3_gram9_run0.bind (run row1373Orientation.signs 8 0x31a661a5a174a3546542425164315470a450a150642061205410421061a843a740a7a186a174a054a873a063a453603264814251843140315470a35061205410321040a781753175a354a054a453a062a28154715021547082507150215064a740a782a5a17470838053a062a0526032a28180314031502171502150321076a8a48782a5a375817531758075)) = box1373_3_gram9_run8 := by decide +kernel

private def box1373_3_gram9_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_3_gram9_run8.bind (run row1373Orientation.signs 8 0x31a661a5a174a3546542425164315470a450a150642061205410421061a843a740a7a186a174a054a873a063a453603264814251843140315470a35061205410321040a781753175a354a054a453a062a28154715021547082507150215064a740a782a5a17470838053a062a0526032a28180314031502171502150))).map Grid.toRows)
private def box1373_3_gram9_run16 : Option (Grid 12) := box1373_3_gram9_run16Rows.map Grid.ofRows
private theorem box1373_3_gram9_run16_eq : (box1373_3_gram9_run8.bind (run row1373Orientation.signs 8 0x31a661a5a174a3546542425164315470a450a150642061205410421061a843a740a7a186a174a054a873a063a453603264814251843140315470a35061205410321040a781753175a354a054a453a062a28154715021547082507150215064a740a782a5a17470838053a062a0526032a28180314031502171502150)) = box1373_3_gram9_run16 := by decide +kernel

private def box1373_3_gram9_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_3_gram9_run16.bind (run row1373Orientation.signs 8 0x31a661a5a174a3546542425164315470a450a150642061205410421061a843a740a7a186a174a054a873a063a453603264814251843140315470a35061205410321040a781753175a354a054a453a062a28154715021547082507150215064a740a782a5a17470838053a062))).map Grid.toRows)
private def box1373_3_gram9_run24 : Option (Grid 12) := box1373_3_gram9_run24Rows.map Grid.ofRows
private theorem box1373_3_gram9_run24_eq : (box1373_3_gram9_run16.bind (run row1373Orientation.signs 8 0x31a661a5a174a3546542425164315470a450a150642061205410421061a843a740a7a186a174a054a873a063a453603264814251843140315470a35061205410321040a781753175a354a054a453a062a28154715021547082507150215064a740a782a5a17470838053a062)) = box1373_3_gram9_run24 := by decide +kernel

private def box1373_3_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_3_gram9_run24.bind (run row1373Orientation.signs 8 0x31a661a5a174a3546542425164315470a450a150642061205410421061a843a740a7a186a174a054a873a063a453603264814251843140315470a35061205410321040a781753175a354a054a453a062a28154715021547082507150))).map Grid.toRows)
private def box1373_3_gram9_run32 : Option (Grid 12) := box1373_3_gram9_run32Rows.map Grid.ofRows
private theorem box1373_3_gram9_run32_eq : (box1373_3_gram9_run24.bind (run row1373Orientation.signs 8 0x31a661a5a174a3546542425164315470a450a150642061205410421061a843a740a7a186a174a054a873a063a453603264814251843140315470a35061205410321040a781753175a354a054a453a062a28154715021547082507150)) = box1373_3_gram9_run32 := by decide +kernel

private def box1373_3_gram9_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_3_gram9_run32.bind (run row1373Orientation.signs 8 0x31a661a5a174a3546542425164315470a450a150642061205410421061a843a740a7a186a174a054a873a063a453603264814251843140315470a35061205410321040a781753175a354a054))).map Grid.toRows)
private def box1373_3_gram9_run40 : Option (Grid 12) := box1373_3_gram9_run40Rows.map Grid.ofRows
private theorem box1373_3_gram9_run40_eq : (box1373_3_gram9_run32.bind (run row1373Orientation.signs 8 0x31a661a5a174a3546542425164315470a450a150642061205410421061a843a740a7a186a174a054a873a063a453603264814251843140315470a35061205410321040a781753175a354a054)) = box1373_3_gram9_run40 := by decide +kernel

private def box1373_3_gram9_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_3_gram9_run40.bind (run row1373Orientation.signs 8 0x31a661a5a174a3546542425164315470a450a150642061205410421061a843a740a7a186a174a054a873a063a453603264814251843140315470a350))).map Grid.toRows)
private def box1373_3_gram9_run48 : Option (Grid 12) := box1373_3_gram9_run48Rows.map Grid.ofRows
private theorem box1373_3_gram9_run48_eq : (box1373_3_gram9_run40.bind (run row1373Orientation.signs 8 0x31a661a5a174a3546542425164315470a450a150642061205410421061a843a740a7a186a174a054a873a063a453603264814251843140315470a350)) = box1373_3_gram9_run48 := by decide +kernel

private def box1373_3_gram9_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_3_gram9_run48.bind (run row1373Orientation.signs 8 0x31a661a5a174a3546542425164315470a450a150642061205410421061a843a740a7a186a174a054a873a063))).map Grid.toRows)
private def box1373_3_gram9_run56 : Option (Grid 12) := box1373_3_gram9_run56Rows.map Grid.ofRows
private theorem box1373_3_gram9_run56_eq : (box1373_3_gram9_run48.bind (run row1373Orientation.signs 8 0x31a661a5a174a3546542425164315470a450a150642061205410421061a843a740a7a186a174a054a873a063)) = box1373_3_gram9_run56 := by decide +kernel

private def box1373_3_gram9_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_3_gram9_run56.bind (run row1373Orientation.signs 8 0x31a661a5a174a3546542425164315470a450a1506420612054104210))).map Grid.toRows)
private def box1373_3_gram9_run64 : Option (Grid 12) := box1373_3_gram9_run64Rows.map Grid.ofRows
private theorem box1373_3_gram9_run64_eq : (box1373_3_gram9_run56.bind (run row1373Orientation.signs 8 0x31a661a5a174a3546542425164315470a450a1506420612054104210)) = box1373_3_gram9_run64 := by decide +kernel

private def box1373_3_gram9_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_3_gram9_run64.bind (run row1373Orientation.signs 6 0x31a661a5a174a35465424251))).map Grid.toRows)
private def box1373_3_gram9_run72 : Option (Grid 12) := box1373_3_gram9_run72Rows.map Grid.ofRows
private theorem box1373_3_gram9_run72_eq : (box1373_3_gram9_run64.bind (run row1373Orientation.signs 6 0x31a661a5a174a35465424251)) = box1373_3_gram9_run72 := by decide +kernel

private theorem box1373_3_gram9_run : box1373_3_gram8_left.bind (run row1373Orientation.signs 78 0x31a661a5a174a3546542425164315470a450a150642061205410421061a843a740a7a186a174a054a873a063a453603264814251843140315470a35061205410321040a781753175a354a054a453a062a28154715021547082507150215064a740a782a5a17470838053a062a0526032a28180314031502171502150321076a8a48782a5a375817531758075a1748753a453a2815471502171502150) = box1373_3_gram9_run72 :=
  run_from_eq row1373Orientation.signs 8 70 0x31a661a5a174a3546542425164315470a450a150642061205410421061a843a740a7a186a174a054a873a063a453603264814251843140315470a35061205410321040a781753175a354a054a453a062a28154715021547082507150215064a740a782a5a17470838053a062a0526032a28180314031502171502150321076a8a48782a5a375817531758075a1748753a453a2815471502171502150 box1373_3_gram9_run0_eq (run_from_eq row1373Orientation.signs 8 62 0x31a661a5a174a3546542425164315470a450a150642061205410421061a843a740a7a186a174a054a873a063a453603264814251843140315470a35061205410321040a781753175a354a054a453a062a28154715021547082507150215064a740a782a5a17470838053a062a0526032a28180314031502171502150321076a8a48782a5a375817531758075 box1373_3_gram9_run8_eq (run_from_eq row1373Orientation.signs 8 54 0x31a661a5a174a3546542425164315470a450a150642061205410421061a843a740a7a186a174a054a873a063a453603264814251843140315470a35061205410321040a781753175a354a054a453a062a28154715021547082507150215064a740a782a5a17470838053a062a0526032a28180314031502171502150 box1373_3_gram9_run16_eq (run_from_eq row1373Orientation.signs 8 46 0x31a661a5a174a3546542425164315470a450a150642061205410421061a843a740a7a186a174a054a873a063a453603264814251843140315470a35061205410321040a781753175a354a054a453a062a28154715021547082507150215064a740a782a5a17470838053a062 box1373_3_gram9_run24_eq (run_from_eq row1373Orientation.signs 8 38 0x31a661a5a174a3546542425164315470a450a150642061205410421061a843a740a7a186a174a054a873a063a453603264814251843140315470a35061205410321040a781753175a354a054a453a062a28154715021547082507150 box1373_3_gram9_run32_eq (run_from_eq row1373Orientation.signs 8 30 0x31a661a5a174a3546542425164315470a450a150642061205410421061a843a740a7a186a174a054a873a063a453603264814251843140315470a35061205410321040a781753175a354a054 box1373_3_gram9_run40_eq (run_from_eq row1373Orientation.signs 8 22 0x31a661a5a174a3546542425164315470a450a150642061205410421061a843a740a7a186a174a054a873a063a453603264814251843140315470a350 box1373_3_gram9_run48_eq (run_from_eq row1373Orientation.signs 8 14 0x31a661a5a174a3546542425164315470a450a150642061205410421061a843a740a7a186a174a054a873a063 box1373_3_gram9_run56_eq (run_from_eq row1373Orientation.signs 8 6 0x31a661a5a174a3546542425164315470a450a1506420612054104210 box1373_3_gram9_run64_eq (box1373_3_gram9_run72_eq)))))))))

def box1373_3_gram9 : Tree 12 := .close 78 0x31a661a5a174a3546542425164315470a450a150642061205410421061a843a740a7a186a174a054a873a063a453603264814251843140315470a35061205410321040a781753175a354a054a453a062a28154715021547082507150215064a740a782a5a17470838053a062a0526032a28180314031502171502150321076a8a48782a5a375817531758075a1748753a453a2815471502171502150
private theorem box1373_3_gram9_checked : box1373_3_gram9.checkToFrom row1373Orientation.signs (fun _ => false) box1373_3_gram8_left = true :=
  Tree.checkToFrom_close_eq box1373_3_gram9_run (by decide +kernel)

private def box1373_3_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_3_gram8_right.bind (run row1373Orientation.signs 8 0xa0545473a063a453a3626032a3513251543131503210))).map Grid.toRows)
private def box1373_3_gram10_run0 : Option (Grid 12) := box1373_3_gram10_run0Rows.map Grid.ofRows
private theorem box1373_3_gram10_run0_eq : (box1373_3_gram8_right.bind (run row1373Orientation.signs 8 0xa0545473a063a453a3626032a3513251543131503210)) = box1373_3_gram10_run0 := by decide +kernel

private def box1373_3_gram10_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_3_gram10_run0.bind (run row1373Orientation.signs 3 0xa0545473a063))).map Grid.toRows)
private def box1373_3_gram10_run8 : Option (Grid 12) := box1373_3_gram10_run8Rows.map Grid.ofRows
private theorem box1373_3_gram10_run8_eq : (box1373_3_gram10_run0.bind (run row1373Orientation.signs 3 0xa0545473a063)) = box1373_3_gram10_run8 := by decide +kernel

private theorem box1373_3_gram10_run : box1373_3_gram8_right.bind (run row1373Orientation.signs 11 0xa0545473a063a453a3626032a3513251543131503210) = box1373_3_gram10_run8 :=
  run_from_eq row1373Orientation.signs 8 3 0xa0545473a063a453a3626032a3513251543131503210 box1373_3_gram10_run0_eq (box1373_3_gram10_run8_eq)

def box1373_3_gram10 : Tree 12 := .close 11 0xa0545473a063a453a3626032a3513251543131503210
private theorem box1373_3_gram10_checked : box1373_3_gram10.checkToFrom row1373Orientation.signs (fun _ => false) box1373_3_gram8_right = true :=
  Tree.checkToFrom_close_eq box1373_3_gram10_run (by decide +kernel)

def box1373_3_gram8 : Tree 12 := .split 31 0x82a5a174a453a2815471502171502150502121508175a174a453547150217150215050212150502121505021215064305021215050212150712050212150 3 5 (-72921182739801) box1373_3_gram9 box1373_3_gram10
private theorem box1373_3_gram8_checked : box1373_3_gram8.checkToFrom row1373Orientation.signs (fun _ => false) box1373_3_gram7_left = true :=
  Tree.checkToFrom_split_eq box1373_3_gram8_run box1373_3_gram8_left_eq box1373_3_gram8_right_eq box1373_3_gram9_checked box1373_3_gram10_checked

private theorem box1373_3_gram11_run : box1373_3_gram7_right.bind (run row1373Orientation.signs 0 0x0) = box1373_3_gram7_right :=
  run_from_zero row1373Orientation.signs 0 box1373_3_gram7_right

private def box1373_3_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row1373Orientation.signs box1373_3_gram7_right 0 0 3 5 (-72921182739801) false).map Grid.toRows)
private def box1373_3_gram11_left : Option (Grid 12) := box1373_3_gram11_leftRows.map Grid.ofRows
private theorem box1373_3_gram11_left_eq : splitChild? row1373Orientation.signs box1373_3_gram7_right 0 0 3 5 (-72921182739801) false = box1373_3_gram11_left := by decide +kernel

private def box1373_3_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row1373Orientation.signs box1373_3_gram7_right 0 0 3 5 (-72921182739801) true).map Grid.toRows)
private def box1373_3_gram11_right : Option (Grid 12) := box1373_3_gram11_rightRows.map Grid.ofRows
private theorem box1373_3_gram11_right_eq : splitChild? row1373Orientation.signs box1373_3_gram7_right 0 0 3 5 (-72921182739801) true = box1373_3_gram11_right := by decide +kernel

private def box1373_3_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_3_gram11_left.bind (run row1373Orientation.signs 8 0x406364304063643064a776a8a487a375547387536053))).map Grid.toRows)
private def box1373_3_gram12_run0 : Option (Grid 12) := box1373_3_gram12_run0Rows.map Grid.ofRows
private theorem box1373_3_gram12_run0_eq : (box1373_3_gram11_left.bind (run row1373Orientation.signs 8 0x406364304063643064a776a8a487a375547387536053)) = box1373_3_gram12_run0 := by decide +kernel

private def box1373_3_gram12_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_3_gram12_run0.bind (run row1373Orientation.signs 3 0x406364304063))).map Grid.toRows)
private def box1373_3_gram12_run8 : Option (Grid 12) := box1373_3_gram12_run8Rows.map Grid.ofRows
private theorem box1373_3_gram12_run8_eq : (box1373_3_gram12_run0.bind (run row1373Orientation.signs 3 0x406364304063)) = box1373_3_gram12_run8 := by decide +kernel

private theorem box1373_3_gram12_run : box1373_3_gram11_left.bind (run row1373Orientation.signs 11 0x406364304063643064a776a8a487a375547387536053) = box1373_3_gram12_run8 :=
  run_from_eq row1373Orientation.signs 8 3 0x406364304063643064a776a8a487a375547387536053 box1373_3_gram12_run0_eq (box1373_3_gram12_run8_eq)

private def box1373_3_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row1373Orientation.signs box1373_3_gram12_run8 0 0 0 5 (87492275760242) false).map Grid.toRows)
private def box1373_3_gram12_left : Option (Grid 12) := box1373_3_gram12_leftRows.map Grid.ofRows
private theorem box1373_3_gram12_left_eq : splitChild? row1373Orientation.signs box1373_3_gram12_run8 0 0 0 5 (87492275760242) false = box1373_3_gram12_left := by decide +kernel

private def box1373_3_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row1373Orientation.signs box1373_3_gram12_run8 0 0 0 5 (87492275760242) true).map Grid.toRows)
private def box1373_3_gram12_right : Option (Grid 12) := box1373_3_gram12_rightRows.map Grid.ofRows
private theorem box1373_3_gram12_right_eq : splitChild? row1373Orientation.signs box1373_3_gram12_run8 0 0 0 5 (87492275760242) true = box1373_3_gram12_right := by decide +kernel

private def box1373_3_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_3_gram12_left.bind (run row1373Orientation.signs 4 0x71507120a0752150))).map Grid.toRows)
private def box1373_3_gram13_run0 : Option (Grid 12) := box1373_3_gram13_run0Rows.map Grid.ofRows
private theorem box1373_3_gram13_run0_eq : (box1373_3_gram12_left.bind (run row1373Orientation.signs 4 0x71507120a0752150)) = box1373_3_gram13_run0 := by decide +kernel

private theorem box1373_3_gram13_run : box1373_3_gram12_left.bind (run row1373Orientation.signs 4 0x71507120a0752150) = box1373_3_gram13_run0 :=
  box1373_3_gram13_run0_eq

private def box1373_3_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row1373Orientation.signs box1373_3_gram13_run0 0 0 3 5 (-93826663185707) false).map Grid.toRows)
private def box1373_3_gram13_left : Option (Grid 12) := box1373_3_gram13_leftRows.map Grid.ofRows
private theorem box1373_3_gram13_left_eq : splitChild? row1373Orientation.signs box1373_3_gram13_run0 0 0 3 5 (-93826663185707) false = box1373_3_gram13_left := by decide +kernel

private def box1373_3_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row1373Orientation.signs box1373_3_gram13_run0 0 0 3 5 (-93826663185707) true).map Grid.toRows)
private def box1373_3_gram13_right : Option (Grid 12) := box1373_3_gram13_rightRows.map Grid.ofRows
private theorem box1373_3_gram13_right_eq : splitChild? row1373Orientation.signs box1373_3_gram13_run0 0 0 3 5 (-93826663185707) true = box1373_3_gram13_right := by decide +kernel

private def box1373_3_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_3_gram13_left.bind (run row1373Orientation.signs 8 0x31a661a5a174a354a453546165206120541061a864a760a740a78673a062a381a25176a8a186a265a861a051a8706520612060a7a1748673a062a251a05176a8a487a18680a5a265a861a8706520612060a7a063a381a051a186a354a87054706120541060a780a5a06340636481a381a05164a7a186a174867384314031612076a8a487a875a3758175317580758753765361536053))).map Grid.toRows)
private def box1373_3_gram14_run0 : Option (Grid 12) := box1373_3_gram14_run0Rows.map Grid.ofRows
private theorem box1373_3_gram14_run0_eq : (box1373_3_gram13_left.bind (run row1373Orientation.signs 8 0x31a661a5a174a354a453546165206120541061a864a760a740a78673a062a381a25176a8a186a265a861a051a8706520612060a7a1748673a062a251a05176a8a487a18680a5a265a861a8706520612060a7a063a381a051a186a354a87054706120541060a780a5a06340636481a381a05164a7a186a174867384314031612076a8a487a875a3758175317580758753765361536053)) = box1373_3_gram14_run0 := by decide +kernel

private def box1373_3_gram14_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_3_gram14_run0.bind (run row1373Orientation.signs 8 0x31a661a5a174a354a453546165206120541061a864a760a740a78673a062a381a25176a8a186a265a861a051a8706520612060a7a1748673a062a251a05176a8a487a18680a5a265a861a8706520612060a7a063a381a051a186a354a87054706120541060a780a5a06340636481a381a05164a7a186a174867384314031612076a8a487a875))).map Grid.toRows)
private def box1373_3_gram14_run8 : Option (Grid 12) := box1373_3_gram14_run8Rows.map Grid.ofRows
private theorem box1373_3_gram14_run8_eq : (box1373_3_gram14_run0.bind (run row1373Orientation.signs 8 0x31a661a5a174a354a453546165206120541061a864a760a740a78673a062a381a25176a8a186a265a861a051a8706520612060a7a1748673a062a251a05176a8a487a18680a5a265a861a8706520612060a7a063a381a051a186a354a87054706120541060a780a5a06340636481a381a05164a7a186a174867384314031612076a8a487a875)) = box1373_3_gram14_run8 := by decide +kernel

private def box1373_3_gram14_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_3_gram14_run8.bind (run row1373Orientation.signs 8 0x31a661a5a174a354a453546165206120541061a864a760a740a78673a062a381a25176a8a186a265a861a051a8706520612060a7a1748673a062a251a05176a8a487a18680a5a265a861a8706520612060a7a063a381a051a186a354a87054706120541060a780a5a06340636481a381a05164a7a186))).map Grid.toRows)
private def box1373_3_gram14_run16 : Option (Grid 12) := box1373_3_gram14_run16Rows.map Grid.ofRows
private theorem box1373_3_gram14_run16_eq : (box1373_3_gram14_run8.bind (run row1373Orientation.signs 8 0x31a661a5a174a354a453546165206120541061a864a760a740a78673a062a381a25176a8a186a265a861a051a8706520612060a7a1748673a062a251a05176a8a487a18680a5a265a861a8706520612060a7a063a381a051a186a354a87054706120541060a780a5a06340636481a381a05164a7a186)) = box1373_3_gram14_run16 := by decide +kernel

private def box1373_3_gram14_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_3_gram14_run16.bind (run row1373Orientation.signs 8 0x31a661a5a174a354a453546165206120541061a864a760a740a78673a062a381a25176a8a186a265a861a051a8706520612060a7a1748673a062a251a05176a8a487a18680a5a265a861a8706520612060a7a063a381a051a186a354a87054706120541060a7))).map Grid.toRows)
private def box1373_3_gram14_run24 : Option (Grid 12) := box1373_3_gram14_run24Rows.map Grid.ofRows
private theorem box1373_3_gram14_run24_eq : (box1373_3_gram14_run16.bind (run row1373Orientation.signs 8 0x31a661a5a174a354a453546165206120541061a864a760a740a78673a062a381a25176a8a186a265a861a051a8706520612060a7a1748673a062a251a05176a8a487a18680a5a265a861a8706520612060a7a063a381a051a186a354a87054706120541060a7)) = box1373_3_gram14_run24 := by decide +kernel

private def box1373_3_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_3_gram14_run24.bind (run row1373Orientation.signs 8 0x31a661a5a174a354a453546165206120541061a864a760a740a78673a062a381a25176a8a186a265a861a051a8706520612060a7a1748673a062a251a05176a8a487a18680a5a265a861a8706520612060a7a063a381))).map Grid.toRows)
private def box1373_3_gram14_run32 : Option (Grid 12) := box1373_3_gram14_run32Rows.map Grid.ofRows
private theorem box1373_3_gram14_run32_eq : (box1373_3_gram14_run24.bind (run row1373Orientation.signs 8 0x31a661a5a174a354a453546165206120541061a864a760a740a78673a062a381a25176a8a186a265a861a051a8706520612060a7a1748673a062a251a05176a8a487a18680a5a265a861a8706520612060a7a063a381)) = box1373_3_gram14_run32 := by decide +kernel

private def box1373_3_gram14_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_3_gram14_run32.bind (run row1373Orientation.signs 8 0x31a661a5a174a354a453546165206120541061a864a760a740a78673a062a381a25176a8a186a265a861a051a8706520612060a7a1748673a062a251a05176a8a487a18680a5))).map Grid.toRows)
private def box1373_3_gram14_run40 : Option (Grid 12) := box1373_3_gram14_run40Rows.map Grid.ofRows
private theorem box1373_3_gram14_run40_eq : (box1373_3_gram14_run32.bind (run row1373Orientation.signs 8 0x31a661a5a174a354a453546165206120541061a864a760a740a78673a062a381a25176a8a186a265a861a051a8706520612060a7a1748673a062a251a05176a8a487a18680a5)) = box1373_3_gram14_run40 := by decide +kernel

private def box1373_3_gram14_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_3_gram14_run40.bind (run row1373Orientation.signs 8 0x31a661a5a174a354a453546165206120541061a864a760a740a78673a062a381a25176a8a186a265a861a051a8706520612060a7a174))).map Grid.toRows)
private def box1373_3_gram14_run48 : Option (Grid 12) := box1373_3_gram14_run48Rows.map Grid.ofRows
private theorem box1373_3_gram14_run48_eq : (box1373_3_gram14_run40.bind (run row1373Orientation.signs 8 0x31a661a5a174a354a453546165206120541061a864a760a740a78673a062a381a25176a8a186a265a861a051a8706520612060a7a174)) = box1373_3_gram14_run48 := by decide +kernel

private def box1373_3_gram14_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_3_gram14_run48.bind (run row1373Orientation.signs 8 0x31a661a5a174a354a453546165206120541061a864a760a740a78673a062a381a25176a8a186))).map Grid.toRows)
private def box1373_3_gram14_run56 : Option (Grid 12) := box1373_3_gram14_run56Rows.map Grid.ofRows
private theorem box1373_3_gram14_run56_eq : (box1373_3_gram14_run48.bind (run row1373Orientation.signs 8 0x31a661a5a174a354a453546165206120541061a864a760a740a78673a062a381a25176a8a186)) = box1373_3_gram14_run56 := by decide +kernel

private def box1373_3_gram14_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_3_gram14_run56.bind (run row1373Orientation.signs 8 0x31a661a5a174a354a453546165206120541061a864a7))).map Grid.toRows)
private def box1373_3_gram14_run64 : Option (Grid 12) := box1373_3_gram14_run64Rows.map Grid.ofRows
private theorem box1373_3_gram14_run64_eq : (box1373_3_gram14_run56.bind (run row1373Orientation.signs 8 0x31a661a5a174a354a453546165206120541061a864a7)) = box1373_3_gram14_run64 := by decide +kernel

private def box1373_3_gram14_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_3_gram14_run64.bind (run row1373Orientation.signs 3 0x31a661a5a174))).map Grid.toRows)
private def box1373_3_gram14_run72 : Option (Grid 12) := box1373_3_gram14_run72Rows.map Grid.ofRows
private theorem box1373_3_gram14_run72_eq : (box1373_3_gram14_run64.bind (run row1373Orientation.signs 3 0x31a661a5a174)) = box1373_3_gram14_run72 := by decide +kernel

private theorem box1373_3_gram14_run : box1373_3_gram13_left.bind (run row1373Orientation.signs 75 0x31a661a5a174a354a453546165206120541061a864a760a740a78673a062a381a25176a8a186a265a861a051a8706520612060a7a1748673a062a251a05176a8a487a18680a5a265a861a8706520612060a7a063a381a051a186a354a87054706120541060a780a5a06340636481a381a05164a7a186a174867384314031612076a8a487a875a3758175317580758753765361536053) = box1373_3_gram14_run72 :=
  run_from_eq row1373Orientation.signs 8 67 0x31a661a5a174a354a453546165206120541061a864a760a740a78673a062a381a25176a8a186a265a861a051a8706520612060a7a1748673a062a251a05176a8a487a18680a5a265a861a8706520612060a7a063a381a051a186a354a87054706120541060a780a5a06340636481a381a05164a7a186a174867384314031612076a8a487a875a3758175317580758753765361536053 box1373_3_gram14_run0_eq (run_from_eq row1373Orientation.signs 8 59 0x31a661a5a174a354a453546165206120541061a864a760a740a78673a062a381a25176a8a186a265a861a051a8706520612060a7a1748673a062a251a05176a8a487a18680a5a265a861a8706520612060a7a063a381a051a186a354a87054706120541060a780a5a06340636481a381a05164a7a186a174867384314031612076a8a487a875 box1373_3_gram14_run8_eq (run_from_eq row1373Orientation.signs 8 51 0x31a661a5a174a354a453546165206120541061a864a760a740a78673a062a381a25176a8a186a265a861a051a8706520612060a7a1748673a062a251a05176a8a487a18680a5a265a861a8706520612060a7a063a381a051a186a354a87054706120541060a780a5a06340636481a381a05164a7a186 box1373_3_gram14_run16_eq (run_from_eq row1373Orientation.signs 8 43 0x31a661a5a174a354a453546165206120541061a864a760a740a78673a062a381a25176a8a186a265a861a051a8706520612060a7a1748673a062a251a05176a8a487a18680a5a265a861a8706520612060a7a063a381a051a186a354a87054706120541060a7 box1373_3_gram14_run24_eq (run_from_eq row1373Orientation.signs 8 35 0x31a661a5a174a354a453546165206120541061a864a760a740a78673a062a381a25176a8a186a265a861a051a8706520612060a7a1748673a062a251a05176a8a487a18680a5a265a861a8706520612060a7a063a381 box1373_3_gram14_run32_eq (run_from_eq row1373Orientation.signs 8 27 0x31a661a5a174a354a453546165206120541061a864a760a740a78673a062a381a25176a8a186a265a861a051a8706520612060a7a1748673a062a251a05176a8a487a18680a5 box1373_3_gram14_run40_eq (run_from_eq row1373Orientation.signs 8 19 0x31a661a5a174a354a453546165206120541061a864a760a740a78673a062a381a25176a8a186a265a861a051a8706520612060a7a174 box1373_3_gram14_run48_eq (run_from_eq row1373Orientation.signs 8 11 0x31a661a5a174a354a453546165206120541061a864a760a740a78673a062a381a25176a8a186 box1373_3_gram14_run56_eq (run_from_eq row1373Orientation.signs 8 3 0x31a661a5a174a354a453546165206120541061a864a7 box1373_3_gram14_run64_eq (box1373_3_gram14_run72_eq)))))))))

def box1373_3_gram14 : Tree 12 := .close 75 0x31a661a5a174a354a453546165206120541061a864a760a740a78673a062a381a25176a8a186a265a861a051a8706520612060a7a1748673a062a251a05176a8a487a18680a5a265a861a8706520612060a7a063a381a051a186a354a87054706120541060a780a5a06340636481a381a05164a7a186a174867384314031612076a8a487a875a3758175317580758753765361536053
private theorem box1373_3_gram14_checked : box1373_3_gram14.checkToFrom row1373Orientation.signs (fun _ => false) box1373_3_gram13_left = true :=
  Tree.checkToFrom_close_eq box1373_3_gram14_run (by decide +kernel)

private def box1373_3_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_3_gram13_right.bind (run row1373Orientation.signs 4 0x908797a4a4878753))).map Grid.toRows)
private def box1373_3_gram15_run0 : Option (Grid 12) := box1373_3_gram15_run0Rows.map Grid.ofRows
private theorem box1373_3_gram15_run0_eq : (box1373_3_gram13_right.bind (run row1373Orientation.signs 4 0x908797a4a4878753)) = box1373_3_gram15_run0 := by decide +kernel

private theorem box1373_3_gram15_run : box1373_3_gram13_right.bind (run row1373Orientation.signs 4 0x908797a4a4878753) = box1373_3_gram15_run0 :=
  box1373_3_gram15_run0_eq

def box1373_3_gram15 : Tree 12 := .close 4 0x908797a4a4878753
private theorem box1373_3_gram15_checked : box1373_3_gram15.checkToFrom row1373Orientation.signs (fun _ => false) box1373_3_gram13_right = true :=
  Tree.checkToFrom_close_eq box1373_3_gram15_run (by decide +kernel)

def box1373_3_gram13 : Tree 12 := .split 4 0x71507120a0752150 3 5 (-93826663185707) box1373_3_gram14 box1373_3_gram15
private theorem box1373_3_gram13_checked : box1373_3_gram13.checkToFrom row1373Orientation.signs (fun _ => false) box1373_3_gram12_left = true :=
  Tree.checkToFrom_split_eq box1373_3_gram13_run box1373_3_gram13_left_eq box1373_3_gram13_right_eq box1373_3_gram14_checked box1373_3_gram15_checked

private def box1373_3_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_3_gram12_right.bind (run row1373Orientation.signs 8 0xa062605265a1a250a150a1206120a174a074a06360434051a4705470a45064305410a354a0544063a453405154707150643071205410a075a06340636053405121506430))).map Grid.toRows)
private def box1373_3_gram16_run0 : Option (Grid 12) := box1373_3_gram16_run0Rows.map Grid.ofRows
private theorem box1373_3_gram16_run0_eq : (box1373_3_gram12_right.bind (run row1373Orientation.signs 8 0xa062605265a1a250a150a1206120a174a074a06360434051a4705470a45064305410a354a0544063a453405154707150643071205410a075a06340636053405121506430)) = box1373_3_gram16_run0 := by decide +kernel

private def box1373_3_gram16_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_3_gram16_run0.bind (run row1373Orientation.signs 8 0xa062605265a1a250a150a1206120a174a074a06360434051a4705470a45064305410a354a0544063a45340515470715064307120))).map Grid.toRows)
private def box1373_3_gram16_run8 : Option (Grid 12) := box1373_3_gram16_run8Rows.map Grid.ofRows
private theorem box1373_3_gram16_run8_eq : (box1373_3_gram16_run0.bind (run row1373Orientation.signs 8 0xa062605265a1a250a150a1206120a174a074a06360434051a4705470a45064305410a354a0544063a45340515470715064307120)) = box1373_3_gram16_run8 := by decide +kernel

private def box1373_3_gram16_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_3_gram16_run8.bind (run row1373Orientation.signs 8 0xa062605265a1a250a150a1206120a174a074a06360434051a4705470a45064305410a354))).map Grid.toRows)
private def box1373_3_gram16_run16 : Option (Grid 12) := box1373_3_gram16_run16Rows.map Grid.ofRows
private theorem box1373_3_gram16_run16_eq : (box1373_3_gram16_run8.bind (run row1373Orientation.signs 8 0xa062605265a1a250a150a1206120a174a074a06360434051a4705470a45064305410a354)) = box1373_3_gram16_run16 := by decide +kernel

private def box1373_3_gram16_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_3_gram16_run16.bind (run row1373Orientation.signs 8 0xa062605265a1a250a150a1206120a174a074a063))).map Grid.toRows)
private def box1373_3_gram16_run24 : Option (Grid 12) := box1373_3_gram16_run24Rows.map Grid.ofRows
private theorem box1373_3_gram16_run24_eq : (box1373_3_gram16_run16.bind (run row1373Orientation.signs 8 0xa062605265a1a250a150a1206120a174a074a063)) = box1373_3_gram16_run24 := by decide +kernel

private def box1373_3_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_3_gram16_run24.bind (run row1373Orientation.signs 2 0xa0626052))).map Grid.toRows)
private def box1373_3_gram16_run32 : Option (Grid 12) := box1373_3_gram16_run32Rows.map Grid.ofRows
private theorem box1373_3_gram16_run32_eq : (box1373_3_gram16_run24.bind (run row1373Orientation.signs 2 0xa0626052)) = box1373_3_gram16_run32 := by decide +kernel

private theorem box1373_3_gram16_run : box1373_3_gram12_right.bind (run row1373Orientation.signs 34 0xa062605265a1a250a150a1206120a174a074a06360434051a4705470a45064305410a354a0544063a453405154707150643071205410a075a06340636053405121506430) = box1373_3_gram16_run32 :=
  run_from_eq row1373Orientation.signs 8 26 0xa062605265a1a250a150a1206120a174a074a06360434051a4705470a45064305410a354a0544063a453405154707150643071205410a075a06340636053405121506430 box1373_3_gram16_run0_eq (run_from_eq row1373Orientation.signs 8 18 0xa062605265a1a250a150a1206120a174a074a06360434051a4705470a45064305410a354a0544063a45340515470715064307120 box1373_3_gram16_run8_eq (run_from_eq row1373Orientation.signs 8 10 0xa062605265a1a250a150a1206120a174a074a06360434051a4705470a45064305410a354 box1373_3_gram16_run16_eq (run_from_eq row1373Orientation.signs 8 2 0xa062605265a1a250a150a1206120a174a074a063 box1373_3_gram16_run24_eq (box1373_3_gram16_run32_eq))))

def box1373_3_gram16 : Tree 12 := .close 34 0xa062605265a1a250a150a1206120a174a074a06360434051a4705470a45064305410a354a0544063a453405154707150643071205410a075a06340636053405121506430
private theorem box1373_3_gram16_checked : box1373_3_gram16.checkToFrom row1373Orientation.signs (fun _ => false) box1373_3_gram12_right = true :=
  Tree.checkToFrom_close_eq box1373_3_gram16_run (by decide +kernel)

def box1373_3_gram12 : Tree 12 := .split 11 0x406364304063643064a776a8a487a375547387536053 0 5 (87492275760242) box1373_3_gram13 box1373_3_gram16
private theorem box1373_3_gram12_checked : box1373_3_gram12.checkToFrom row1373Orientation.signs (fun _ => false) box1373_3_gram11_left = true :=
  Tree.checkToFrom_split_eq box1373_3_gram12_run box1373_3_gram12_left_eq box1373_3_gram12_right_eq box1373_3_gram13_checked box1373_3_gram16_checked

private def box1373_3_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_3_gram11_right.bind (run row1373Orientation.signs 2 0x80748753))).map Grid.toRows)
private def box1373_3_gram17_run0 : Option (Grid 12) := box1373_3_gram17_run0Rows.map Grid.ofRows
private theorem box1373_3_gram17_run0_eq : (box1373_3_gram11_right.bind (run row1373Orientation.signs 2 0x80748753)) = box1373_3_gram17_run0 := by decide +kernel

private theorem box1373_3_gram17_run : box1373_3_gram11_right.bind (run row1373Orientation.signs 2 0x80748753) = box1373_3_gram17_run0 :=
  box1373_3_gram17_run0_eq

def box1373_3_gram17 : Tree 12 := .close 2 0x80748753
private theorem box1373_3_gram17_checked : box1373_3_gram17.checkToFrom row1373Orientation.signs (fun _ => false) box1373_3_gram11_right = true :=
  Tree.checkToFrom_close_eq box1373_3_gram17_run (by decide +kernel)

def box1373_3_gram11 : Tree 12 := .split 0 0x0 3 5 (-72921182739801) box1373_3_gram12 box1373_3_gram17
private theorem box1373_3_gram11_checked : box1373_3_gram11.checkToFrom row1373Orientation.signs (fun _ => false) box1373_3_gram7_right = true :=
  Tree.checkToFrom_split_eq box1373_3_gram11_run box1373_3_gram11_left_eq box1373_3_gram11_right_eq box1373_3_gram12_checked box1373_3_gram17_checked

def box1373_3_gram7 : Tree 12 := .split 5 0xa385a375538454738753 0 5 (63937605559042) box1373_3_gram8 box1373_3_gram11
private theorem box1373_3_gram7_checked : box1373_3_gram7.checkToFrom row1373Orientation.signs (fun _ => false) box1373_3_gram1_right = true :=
  Tree.checkToFrom_split_eq box1373_3_gram7_run box1373_3_gram7_left_eq box1373_3_gram7_right_eq box1373_3_gram8_checked box1373_3_gram11_checked

def box1373_3_gram1 : Tree 12 := .split 0 0x0 3 5 (-114732143631612) box1373_3_gram2 box1373_3_gram7
private theorem box1373_3_gram1_checked : box1373_3_gram1.checkToFrom row1373Orientation.signs (fun _ => false) box1373_3_gram0_left = true :=
  Tree.checkToFrom_split_eq box1373_3_gram1_run box1373_3_gram1_left_eq box1373_3_gram1_right_eq box1373_3_gram2_checked box1373_3_gram7_checked

private def box1373_3_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_3_gram0_right.bind (run row1373Orientation.signs 8 0x70a6a08680a5a865a074a054a06370637643604340515041a4805470a37064306520541064a780a5a495a084a0637063406376436043405150415470643064a780a5a495a3655384a08460844063764340515470643064a7608340637643643064a780a5a084608376436480643080a5a084608380a5a495a075605240515470))).map Grid.toRows)
private def box1373_3_gram18_run0 : Option (Grid 12) := box1373_3_gram18_run0Rows.map Grid.ofRows
private theorem box1373_3_gram18_run0_eq : (box1373_3_gram0_right.bind (run row1373Orientation.signs 8 0x70a6a08680a5a865a074a054a06370637643604340515041a4805470a37064306520541064a780a5a495a084a0637063406376436043405150415470643064a780a5a495a3655384a08460844063764340515470643064a7608340637643643064a780a5a084608376436480643080a5a084608380a5a495a075605240515470)) = box1373_3_gram18_run0 := by decide +kernel

private def box1373_3_gram18_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_3_gram18_run0.bind (run row1373Orientation.signs 8 0x70a6a08680a5a865a074a054a06370637643604340515041a4805470a37064306520541064a780a5a495a084a0637063406376436043405150415470643064a780a5a495a3655384a08460844063764340515470643064a7608340637643643064a780a5a084608376436480643080a5))).map Grid.toRows)
private def box1373_3_gram18_run8 : Option (Grid 12) := box1373_3_gram18_run8Rows.map Grid.ofRows
private theorem box1373_3_gram18_run8_eq : (box1373_3_gram18_run0.bind (run row1373Orientation.signs 8 0x70a6a08680a5a865a074a054a06370637643604340515041a4805470a37064306520541064a780a5a495a084a0637063406376436043405150415470643064a780a5a495a3655384a08460844063764340515470643064a7608340637643643064a780a5a084608376436480643080a5)) = box1373_3_gram18_run8 := by decide +kernel

private def box1373_3_gram18_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_3_gram18_run8.bind (run row1373Orientation.signs 8 0x70a6a08680a5a865a074a054a06370637643604340515041a4805470a37064306520541064a780a5a495a084a0637063406376436043405150415470643064a780a5a495a3655384a08460844063764340515470643064a76083406376436430))).map Grid.toRows)
private def box1373_3_gram18_run16 : Option (Grid 12) := box1373_3_gram18_run16Rows.map Grid.ofRows
private theorem box1373_3_gram18_run16_eq : (box1373_3_gram18_run8.bind (run row1373Orientation.signs 8 0x70a6a08680a5a865a074a054a06370637643604340515041a4805470a37064306520541064a780a5a495a084a0637063406376436043405150415470643064a780a5a495a3655384a08460844063764340515470643064a76083406376436430)) = box1373_3_gram18_run16 := by decide +kernel

private def box1373_3_gram18_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_3_gram18_run16.bind (run row1373Orientation.signs 8 0x70a6a08680a5a865a074a054a06370637643604340515041a4805470a37064306520541064a780a5a495a084a0637063406376436043405150415470643064a780a5a495a3655384a084608440637643))).map Grid.toRows)
private def box1373_3_gram18_run24 : Option (Grid 12) := box1373_3_gram18_run24Rows.map Grid.ofRows
private theorem box1373_3_gram18_run24_eq : (box1373_3_gram18_run16.bind (run row1373Orientation.signs 8 0x70a6a08680a5a865a074a054a06370637643604340515041a4805470a37064306520541064a780a5a495a084a0637063406376436043405150415470643064a780a5a495a3655384a084608440637643)) = box1373_3_gram18_run24 := by decide +kernel

private def box1373_3_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_3_gram18_run24.bind (run row1373Orientation.signs 8 0x70a6a08680a5a865a074a054a06370637643604340515041a4805470a37064306520541064a780a5a495a084a0637063406376436043405150415470643064a7))).map Grid.toRows)
private def box1373_3_gram18_run32 : Option (Grid 12) := box1373_3_gram18_run32Rows.map Grid.ofRows
private theorem box1373_3_gram18_run32_eq : (box1373_3_gram18_run24.bind (run row1373Orientation.signs 8 0x70a6a08680a5a865a074a054a06370637643604340515041a4805470a37064306520541064a780a5a495a084a0637063406376436043405150415470643064a7)) = box1373_3_gram18_run32 := by decide +kernel

private def box1373_3_gram18_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_3_gram18_run32.bind (run row1373Orientation.signs 8 0x70a6a08680a5a865a074a054a06370637643604340515041a4805470a37064306520541064a780a5a495a084a0637063))).map Grid.toRows)
private def box1373_3_gram18_run40 : Option (Grid 12) := box1373_3_gram18_run40Rows.map Grid.ofRows
private theorem box1373_3_gram18_run40_eq : (box1373_3_gram18_run32.bind (run row1373Orientation.signs 8 0x70a6a08680a5a865a074a054a06370637643604340515041a4805470a37064306520541064a780a5a495a084a0637063)) = box1373_3_gram18_run40 := by decide +kernel

private def box1373_3_gram18_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_3_gram18_run40.bind (run row1373Orientation.signs 8 0x70a6a08680a5a865a074a054a06370637643604340515041a4805470a3706430))).map Grid.toRows)
private def box1373_3_gram18_run48 : Option (Grid 12) := box1373_3_gram18_run48Rows.map Grid.ofRows
private theorem box1373_3_gram18_run48_eq : (box1373_3_gram18_run40.bind (run row1373Orientation.signs 8 0x70a6a08680a5a865a074a054a06370637643604340515041a4805470a3706430)) = box1373_3_gram18_run48 := by decide +kernel

private def box1373_3_gram18_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_3_gram18_run48.bind (run row1373Orientation.signs 8 0x70a6a08680a5a865a074a054a0637063))).map Grid.toRows)
private def box1373_3_gram18_run56 : Option (Grid 12) := box1373_3_gram18_run56Rows.map Grid.ofRows
private theorem box1373_3_gram18_run56_eq : (box1373_3_gram18_run48.bind (run row1373Orientation.signs 8 0x70a6a08680a5a865a074a054a0637063)) = box1373_3_gram18_run56 := by decide +kernel

private theorem box1373_3_gram18_run : box1373_3_gram0_right.bind (run row1373Orientation.signs 64 0x70a6a08680a5a865a074a054a06370637643604340515041a4805470a37064306520541064a780a5a495a084a0637063406376436043405150415470643064a780a5a495a3655384a08460844063764340515470643064a7608340637643643064a780a5a084608376436480643080a5a084608380a5a495a075605240515470) = box1373_3_gram18_run56 :=
  run_from_eq row1373Orientation.signs 8 56 0x70a6a08680a5a865a074a054a06370637643604340515041a4805470a37064306520541064a780a5a495a084a0637063406376436043405150415470643064a780a5a495a3655384a08460844063764340515470643064a7608340637643643064a780a5a084608376436480643080a5a084608380a5a495a075605240515470 box1373_3_gram18_run0_eq (run_from_eq row1373Orientation.signs 8 48 0x70a6a08680a5a865a074a054a06370637643604340515041a4805470a37064306520541064a780a5a495a084a0637063406376436043405150415470643064a780a5a495a3655384a08460844063764340515470643064a7608340637643643064a780a5a084608376436480643080a5 box1373_3_gram18_run8_eq (run_from_eq row1373Orientation.signs 8 40 0x70a6a08680a5a865a074a054a06370637643604340515041a4805470a37064306520541064a780a5a495a084a0637063406376436043405150415470643064a780a5a495a3655384a08460844063764340515470643064a76083406376436430 box1373_3_gram18_run16_eq (run_from_eq row1373Orientation.signs 8 32 0x70a6a08680a5a865a074a054a06370637643604340515041a4805470a37064306520541064a780a5a495a084a0637063406376436043405150415470643064a780a5a495a3655384a084608440637643 box1373_3_gram18_run24_eq (run_from_eq row1373Orientation.signs 8 24 0x70a6a08680a5a865a074a054a06370637643604340515041a4805470a37064306520541064a780a5a495a084a0637063406376436043405150415470643064a7 box1373_3_gram18_run32_eq (run_from_eq row1373Orientation.signs 8 16 0x70a6a08680a5a865a074a054a06370637643604340515041a4805470a37064306520541064a780a5a495a084a0637063 box1373_3_gram18_run40_eq (run_from_eq row1373Orientation.signs 8 8 0x70a6a08680a5a865a074a054a06370637643604340515041a4805470a3706430 box1373_3_gram18_run48_eq (box1373_3_gram18_run56_eq)))))))

def box1373_3_gram18 : Tree 12 := .close 64 0x70a6a08680a5a865a074a054a06370637643604340515041a4805470a37064306520541064a780a5a495a084a0637063406376436043405150415470643064a780a5a495a3655384a08460844063764340515470643064a7608340637643643064a780a5a084608376436480643080a5a084608380a5a495a075605240515470
private theorem box1373_3_gram18_checked : box1373_3_gram18.checkToFrom row1373Orientation.signs (fun _ => false) box1373_3_gram0_right = true :=
  Tree.checkToFrom_close_eq box1373_3_gram18_run (by decide +kernel)

def box1373_3_gram0 : Tree 12 := .split 20 0xa285a86582658431403165a8958696a5a8653184843165a8a8653184843131846582408184313180 0 5 (111046945961443) box1373_3_gram1 box1373_3_gram18
private theorem box1373_3_gram0_checked : box1373_3_gram0.checkToFrom row1373Orientation.signs (fun _ => false) box1373_3_start = true :=
  Tree.checkToFrom_split_eq box1373_3_gram0_run box1373_3_gram0_left_eq box1373_3_gram0_right_eq box1373_3_gram1_checked box1373_3_gram18_checked

def box1373_3 : CoherenceTree 12 := .box box1373_3_gram0

theorem box1373_3_checked : box1373_3.withAngles row1373Pattern row1373Orientation.signs row1373Cuts
    (fun _ _ => false) (204896190859312, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row1373Pattern) (s := row1373Orientation.signs) (cuts := row1373Cuts)
    (finish := (fun _ _ => false)) (b := (204896190859312, 205265626766245)) (t := box1373_3_gram0)
    box1373_3_start_eq box1373_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
