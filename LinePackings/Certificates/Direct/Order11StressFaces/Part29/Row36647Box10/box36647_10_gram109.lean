module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box10.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box10.Bounds

/-! # Gram checks for row 36647 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36647_10_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram108_left.bind (run row36647Orientation.signs 8 0xa26565a2a26565a2a26565a2a26565a2a26565a261a5a2659564))).map Grid.toRows)
private def box36647_10_gram109_run0 : Option (Grid 11) := box36647_10_gram109_run0Rows.map Grid.ofRows
private theorem box36647_10_gram109_run0_eq : (box36647_10_gram108_left.bind (run row36647Orientation.signs 8 0xa26565a2a26565a2a26565a2a26565a2a26565a261a5a2659564)) = box36647_10_gram109_run0 := by decide +kernel

private def box36647_10_gram109_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram109_run0.bind (run row36647Orientation.signs 5 0xa26565a2a26565a2a265))).map Grid.toRows)
private def box36647_10_gram109_run8 : Option (Grid 11) := box36647_10_gram109_run8Rows.map Grid.ofRows
private theorem box36647_10_gram109_run8_eq : (box36647_10_gram109_run0.bind (run row36647Orientation.signs 5 0xa26565a2a26565a2a265)) = box36647_10_gram109_run8 := by decide +kernel

private theorem box36647_10_gram109_run : box36647_10_gram108_left.bind (run row36647Orientation.signs 13 0xa26565a2a26565a2a26565a2a26565a2a26565a261a5a2659564) = box36647_10_gram109_run8 :=
  run_from_eq row36647Orientation.signs 8 5 0xa26565a2a26565a2a26565a2a26565a2a26565a261a5a2659564 box36647_10_gram109_run0_eq (box36647_10_gram109_run8_eq)

private def box36647_10_gram109_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram109_run8 0 0 4 5 (73693011649733) false).map Grid.toRows)
private def box36647_10_gram109_left : Option (Grid 11) := box36647_10_gram109_leftRows.map Grid.ofRows
private theorem box36647_10_gram109_left_eq : splitChild? row36647Orientation.signs box36647_10_gram109_run8 0 0 4 5 (73693011649733) false = box36647_10_gram109_left := by decide +kernel

private def box36647_10_gram109_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram109_run8 0 0 4 5 (73693011649733) true).map Grid.toRows)
private def box36647_10_gram109_right : Option (Grid 11) := box36647_10_gram109_rightRows.map Grid.ofRows
private theorem box36647_10_gram109_right_eq : splitChild? row36647Orientation.signs box36647_10_gram109_run8 0 0 4 5 (73693011649733) true = box36647_10_gram109_right := by decide +kernel

private def box36647_10_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram109_left.bind (run row36647Orientation.signs 8 0xa45242512165615421a66194915465a2))).map Grid.toRows)
private def box36647_10_gram110_run0 : Option (Grid 11) := box36647_10_gram110_run0Rows.map Grid.ofRows
private theorem box36647_10_gram110_run0_eq : (box36647_10_gram109_left.bind (run row36647Orientation.signs 8 0xa45242512165615421a66194915465a2)) = box36647_10_gram110_run0 := by decide +kernel

private theorem box36647_10_gram110_run : box36647_10_gram109_left.bind (run row36647Orientation.signs 8 0xa45242512165615421a66194915465a2) = box36647_10_gram110_run0 :=
  box36647_10_gram110_run0_eq

private def box36647_10_gram110_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram110_run0 0 0 4 6 (-173895602054987) false).map Grid.toRows)
private def box36647_10_gram110_left : Option (Grid 11) := box36647_10_gram110_leftRows.map Grid.ofRows
private theorem box36647_10_gram110_left_eq : splitChild? row36647Orientation.signs box36647_10_gram110_run0 0 0 4 6 (-173895602054987) false = box36647_10_gram110_left := by decide +kernel

private def box36647_10_gram110_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram110_run0 0 0 4 6 (-173895602054987) true).map Grid.toRows)
private def box36647_10_gram110_right : Option (Grid 11) := box36647_10_gram110_rightRows.map Grid.ofRows
private theorem box36647_10_gram110_right_eq : splitChild? row36647Orientation.signs box36647_10_gram110_run0 0 0 4 6 (-173895602054987) true = box36647_10_gram110_right := by decide +kernel

private def box36647_10_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram110_left.bind (run row36647Orientation.signs 4 0x5021749586949564))).map Grid.toRows)
private def box36647_10_gram111_run0 : Option (Grid 11) := box36647_10_gram111_run0Rows.map Grid.ofRows
private theorem box36647_10_gram111_run0_eq : (box36647_10_gram110_left.bind (run row36647Orientation.signs 4 0x5021749586949564)) = box36647_10_gram111_run0 := by decide +kernel

private theorem box36647_10_gram111_run : box36647_10_gram110_left.bind (run row36647Orientation.signs 4 0x5021749586949564) = box36647_10_gram111_run0 :=
  box36647_10_gram111_run0_eq

private def box36647_10_gram111_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram111_run0 0 0 4 5 (61167687849076) false).map Grid.toRows)
private def box36647_10_gram111_left : Option (Grid 11) := box36647_10_gram111_leftRows.map Grid.ofRows
private theorem box36647_10_gram111_left_eq : splitChild? row36647Orientation.signs box36647_10_gram111_run0 0 0 4 5 (61167687849076) false = box36647_10_gram111_left := by decide +kernel

private def box36647_10_gram111_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram111_run0 0 0 4 5 (61167687849076) true).map Grid.toRows)
private def box36647_10_gram111_right : Option (Grid 11) := box36647_10_gram111_rightRows.map Grid.ofRows
private theorem box36647_10_gram111_right_eq : splitChild? row36647Orientation.signs box36647_10_gram111_run0 0 0 4 5 (61167687849076) true = box36647_10_gram111_right := by decide +kernel

private def box36647_10_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram111_left.bind (run row36647Orientation.signs 8 0xa765765472547492a06260a172547492a06260a172547492a06260a17254749286a4a96492549154a0626052605190415021a4654265a165216595649154615442514051))).map Grid.toRows)
private def box36647_10_gram112_run0 : Option (Grid 11) := box36647_10_gram112_run0Rows.map Grid.ofRows
private theorem box36647_10_gram112_run0_eq : (box36647_10_gram111_left.bind (run row36647Orientation.signs 8 0xa765765472547492a06260a172547492a06260a172547492a06260a17254749286a4a96492549154a0626052605190415021a4654265a165216595649154615442514051)) = box36647_10_gram112_run0 := by decide +kernel

private def box36647_10_gram112_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram112_run0.bind (run row36647Orientation.signs 8 0xa765765472547492a06260a172547492a06260a172547492a06260a17254749286a4a96492549154a0626052605190415021a465))).map Grid.toRows)
private def box36647_10_gram112_run8 : Option (Grid 11) := box36647_10_gram112_run8Rows.map Grid.ofRows
private theorem box36647_10_gram112_run8_eq : (box36647_10_gram112_run0.bind (run row36647Orientation.signs 8 0xa765765472547492a06260a172547492a06260a172547492a06260a17254749286a4a96492549154a0626052605190415021a465)) = box36647_10_gram112_run8 := by decide +kernel

private def box36647_10_gram112_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram112_run8.bind (run row36647Orientation.signs 8 0xa765765472547492a06260a172547492a06260a172547492a06260a17254749286a4a964))).map Grid.toRows)
private def box36647_10_gram112_run16 : Option (Grid 11) := box36647_10_gram112_run16Rows.map Grid.ofRows
private theorem box36647_10_gram112_run16_eq : (box36647_10_gram112_run8.bind (run row36647Orientation.signs 8 0xa765765472547492a06260a172547492a06260a172547492a06260a17254749286a4a964)) = box36647_10_gram112_run16 := by decide +kernel

private def box36647_10_gram112_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram112_run16.bind (run row36647Orientation.signs 8 0xa765765472547492a06260a172547492a06260a1))).map Grid.toRows)
private def box36647_10_gram112_run24 : Option (Grid 11) := box36647_10_gram112_run24Rows.map Grid.ofRows
private theorem box36647_10_gram112_run24_eq : (box36647_10_gram112_run16.bind (run row36647Orientation.signs 8 0xa765765472547492a06260a172547492a06260a1)) = box36647_10_gram112_run24 := by decide +kernel

private def box36647_10_gram112_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram112_run24.bind (run row36647Orientation.signs 2 0xa7657654))).map Grid.toRows)
private def box36647_10_gram112_run32 : Option (Grid 11) := box36647_10_gram112_run32Rows.map Grid.ofRows
private theorem box36647_10_gram112_run32_eq : (box36647_10_gram112_run24.bind (run row36647Orientation.signs 2 0xa7657654)) = box36647_10_gram112_run32 := by decide +kernel

private theorem box36647_10_gram112_run : box36647_10_gram111_left.bind (run row36647Orientation.signs 34 0xa765765472547492a06260a172547492a06260a172547492a06260a17254749286a4a96492549154a0626052605190415021a4654265a165216595649154615442514051) = box36647_10_gram112_run32 :=
  run_from_eq row36647Orientation.signs 8 26 0xa765765472547492a06260a172547492a06260a172547492a06260a17254749286a4a96492549154a0626052605190415021a4654265a165216595649154615442514051 box36647_10_gram112_run0_eq (run_from_eq row36647Orientation.signs 8 18 0xa765765472547492a06260a172547492a06260a172547492a06260a17254749286a4a96492549154a0626052605190415021a465 box36647_10_gram112_run8_eq (run_from_eq row36647Orientation.signs 8 10 0xa765765472547492a06260a172547492a06260a172547492a06260a17254749286a4a964 box36647_10_gram112_run16_eq (run_from_eq row36647Orientation.signs 8 2 0xa765765472547492a06260a172547492a06260a1 box36647_10_gram112_run24_eq (box36647_10_gram112_run32_eq))))

private def box36647_10_gram112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram112_run32 0 0 4 6 (-186420925855644) false).map Grid.toRows)
private def box36647_10_gram112_left : Option (Grid 11) := box36647_10_gram112_leftRows.map Grid.ofRows
private theorem box36647_10_gram112_left_eq : splitChild? row36647Orientation.signs box36647_10_gram112_run32 0 0 4 6 (-186420925855644) false = box36647_10_gram112_left := by decide +kernel

private def box36647_10_gram112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram112_run32 0 0 4 6 (-186420925855644) true).map Grid.toRows)
private def box36647_10_gram112_right : Option (Grid 11) := box36647_10_gram112_rightRows.map Grid.ofRows
private theorem box36647_10_gram112_right_eq : splitChild? row36647Orientation.signs box36647_10_gram112_run32 0 0 4 6 (-186420925855644) true = box36647_10_gram112_right := by decide +kernel

private def box36647_10_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram112_left.bind (run row36647Orientation.signs 8 0x70212170712072107254715470837492874270a1a75182a980a982a692654265a165216586a48694a96498649564725471546154749290a1))).map Grid.toRows)
private def box36647_10_gram113_run0 : Option (Grid 11) := box36647_10_gram113_run0Rows.map Grid.ofRows
private theorem box36647_10_gram113_run0_eq : (box36647_10_gram112_left.bind (run row36647Orientation.signs 8 0x70212170712072107254715470837492874270a1a75182a980a982a692654265a165216586a48694a96498649564725471546154749290a1)) = box36647_10_gram113_run0 := by decide +kernel

private def box36647_10_gram113_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram113_run0.bind (run row36647Orientation.signs 8 0x70212170712072107254715470837492874270a1a75182a980a982a692654265a165216586a48694))).map Grid.toRows)
private def box36647_10_gram113_run8 : Option (Grid 11) := box36647_10_gram113_run8Rows.map Grid.ofRows
private theorem box36647_10_gram113_run8_eq : (box36647_10_gram113_run0.bind (run row36647Orientation.signs 8 0x70212170712072107254715470837492874270a1a75182a980a982a692654265a165216586a48694)) = box36647_10_gram113_run8 := by decide +kernel

private def box36647_10_gram113_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram113_run8.bind (run row36647Orientation.signs 8 0x70212170712072107254715470837492874270a1a75182a9))).map Grid.toRows)
private def box36647_10_gram113_run16 : Option (Grid 11) := box36647_10_gram113_run16Rows.map Grid.ofRows
private theorem box36647_10_gram113_run16_eq : (box36647_10_gram113_run8.bind (run row36647Orientation.signs 8 0x70212170712072107254715470837492874270a1a75182a9)) = box36647_10_gram113_run16 := by decide +kernel

private def box36647_10_gram113_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram113_run16.bind (run row36647Orientation.signs 4 0x7021217071207210))).map Grid.toRows)
private def box36647_10_gram113_run24 : Option (Grid 11) := box36647_10_gram113_run24Rows.map Grid.ofRows
private theorem box36647_10_gram113_run24_eq : (box36647_10_gram113_run16.bind (run row36647Orientation.signs 4 0x7021217071207210)) = box36647_10_gram113_run24 := by decide +kernel

private theorem box36647_10_gram113_run : box36647_10_gram112_left.bind (run row36647Orientation.signs 28 0x70212170712072107254715470837492874270a1a75182a980a982a692654265a165216586a48694a96498649564725471546154749290a1) = box36647_10_gram113_run24 :=
  run_from_eq row36647Orientation.signs 8 20 0x70212170712072107254715470837492874270a1a75182a980a982a692654265a165216586a48694a96498649564725471546154749290a1 box36647_10_gram113_run0_eq (run_from_eq row36647Orientation.signs 8 12 0x70212170712072107254715470837492874270a1a75182a980a982a692654265a165216586a48694 box36647_10_gram113_run8_eq (run_from_eq row36647Orientation.signs 8 4 0x70212170712072107254715470837492874270a1a75182a9 box36647_10_gram113_run16_eq (box36647_10_gram113_run24_eq)))

def box36647_10_gram113 : Tree 11 := .close 28 0x70212170712072107254715470837492874270a1a75182a980a982a692654265a165216586a48694a96498649564725471546154749290a1
private theorem box36647_10_gram113_checked : box36647_10_gram113.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram112_left = true :=
  Tree.checkToFrom_close_eq box36647_10_gram113_run (by decide +kernel)

private def box36647_10_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram112_right.bind (run row36647Orientation.signs 8 0x40a990a840a8a098a9648073a06260529842874290a170a160a1502182a980a97496a765a46592654265a1652165a9649864956476547154615490a1))).map Grid.toRows)
private def box36647_10_gram114_run0 : Option (Grid 11) := box36647_10_gram114_run0Rows.map Grid.ofRows
private theorem box36647_10_gram114_run0_eq : (box36647_10_gram112_right.bind (run row36647Orientation.signs 8 0x40a990a840a8a098a9648073a06260529842874290a170a160a1502182a980a97496a765a46592654265a1652165a9649864956476547154615490a1)) = box36647_10_gram114_run0 := by decide +kernel

private def box36647_10_gram114_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram114_run0.bind (run row36647Orientation.signs 8 0x40a990a840a8a098a9648073a06260529842874290a170a160a1502182a980a97496a765a46592654265a165))).map Grid.toRows)
private def box36647_10_gram114_run8 : Option (Grid 11) := box36647_10_gram114_run8Rows.map Grid.ofRows
private theorem box36647_10_gram114_run8_eq : (box36647_10_gram114_run0.bind (run row36647Orientation.signs 8 0x40a990a840a8a098a9648073a06260529842874290a170a160a1502182a980a97496a765a46592654265a165)) = box36647_10_gram114_run8 := by decide +kernel

private def box36647_10_gram114_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram114_run8.bind (run row36647Orientation.signs 8 0x40a990a840a8a098a9648073a06260529842874290a170a160a15021))).map Grid.toRows)
private def box36647_10_gram114_run16 : Option (Grid 11) := box36647_10_gram114_run16Rows.map Grid.ofRows
private theorem box36647_10_gram114_run16_eq : (box36647_10_gram114_run8.bind (run row36647Orientation.signs 8 0x40a990a840a8a098a9648073a06260529842874290a170a160a15021)) = box36647_10_gram114_run16 := by decide +kernel

private def box36647_10_gram114_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram114_run16.bind (run row36647Orientation.signs 6 0x40a990a840a8a098a9648073))).map Grid.toRows)
private def box36647_10_gram114_run24 : Option (Grid 11) := box36647_10_gram114_run24Rows.map Grid.ofRows
private theorem box36647_10_gram114_run24_eq : (box36647_10_gram114_run16.bind (run row36647Orientation.signs 6 0x40a990a840a8a098a9648073)) = box36647_10_gram114_run24 := by decide +kernel

private theorem box36647_10_gram114_run : box36647_10_gram112_right.bind (run row36647Orientation.signs 30 0x40a990a840a8a098a9648073a06260529842874290a170a160a1502182a980a97496a765a46592654265a1652165a9649864956476547154615490a1) = box36647_10_gram114_run24 :=
  run_from_eq row36647Orientation.signs 8 22 0x40a990a840a8a098a9648073a06260529842874290a170a160a1502182a980a97496a765a46592654265a1652165a9649864956476547154615490a1 box36647_10_gram114_run0_eq (run_from_eq row36647Orientation.signs 8 14 0x40a990a840a8a098a9648073a06260529842874290a170a160a1502182a980a97496a765a46592654265a165 box36647_10_gram114_run8_eq (run_from_eq row36647Orientation.signs 8 6 0x40a990a840a8a098a9648073a06260529842874290a170a160a15021 box36647_10_gram114_run16_eq (box36647_10_gram114_run24_eq)))

def box36647_10_gram114 : Tree 11 := .close 30 0x40a990a840a8a098a9648073a06260529842874290a170a160a1502182a980a97496a765a46592654265a1652165a9649864956476547154615490a1
private theorem box36647_10_gram114_checked : box36647_10_gram114.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram112_right = true :=
  Tree.checkToFrom_close_eq box36647_10_gram114_run (by decide +kernel)

def box36647_10_gram112 : Tree 11 := .split 34 0xa765765472547492a06260a172547492a06260a172547492a06260a17254749286a4a96492549154a0626052605190415021a4654265a165216595649154615442514051 4 6 (-186420925855644) box36647_10_gram113 box36647_10_gram114
private theorem box36647_10_gram112_checked : box36647_10_gram112.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram111_left = true :=
  Tree.checkToFrom_split_eq box36647_10_gram112_run box36647_10_gram112_left_eq box36647_10_gram112_right_eq box36647_10_gram113_checked box36647_10_gram114_checked

private def box36647_10_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram111_right.bind (run row36647Orientation.signs 8 0x71547492a06260a1a7657165765472547492a06260a172547492a06286a4a96492549154605290415021a4654265a165216595649154615442514051))).map Grid.toRows)
private def box36647_10_gram115_run0 : Option (Grid 11) := box36647_10_gram115_run0Rows.map Grid.ofRows
private theorem box36647_10_gram115_run0_eq : (box36647_10_gram111_right.bind (run row36647Orientation.signs 8 0x71547492a06260a1a7657165765472547492a06260a172547492a06286a4a96492549154605290415021a4654265a165216595649154615442514051)) = box36647_10_gram115_run0 := by decide +kernel

private def box36647_10_gram115_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram115_run0.bind (run row36647Orientation.signs 8 0x71547492a06260a1a7657165765472547492a06260a172547492a06286a4a96492549154605290415021a465))).map Grid.toRows)
private def box36647_10_gram115_run8 : Option (Grid 11) := box36647_10_gram115_run8Rows.map Grid.ofRows
private theorem box36647_10_gram115_run8_eq : (box36647_10_gram115_run0.bind (run row36647Orientation.signs 8 0x71547492a06260a1a7657165765472547492a06260a172547492a06286a4a96492549154605290415021a465)) = box36647_10_gram115_run8 := by decide +kernel

private def box36647_10_gram115_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram115_run8.bind (run row36647Orientation.signs 8 0x71547492a06260a1a7657165765472547492a06260a172547492a062))).map Grid.toRows)
private def box36647_10_gram115_run16 : Option (Grid 11) := box36647_10_gram115_run16Rows.map Grid.ofRows
private theorem box36647_10_gram115_run16_eq : (box36647_10_gram115_run8.bind (run row36647Orientation.signs 8 0x71547492a06260a1a7657165765472547492a06260a172547492a062)) = box36647_10_gram115_run16 := by decide +kernel

private def box36647_10_gram115_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram115_run16.bind (run row36647Orientation.signs 6 0x71547492a06260a1a7657165))).map Grid.toRows)
private def box36647_10_gram115_run24 : Option (Grid 11) := box36647_10_gram115_run24Rows.map Grid.ofRows
private theorem box36647_10_gram115_run24_eq : (box36647_10_gram115_run16.bind (run row36647Orientation.signs 6 0x71547492a06260a1a7657165)) = box36647_10_gram115_run24 := by decide +kernel

private theorem box36647_10_gram115_run : box36647_10_gram111_right.bind (run row36647Orientation.signs 30 0x71547492a06260a1a7657165765472547492a06260a172547492a06286a4a96492549154605290415021a4654265a165216595649154615442514051) = box36647_10_gram115_run24 :=
  run_from_eq row36647Orientation.signs 8 22 0x71547492a06260a1a7657165765472547492a06260a172547492a06286a4a96492549154605290415021a4654265a165216595649154615442514051 box36647_10_gram115_run0_eq (run_from_eq row36647Orientation.signs 8 14 0x71547492a06260a1a7657165765472547492a06260a172547492a06286a4a96492549154605290415021a465 box36647_10_gram115_run8_eq (run_from_eq row36647Orientation.signs 8 6 0x71547492a06260a1a7657165765472547492a06260a172547492a062 box36647_10_gram115_run16_eq (box36647_10_gram115_run24_eq)))

private def box36647_10_gram115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram115_run24 0 0 4 6 (-186420925855644) false).map Grid.toRows)
private def box36647_10_gram115_left : Option (Grid 11) := box36647_10_gram115_leftRows.map Grid.ofRows
private theorem box36647_10_gram115_left_eq : splitChild? row36647Orientation.signs box36647_10_gram115_run24 0 0 4 6 (-186420925855644) false = box36647_10_gram115_left := by decide +kernel

private def box36647_10_gram115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram115_run24 0 0 4 6 (-186420925855644) true).map Grid.toRows)
private def box36647_10_gram115_right : Option (Grid 11) := box36647_10_gram115_rightRows.map Grid.ofRows
private theorem box36647_10_gram115_right_eq : splitChild? row36647Orientation.signs box36647_10_gram115_run24 0 0 4 6 (-186420925855644) true = box36647_10_gram115_right := by decide +kernel

private def box36647_10_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram115_left.bind (run row36647Orientation.signs 8 0x72107254715470837492874270a1a75182a980a942a6a4659265a165a964986495646154a06290a160a1))).map Grid.toRows)
private def box36647_10_gram116_run0 : Option (Grid 11) := box36647_10_gram116_run0Rows.map Grid.ofRows
private theorem box36647_10_gram116_run0_eq : (box36647_10_gram115_left.bind (run row36647Orientation.signs 8 0x72107254715470837492874270a1a75182a980a942a6a4659265a165a964986495646154a06290a160a1)) = box36647_10_gram116_run0 := by decide +kernel

private def box36647_10_gram116_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram116_run0.bind (run row36647Orientation.signs 8 0x72107254715470837492874270a1a75182a980a942a6a4659265))).map Grid.toRows)
private def box36647_10_gram116_run8 : Option (Grid 11) := box36647_10_gram116_run8Rows.map Grid.ofRows
private theorem box36647_10_gram116_run8_eq : (box36647_10_gram116_run0.bind (run row36647Orientation.signs 8 0x72107254715470837492874270a1a75182a980a942a6a4659265)) = box36647_10_gram116_run8 := by decide +kernel

private def box36647_10_gram116_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram116_run8.bind (run row36647Orientation.signs 5 0x72107254715470837492))).map Grid.toRows)
private def box36647_10_gram116_run16 : Option (Grid 11) := box36647_10_gram116_run16Rows.map Grid.ofRows
private theorem box36647_10_gram116_run16_eq : (box36647_10_gram116_run8.bind (run row36647Orientation.signs 5 0x72107254715470837492)) = box36647_10_gram116_run16 := by decide +kernel

private theorem box36647_10_gram116_run : box36647_10_gram115_left.bind (run row36647Orientation.signs 21 0x72107254715470837492874270a1a75182a980a942a6a4659265a165a964986495646154a06290a160a1) = box36647_10_gram116_run16 :=
  run_from_eq row36647Orientation.signs 8 13 0x72107254715470837492874270a1a75182a980a942a6a4659265a165a964986495646154a06290a160a1 box36647_10_gram116_run0_eq (run_from_eq row36647Orientation.signs 8 5 0x72107254715470837492874270a1a75182a980a942a6a4659265 box36647_10_gram116_run8_eq (box36647_10_gram116_run16_eq))

def box36647_10_gram116 : Tree 11 := .close 21 0x72107254715470837492874270a1a75182a980a942a6a4659265a165a964986495646154a06290a160a1
private theorem box36647_10_gram116_checked : box36647_10_gram116.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram115_left = true :=
  Tree.checkToFrom_close_eq box36647_10_gram116_run (by decide +kernel)

private def box36647_10_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram115_right.bind (run row36647Orientation.signs 8 0xa098a9648073a0629842874290a170a160a1a02182a9a765a46592654265a1652165a96498649564916476546154))).map Grid.toRows)
private def box36647_10_gram117_run0 : Option (Grid 11) := box36647_10_gram117_run0Rows.map Grid.ofRows
private theorem box36647_10_gram117_run0_eq : (box36647_10_gram115_right.bind (run row36647Orientation.signs 8 0xa098a9648073a0629842874290a170a160a1a02182a9a765a46592654265a1652165a96498649564916476546154)) = box36647_10_gram117_run0 := by decide +kernel

private def box36647_10_gram117_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram117_run0.bind (run row36647Orientation.signs 8 0xa098a9648073a0629842874290a170a160a1a02182a9a765a46592654265))).map Grid.toRows)
private def box36647_10_gram117_run8 : Option (Grid 11) := box36647_10_gram117_run8Rows.map Grid.ofRows
private theorem box36647_10_gram117_run8_eq : (box36647_10_gram117_run0.bind (run row36647Orientation.signs 8 0xa098a9648073a0629842874290a170a160a1a02182a9a765a46592654265)) = box36647_10_gram117_run8 := by decide +kernel

private def box36647_10_gram117_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram117_run8.bind (run row36647Orientation.signs 7 0xa098a9648073a0629842874290a1))).map Grid.toRows)
private def box36647_10_gram117_run16 : Option (Grid 11) := box36647_10_gram117_run16Rows.map Grid.ofRows
private theorem box36647_10_gram117_run16_eq : (box36647_10_gram117_run8.bind (run row36647Orientation.signs 7 0xa098a9648073a0629842874290a1)) = box36647_10_gram117_run16 := by decide +kernel

private theorem box36647_10_gram117_run : box36647_10_gram115_right.bind (run row36647Orientation.signs 23 0xa098a9648073a0629842874290a170a160a1a02182a9a765a46592654265a1652165a96498649564916476546154) = box36647_10_gram117_run16 :=
  run_from_eq row36647Orientation.signs 8 15 0xa098a9648073a0629842874290a170a160a1a02182a9a765a46592654265a1652165a96498649564916476546154 box36647_10_gram117_run0_eq (run_from_eq row36647Orientation.signs 8 7 0xa098a9648073a0629842874290a170a160a1a02182a9a765a46592654265 box36647_10_gram117_run8_eq (box36647_10_gram117_run16_eq))

def box36647_10_gram117 : Tree 11 := .close 23 0xa098a9648073a0629842874290a170a160a1a02182a9a765a46592654265a1652165a96498649564916476546154
private theorem box36647_10_gram117_checked : box36647_10_gram117.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram115_right = true :=
  Tree.checkToFrom_close_eq box36647_10_gram117_run (by decide +kernel)

def box36647_10_gram115 : Tree 11 := .split 30 0x71547492a06260a1a7657165765472547492a06260a172547492a06286a4a96492549154605290415021a4654265a165216595649154615442514051 4 6 (-186420925855644) box36647_10_gram116 box36647_10_gram117
private theorem box36647_10_gram115_checked : box36647_10_gram115.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram111_right = true :=
  Tree.checkToFrom_split_eq box36647_10_gram115_run box36647_10_gram115_left_eq box36647_10_gram115_right_eq box36647_10_gram116_checked box36647_10_gram117_checked

def box36647_10_gram111 : Tree 11 := .split 4 0x5021749586949564 4 5 (61167687849076) box36647_10_gram112 box36647_10_gram115
private theorem box36647_10_gram111_checked : box36647_10_gram111.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram110_left = true :=
  Tree.checkToFrom_split_eq box36647_10_gram111_run box36647_10_gram111_left_eq box36647_10_gram111_right_eq box36647_10_gram112_checked box36647_10_gram115_checked

private def box36647_10_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram110_right.bind (run row36647Orientation.signs 8 0x7083807387928092984290a170a1a751425182a9a765a1657165a96498649264916476547254715461547492a06286a160a1a46154616451925142519541a4654265216586a4869481949864916491546154a06290626052a4615461645160515021a165216595646154))).map Grid.toRows)
private def box36647_10_gram118_run0 : Option (Grid 11) := box36647_10_gram118_run0Rows.map Grid.ofRows
private theorem box36647_10_gram118_run0_eq : (box36647_10_gram110_right.bind (run row36647Orientation.signs 8 0x7083807387928092984290a170a1a751425182a9a765a1657165a96498649264916476547254715461547492a06286a160a1a46154616451925142519541a4654265216586a4869481949864916491546154a06290626052a4615461645160515021a165216595646154)) = box36647_10_gram118_run0 := by decide +kernel

private def box36647_10_gram118_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram118_run0.bind (run row36647Orientation.signs 8 0x7083807387928092984290a170a1a751425182a9a765a1657165a96498649264916476547254715461547492a06286a160a1a46154616451925142519541a4654265216586a4869481949864916491546154a06290626052a461))).map Grid.toRows)
private def box36647_10_gram118_run8 : Option (Grid 11) := box36647_10_gram118_run8Rows.map Grid.ofRows
private theorem box36647_10_gram118_run8_eq : (box36647_10_gram118_run0.bind (run row36647Orientation.signs 8 0x7083807387928092984290a170a1a751425182a9a765a1657165a96498649264916476547254715461547492a06286a160a1a46154616451925142519541a4654265216586a4869481949864916491546154a06290626052a461)) = box36647_10_gram118_run8 := by decide +kernel

private def box36647_10_gram118_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram118_run8.bind (run row36647Orientation.signs 8 0x7083807387928092984290a170a1a751425182a9a765a1657165a96498649264916476547254715461547492a06286a160a1a46154616451925142519541a4654265216586a486948194))).map Grid.toRows)
private def box36647_10_gram118_run16 : Option (Grid 11) := box36647_10_gram118_run16Rows.map Grid.ofRows
private theorem box36647_10_gram118_run16_eq : (box36647_10_gram118_run8.bind (run row36647Orientation.signs 8 0x7083807387928092984290a170a1a751425182a9a765a1657165a96498649264916476547254715461547492a06286a160a1a46154616451925142519541a4654265216586a486948194)) = box36647_10_gram118_run16 := by decide +kernel

private def box36647_10_gram118_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram118_run16.bind (run row36647Orientation.signs 8 0x7083807387928092984290a170a1a751425182a9a765a1657165a96498649264916476547254715461547492a06286a160a1a461546164519251))).map Grid.toRows)
private def box36647_10_gram118_run24 : Option (Grid 11) := box36647_10_gram118_run24Rows.map Grid.ofRows
private theorem box36647_10_gram118_run24_eq : (box36647_10_gram118_run16.bind (run row36647Orientation.signs 8 0x7083807387928092984290a170a1a751425182a9a765a1657165a96498649264916476547254715461547492a06286a160a1a461546164519251)) = box36647_10_gram118_run24 := by decide +kernel

private def box36647_10_gram118_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram118_run24.bind (run row36647Orientation.signs 8 0x7083807387928092984290a170a1a751425182a9a765a1657165a9649864926491647654725471546154))).map Grid.toRows)
private def box36647_10_gram118_run32 : Option (Grid 11) := box36647_10_gram118_run32Rows.map Grid.ofRows
private theorem box36647_10_gram118_run32_eq : (box36647_10_gram118_run24.bind (run row36647Orientation.signs 8 0x7083807387928092984290a170a1a751425182a9a765a1657165a9649864926491647654725471546154)) = box36647_10_gram118_run32 := by decide +kernel

private def box36647_10_gram118_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram118_run32.bind (run row36647Orientation.signs 8 0x7083807387928092984290a170a1a751425182a9a765a1657165))).map Grid.toRows)
private def box36647_10_gram118_run40 : Option (Grid 11) := box36647_10_gram118_run40Rows.map Grid.ofRows
private theorem box36647_10_gram118_run40_eq : (box36647_10_gram118_run32.bind (run row36647Orientation.signs 8 0x7083807387928092984290a170a1a751425182a9a765a1657165)) = box36647_10_gram118_run40 := by decide +kernel

private def box36647_10_gram118_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram118_run40.bind (run row36647Orientation.signs 5 0x70838073879280929842))).map Grid.toRows)
private def box36647_10_gram118_run48 : Option (Grid 11) := box36647_10_gram118_run48Rows.map Grid.ofRows
private theorem box36647_10_gram118_run48_eq : (box36647_10_gram118_run40.bind (run row36647Orientation.signs 5 0x70838073879280929842)) = box36647_10_gram118_run48 := by decide +kernel

private theorem box36647_10_gram118_run : box36647_10_gram110_right.bind (run row36647Orientation.signs 53 0x7083807387928092984290a170a1a751425182a9a765a1657165a96498649264916476547254715461547492a06286a160a1a46154616451925142519541a4654265216586a4869481949864916491546154a06290626052a4615461645160515021a165216595646154) = box36647_10_gram118_run48 :=
  run_from_eq row36647Orientation.signs 8 45 0x7083807387928092984290a170a1a751425182a9a765a1657165a96498649264916476547254715461547492a06286a160a1a46154616451925142519541a4654265216586a4869481949864916491546154a06290626052a4615461645160515021a165216595646154 box36647_10_gram118_run0_eq (run_from_eq row36647Orientation.signs 8 37 0x7083807387928092984290a170a1a751425182a9a765a1657165a96498649264916476547254715461547492a06286a160a1a46154616451925142519541a4654265216586a4869481949864916491546154a06290626052a461 box36647_10_gram118_run8_eq (run_from_eq row36647Orientation.signs 8 29 0x7083807387928092984290a170a1a751425182a9a765a1657165a96498649264916476547254715461547492a06286a160a1a46154616451925142519541a4654265216586a486948194 box36647_10_gram118_run16_eq (run_from_eq row36647Orientation.signs 8 21 0x7083807387928092984290a170a1a751425182a9a765a1657165a96498649264916476547254715461547492a06286a160a1a461546164519251 box36647_10_gram118_run24_eq (run_from_eq row36647Orientation.signs 8 13 0x7083807387928092984290a170a1a751425182a9a765a1657165a9649864926491647654725471546154 box36647_10_gram118_run32_eq (run_from_eq row36647Orientation.signs 8 5 0x7083807387928092984290a170a1a751425182a9a765a1657165 box36647_10_gram118_run40_eq (box36647_10_gram118_run48_eq))))))

def box36647_10_gram118 : Tree 11 := .close 53 0x7083807387928092984290a170a1a751425182a9a765a1657165a96498649264916476547254715461547492a06286a160a1a46154616451925142519541a4654265216586a4869481949864916491546154a06290626052a4615461645160515021a165216595646154
private theorem box36647_10_gram118_checked : box36647_10_gram118.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram110_right = true :=
  Tree.checkToFrom_close_eq box36647_10_gram118_run (by decide +kernel)

def box36647_10_gram110 : Tree 11 := .split 8 0xa45242512165615421a66194915465a2 4 6 (-173895602054987) box36647_10_gram111 box36647_10_gram118
private theorem box36647_10_gram110_checked : box36647_10_gram110.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram109_left = true :=
  Tree.checkToFrom_split_eq box36647_10_gram110_run box36647_10_gram110_left_eq box36647_10_gram110_right_eq box36647_10_gram111_checked box36647_10_gram118_checked

private def box36647_10_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram109_right.bind (run row36647Orientation.signs 8 0x9062a4526052426564514251502121a5a165615421a66194915465a2))).map Grid.toRows)
private def box36647_10_gram119_run0 : Option (Grid 11) := box36647_10_gram119_run0Rows.map Grid.ofRows
private theorem box36647_10_gram119_run0_eq : (box36647_10_gram109_right.bind (run row36647Orientation.signs 8 0x9062a4526052426564514251502121a5a165615421a66194915465a2)) = box36647_10_gram119_run0 := by decide +kernel

private def box36647_10_gram119_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram119_run0.bind (run row36647Orientation.signs 6 0x9062a4526052426564514251))).map Grid.toRows)
private def box36647_10_gram119_run8 : Option (Grid 11) := box36647_10_gram119_run8Rows.map Grid.ofRows
private theorem box36647_10_gram119_run8_eq : (box36647_10_gram119_run0.bind (run row36647Orientation.signs 6 0x9062a4526052426564514251)) = box36647_10_gram119_run8 := by decide +kernel

private theorem box36647_10_gram119_run : box36647_10_gram109_right.bind (run row36647Orientation.signs 14 0x9062a4526052426564514251502121a5a165615421a66194915465a2) = box36647_10_gram119_run8 :=
  run_from_eq row36647Orientation.signs 8 6 0x9062a4526052426564514251502121a5a165615421a66194915465a2 box36647_10_gram119_run0_eq (box36647_10_gram119_run8_eq)

private def box36647_10_gram119_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram119_run8 0 0 4 6 (-180556598531982) false).map Grid.toRows)
private def box36647_10_gram119_left : Option (Grid 11) := box36647_10_gram119_leftRows.map Grid.ofRows
private theorem box36647_10_gram119_left_eq : splitChild? row36647Orientation.signs box36647_10_gram119_run8 0 0 4 6 (-180556598531982) false = box36647_10_gram119_left := by decide +kernel

private def box36647_10_gram119_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram119_run8 0 0 4 6 (-180556598531982) true).map Grid.toRows)
private def box36647_10_gram119_right : Option (Grid 11) := box36647_10_gram119_rightRows.map Grid.ofRows
private theorem box36647_10_gram119_right_eq : splitChild? row36647Orientation.signs box36647_10_gram119_run8 0 0 4 6 (-180556598531982) true = box36647_10_gram119_right := by decide +kernel

private def box36647_10_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram119_left.bind (run row36647Orientation.signs 8 0xa06260a1a06260a1a06260a192a682a6a9649864a0626052605150217495a465a1652165869495646154))).map Grid.toRows)
private def box36647_10_gram120_run0 : Option (Grid 11) := box36647_10_gram120_run0Rows.map Grid.ofRows
private theorem box36647_10_gram120_run0_eq : (box36647_10_gram119_left.bind (run row36647Orientation.signs 8 0xa06260a1a06260a1a06260a192a682a6a9649864a0626052605150217495a465a1652165869495646154)) = box36647_10_gram120_run0 := by decide +kernel

private def box36647_10_gram120_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram120_run0.bind (run row36647Orientation.signs 8 0xa06260a1a06260a1a06260a192a682a6a9649864a06260526051))).map Grid.toRows)
private def box36647_10_gram120_run8 : Option (Grid 11) := box36647_10_gram120_run8Rows.map Grid.ofRows
private theorem box36647_10_gram120_run8_eq : (box36647_10_gram120_run0.bind (run row36647Orientation.signs 8 0xa06260a1a06260a1a06260a192a682a6a9649864a06260526051)) = box36647_10_gram120_run8 := by decide +kernel

private def box36647_10_gram120_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram120_run8.bind (run row36647Orientation.signs 5 0xa06260a1a06260a1a062))).map Grid.toRows)
private def box36647_10_gram120_run16 : Option (Grid 11) := box36647_10_gram120_run16Rows.map Grid.ofRows
private theorem box36647_10_gram120_run16_eq : (box36647_10_gram120_run8.bind (run row36647Orientation.signs 5 0xa06260a1a06260a1a062)) = box36647_10_gram120_run16 := by decide +kernel

private theorem box36647_10_gram120_run : box36647_10_gram119_left.bind (run row36647Orientation.signs 21 0xa06260a1a06260a1a06260a192a682a6a9649864a0626052605150217495a465a1652165869495646154) = box36647_10_gram120_run16 :=
  run_from_eq row36647Orientation.signs 8 13 0xa06260a1a06260a1a06260a192a682a6a9649864a0626052605150217495a465a1652165869495646154 box36647_10_gram120_run0_eq (run_from_eq row36647Orientation.signs 8 5 0xa06260a1a06260a1a06260a192a682a6a9649864a06260526051 box36647_10_gram120_run8_eq (box36647_10_gram120_run16_eq))

private def box36647_10_gram120_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram120_run16 0 0 4 5 (86218335450390) false).map Grid.toRows)
private def box36647_10_gram120_left : Option (Grid 11) := box36647_10_gram120_leftRows.map Grid.ofRows
private theorem box36647_10_gram120_left_eq : splitChild? row36647Orientation.signs box36647_10_gram120_run16 0 0 4 5 (86218335450390) false = box36647_10_gram120_left := by decide +kernel

private def box36647_10_gram120_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram120_run16 0 0 4 5 (86218335450390) true).map Grid.toRows)
private def box36647_10_gram120_right : Option (Grid 11) := box36647_10_gram120_rightRows.map Grid.ofRows
private theorem box36647_10_gram120_right_eq : splitChild? row36647Orientation.signs box36647_10_gram120_run16 0 0 4 5 (86218335450390) true = box36647_10_gram120_right := by decide +kernel

private def box36647_10_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram120_left.bind (run row36647Orientation.signs 8 0xa075a7657694a084765470838073749240728742a751745140517021712082a980a990a8986472547154708380737492a062874290a170a160a150a1a75182a980a986a4a964986492547254915471547492a062605290a160a1502192a6a765a4654265a165216586a4a96495647654915461547492a062a45260a14251))).map Grid.toRows)
private def box36647_10_gram121_run0 : Option (Grid 11) := box36647_10_gram121_run0Rows.map Grid.ofRows
private theorem box36647_10_gram121_run0_eq : (box36647_10_gram120_left.bind (run row36647Orientation.signs 8 0xa075a7657694a084765470838073749240728742a751745140517021712082a980a990a8986472547154708380737492a062874290a170a160a150a1a75182a980a986a4a964986492547254915471547492a062605290a160a1502192a6a765a4654265a165216586a4a96495647654915461547492a062a45260a14251)) = box36647_10_gram121_run0 := by decide +kernel

private def box36647_10_gram121_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram121_run0.bind (run row36647Orientation.signs 8 0xa075a7657694a084765470838073749240728742a751745140517021712082a980a990a8986472547154708380737492a062874290a170a160a150a1a75182a980a986a4a964986492547254915471547492a062605290a160a1502192a6a765a4654265a165216586a4a9649564))).map Grid.toRows)
private def box36647_10_gram121_run8 : Option (Grid 11) := box36647_10_gram121_run8Rows.map Grid.ofRows
private theorem box36647_10_gram121_run8_eq : (box36647_10_gram121_run0.bind (run row36647Orientation.signs 8 0xa075a7657694a084765470838073749240728742a751745140517021712082a980a990a8986472547154708380737492a062874290a170a160a150a1a75182a980a986a4a964986492547254915471547492a062605290a160a1502192a6a765a4654265a165216586a4a9649564)) = box36647_10_gram121_run8 := by decide +kernel

private def box36647_10_gram121_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram121_run8.bind (run row36647Orientation.signs 8 0xa075a7657694a084765470838073749240728742a751745140517021712082a980a990a8986472547154708380737492a062874290a170a160a150a1a75182a980a986a4a964986492547254915471547492a062605290a160a1502192a6))).map Grid.toRows)
private def box36647_10_gram121_run16 : Option (Grid 11) := box36647_10_gram121_run16Rows.map Grid.ofRows
private theorem box36647_10_gram121_run16_eq : (box36647_10_gram121_run8.bind (run row36647Orientation.signs 8 0xa075a7657694a084765470838073749240728742a751745140517021712082a980a990a8986472547154708380737492a062874290a170a160a150a1a75182a980a986a4a964986492547254915471547492a062605290a160a1502192a6)) = box36647_10_gram121_run16 := by decide +kernel

private def box36647_10_gram121_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram121_run16.bind (run row36647Orientation.signs 8 0xa075a7657694a084765470838073749240728742a751745140517021712082a980a990a8986472547154708380737492a062874290a170a160a150a1a75182a980a986a4a9649864925472549154))).map Grid.toRows)
private def box36647_10_gram121_run24 : Option (Grid 11) := box36647_10_gram121_run24Rows.map Grid.ofRows
private theorem box36647_10_gram121_run24_eq : (box36647_10_gram121_run16.bind (run row36647Orientation.signs 8 0xa075a7657694a084765470838073749240728742a751745140517021712082a980a990a8986472547154708380737492a062874290a170a160a150a1a75182a980a986a4a9649864925472549154)) = box36647_10_gram121_run24 := by decide +kernel

private def box36647_10_gram121_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram121_run24.bind (run row36647Orientation.signs 8 0xa075a7657694a084765470838073749240728742a751745140517021712082a980a990a8986472547154708380737492a062874290a170a160a150a1a751))).map Grid.toRows)
private def box36647_10_gram121_run32 : Option (Grid 11) := box36647_10_gram121_run32Rows.map Grid.ofRows
private theorem box36647_10_gram121_run32_eq : (box36647_10_gram121_run24.bind (run row36647Orientation.signs 8 0xa075a7657694a084765470838073749240728742a751745140517021712082a980a990a8986472547154708380737492a062874290a170a160a150a1a751)) = box36647_10_gram121_run32 := by decide +kernel

private def box36647_10_gram121_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram121_run32.bind (run row36647Orientation.signs 8 0xa075a7657694a084765470838073749240728742a751745140517021712082a980a990a898647254715470838073))).map Grid.toRows)
private def box36647_10_gram121_run40 : Option (Grid 11) := box36647_10_gram121_run40Rows.map Grid.ofRows
private theorem box36647_10_gram121_run40_eq : (box36647_10_gram121_run32.bind (run row36647Orientation.signs 8 0xa075a7657694a084765470838073749240728742a751745140517021712082a980a990a898647254715470838073)) = box36647_10_gram121_run40 := by decide +kernel

private def box36647_10_gram121_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram121_run40.bind (run row36647Orientation.signs 8 0xa075a7657694a084765470838073749240728742a7517451405170217120))).map Grid.toRows)
private def box36647_10_gram121_run48 : Option (Grid 11) := box36647_10_gram121_run48Rows.map Grid.ofRows
private theorem box36647_10_gram121_run48_eq : (box36647_10_gram121_run40.bind (run row36647Orientation.signs 8 0xa075a7657694a084765470838073749240728742a7517451405170217120)) = box36647_10_gram121_run48 := by decide +kernel

private def box36647_10_gram121_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram121_run48.bind (run row36647Orientation.signs 7 0xa075a7657694a084765470838073))).map Grid.toRows)
private def box36647_10_gram121_run56 : Option (Grid 11) := box36647_10_gram121_run56Rows.map Grid.ofRows
private theorem box36647_10_gram121_run56_eq : (box36647_10_gram121_run48.bind (run row36647Orientation.signs 7 0xa075a7657694a084765470838073)) = box36647_10_gram121_run56 := by decide +kernel

private theorem box36647_10_gram121_run : box36647_10_gram120_left.bind (run row36647Orientation.signs 63 0xa075a7657694a084765470838073749240728742a751745140517021712082a980a990a8986472547154708380737492a062874290a170a160a150a1a75182a980a986a4a964986492547254915471547492a062605290a160a1502192a6a765a4654265a165216586a4a96495647654915461547492a062a45260a14251) = box36647_10_gram121_run56 :=
  run_from_eq row36647Orientation.signs 8 55 0xa075a7657694a084765470838073749240728742a751745140517021712082a980a990a8986472547154708380737492a062874290a170a160a150a1a75182a980a986a4a964986492547254915471547492a062605290a160a1502192a6a765a4654265a165216586a4a96495647654915461547492a062a45260a14251 box36647_10_gram121_run0_eq (run_from_eq row36647Orientation.signs 8 47 0xa075a7657694a084765470838073749240728742a751745140517021712082a980a990a8986472547154708380737492a062874290a170a160a150a1a75182a980a986a4a964986492547254915471547492a062605290a160a1502192a6a765a4654265a165216586a4a9649564 box36647_10_gram121_run8_eq (run_from_eq row36647Orientation.signs 8 39 0xa075a7657694a084765470838073749240728742a751745140517021712082a980a990a8986472547154708380737492a062874290a170a160a150a1a75182a980a986a4a964986492547254915471547492a062605290a160a1502192a6 box36647_10_gram121_run16_eq (run_from_eq row36647Orientation.signs 8 31 0xa075a7657694a084765470838073749240728742a751745140517021712082a980a990a8986472547154708380737492a062874290a170a160a150a1a75182a980a986a4a9649864925472549154 box36647_10_gram121_run24_eq (run_from_eq row36647Orientation.signs 8 23 0xa075a7657694a084765470838073749240728742a751745140517021712082a980a990a8986472547154708380737492a062874290a170a160a150a1a751 box36647_10_gram121_run32_eq (run_from_eq row36647Orientation.signs 8 15 0xa075a7657694a084765470838073749240728742a751745140517021712082a980a990a898647254715470838073 box36647_10_gram121_run40_eq (run_from_eq row36647Orientation.signs 8 7 0xa075a7657694a084765470838073749240728742a7517451405170217120 box36647_10_gram121_run48_eq (box36647_10_gram121_run56_eq)))))))

def box36647_10_gram121 : Tree 11 := .close 63 0xa075a7657694a084765470838073749240728742a751745140517021712082a980a990a8986472547154708380737492a062874290a170a160a150a1a75182a980a986a4a964986492547254915471547492a062605290a160a1502192a6a765a4654265a165216586a4a96495647654915461547492a062a45260a14251
private theorem box36647_10_gram121_checked : box36647_10_gram121.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram120_left = true :=
  Tree.checkToFrom_close_eq box36647_10_gram121_run (by decide +kernel)

private def box36647_10_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram120_right.bind (run row36647Orientation.signs 8 0x814081a980a940a88073a06298428742704290a160a1405182a980a992a67492a06260529842504290a1a9614051502182a9a4654265a1652165915461544251))).map Grid.toRows)
private def box36647_10_gram122_run0 : Option (Grid 11) := box36647_10_gram122_run0Rows.map Grid.ofRows
private theorem box36647_10_gram122_run0_eq : (box36647_10_gram120_right.bind (run row36647Orientation.signs 8 0x814081a980a940a88073a06298428742704290a160a1405182a980a992a67492a06260529842504290a1a9614051502182a9a4654265a1652165915461544251)) = box36647_10_gram122_run0 := by decide +kernel

private def box36647_10_gram122_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram122_run0.bind (run row36647Orientation.signs 8 0x814081a980a940a88073a06298428742704290a160a1405182a980a992a67492a06260529842504290a1a96140515021))).map Grid.toRows)
private def box36647_10_gram122_run8 : Option (Grid 11) := box36647_10_gram122_run8Rows.map Grid.ofRows
private theorem box36647_10_gram122_run8_eq : (box36647_10_gram122_run0.bind (run row36647Orientation.signs 8 0x814081a980a940a88073a06298428742704290a160a1405182a980a992a67492a06260529842504290a1a96140515021)) = box36647_10_gram122_run8 := by decide +kernel

private def box36647_10_gram122_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram122_run8.bind (run row36647Orientation.signs 8 0x814081a980a940a88073a06298428742704290a160a1405182a980a992a67492))).map Grid.toRows)
private def box36647_10_gram122_run16 : Option (Grid 11) := box36647_10_gram122_run16Rows.map Grid.ofRows
private theorem box36647_10_gram122_run16_eq : (box36647_10_gram122_run8.bind (run row36647Orientation.signs 8 0x814081a980a940a88073a06298428742704290a160a1405182a980a992a67492)) = box36647_10_gram122_run16 := by decide +kernel

private def box36647_10_gram122_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram122_run16.bind (run row36647Orientation.signs 8 0x814081a980a940a88073a06298428742))).map Grid.toRows)
private def box36647_10_gram122_run24 : Option (Grid 11) := box36647_10_gram122_run24Rows.map Grid.ofRows
private theorem box36647_10_gram122_run24_eq : (box36647_10_gram122_run16.bind (run row36647Orientation.signs 8 0x814081a980a940a88073a06298428742)) = box36647_10_gram122_run24 := by decide +kernel

private theorem box36647_10_gram122_run : box36647_10_gram120_right.bind (run row36647Orientation.signs 32 0x814081a980a940a88073a06298428742704290a160a1405182a980a992a67492a06260529842504290a1a9614051502182a9a4654265a1652165915461544251) = box36647_10_gram122_run24 :=
  run_from_eq row36647Orientation.signs 8 24 0x814081a980a940a88073a06298428742704290a160a1405182a980a992a67492a06260529842504290a1a9614051502182a9a4654265a1652165915461544251 box36647_10_gram122_run0_eq (run_from_eq row36647Orientation.signs 8 16 0x814081a980a940a88073a06298428742704290a160a1405182a980a992a67492a06260529842504290a1a96140515021 box36647_10_gram122_run8_eq (run_from_eq row36647Orientation.signs 8 8 0x814081a980a940a88073a06298428742704290a160a1405182a980a992a67492 box36647_10_gram122_run16_eq (box36647_10_gram122_run24_eq)))

def box36647_10_gram122 : Tree 11 := .close 32 0x814081a980a940a88073a06298428742704290a160a1405182a980a992a67492a06260529842504290a1a9614051502182a9a4654265a1652165915461544251
private theorem box36647_10_gram122_checked : box36647_10_gram122.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram120_right = true :=
  Tree.checkToFrom_close_eq box36647_10_gram122_run (by decide +kernel)

def box36647_10_gram120 : Tree 11 := .split 21 0xa06260a1a06260a1a06260a192a682a6a9649864a0626052605150217495a465a1652165869495646154 4 5 (86218335450390) box36647_10_gram121 box36647_10_gram122
private theorem box36647_10_gram120_checked : box36647_10_gram120.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram119_left = true :=
  Tree.checkToFrom_split_eq box36647_10_gram120_run box36647_10_gram120_left_eq box36647_10_gram120_right_eq box36647_10_gram121_checked box36647_10_gram122_checked

private def box36647_10_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram119_right.bind (run row36647Orientation.signs 1 0x6541))).map Grid.toRows)
private def box36647_10_gram123_run0 : Option (Grid 11) := box36647_10_gram123_run0Rows.map Grid.ofRows
private theorem box36647_10_gram123_run0_eq : (box36647_10_gram119_right.bind (run row36647Orientation.signs 1 0x6541)) = box36647_10_gram123_run0 := by decide +kernel

private theorem box36647_10_gram123_run : box36647_10_gram119_right.bind (run row36647Orientation.signs 1 0x6541) = box36647_10_gram123_run0 :=
  box36647_10_gram123_run0_eq

def box36647_10_gram123 : Tree 11 := .close 1 0x6541
private theorem box36647_10_gram123_checked : box36647_10_gram123.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram119_right = true :=
  Tree.checkToFrom_close_eq box36647_10_gram123_run (by decide +kernel)

def box36647_10_gram119 : Tree 11 := .split 14 0x9062a4526052426564514251502121a5a165615421a66194915465a2 4 6 (-180556598531982) box36647_10_gram120 box36647_10_gram123
private theorem box36647_10_gram119_checked : box36647_10_gram119.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram109_right = true :=
  Tree.checkToFrom_split_eq box36647_10_gram119_run box36647_10_gram119_left_eq box36647_10_gram119_right_eq box36647_10_gram120_checked box36647_10_gram123_checked

def box36647_10_gram109 : Tree 11 := .split 13 0xa26565a2a26565a2a26565a2a26565a2a26565a261a5a2659564 4 5 (73693011649733) box36647_10_gram110 box36647_10_gram119
theorem box36647_10_gram109_checked : box36647_10_gram109.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram108_left = true :=
  Tree.checkToFrom_split_eq box36647_10_gram109_run box36647_10_gram109_left_eq box36647_10_gram109_right_eq box36647_10_gram110_checked box36647_10_gram119_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
