module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part22.Row10678Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part22.Row10678Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 10678 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box10678_14_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row10678Pattern row10678Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
private def box10678_14_start : Option (Grid 12) := box10678_14_startRows.map Grid.ofRows
private theorem box10678_14_start_eq : (some (angleStart row10678Pattern row10678Cuts (209329421742506, 209698857649439))) = box10678_14_start := by decide +kernel

private def box10678_14_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10678_14_start.bind (run row10678Orientation.signs 14 0x32102130321021303210213032102130321074ba9083439121303210))).map Grid.toRows)
private def box10678_14_gram0_run0 : Option (Grid 12) := box10678_14_gram0_run0Rows.map Grid.ofRows
private theorem box10678_14_gram0_run0_eq : (box10678_14_start.bind (run row10678Orientation.signs 14 0x32102130321021303210213032102130321074ba9083439121303210)) = box10678_14_gram0_run0 := by decide +kernel

private theorem box10678_14_gram0_run : box10678_14_start.bind (run row10678Orientation.signs 14 0x32102130321021303210213032102130321074ba9083439121303210) = box10678_14_gram0_run0 :=
  box10678_14_gram0_run0_eq

private def box10678_14_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10678Orientation.signs box10678_14_gram0_run0 0 0 4 7 (-104701788894060) false).map Grid.toRows)
private def box10678_14_gram0_left : Option (Grid 12) := box10678_14_gram0_leftRows.map Grid.ofRows
private theorem box10678_14_gram0_left_eq : splitChild? row10678Orientation.signs box10678_14_gram0_run0 0 0 4 7 (-104701788894060) false = box10678_14_gram0_left := by decide +kernel

private def box10678_14_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10678Orientation.signs box10678_14_gram0_run0 0 0 4 7 (-104701788894060) true).map Grid.toRows)
private def box10678_14_gram0_right : Option (Grid 12) := box10678_14_gram0_rightRows.map Grid.ofRows
private theorem box10678_14_gram0_right_eq : splitChild? row10678Orientation.signs box10678_14_gram0_run0 0 0 4 7 (-104701788894060) true = box10678_14_gram0_right := by decide +kernel

private def box10678_14_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10678_14_gram0_left.bind (run row10678Orientation.signs 8 0x74bab4a774bab4a774bab4a774bab4a7))).map Grid.toRows)
private def box10678_14_gram1_run0 : Option (Grid 12) := box10678_14_gram1_run0Rows.map Grid.ofRows
private theorem box10678_14_gram1_run0_eq : (box10678_14_gram0_left.bind (run row10678Orientation.signs 8 0x74bab4a774bab4a774bab4a774bab4a7)) = box10678_14_gram1_run0 := by decide +kernel

private theorem box10678_14_gram1_run : box10678_14_gram0_left.bind (run row10678Orientation.signs 8 0x74bab4a774bab4a774bab4a774bab4a7) = box10678_14_gram1_run0 :=
  box10678_14_gram1_run0_eq

def box10678_14_gram1 : Tree 12 := .close 8 0x74bab4a774bab4a774bab4a774bab4a7
private theorem box10678_14_gram1_checked : box10678_14_gram1.checkToFrom row10678Orientation.signs (fun _ => false) box10678_14_gram0_left = true :=
  Tree.checkToFrom_close_eq box10678_14_gram1_run (by decide +kernel)

private def box10678_14_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10678_14_gram0_right.bind (run row10678Orientation.signs 6 0x431040314310403143104031))).map Grid.toRows)
private def box10678_14_gram2_run0 : Option (Grid 12) := box10678_14_gram2_run0Rows.map Grid.ofRows
private theorem box10678_14_gram2_run0_eq : (box10678_14_gram0_right.bind (run row10678Orientation.signs 6 0x431040314310403143104031)) = box10678_14_gram2_run0 := by decide +kernel

private theorem box10678_14_gram2_run : box10678_14_gram0_right.bind (run row10678Orientation.signs 6 0x431040314310403143104031) = box10678_14_gram2_run0 :=
  box10678_14_gram2_run0_eq

private def box10678_14_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10678Orientation.signs box10678_14_gram2_run0 0 0 3 4 (99233606396940) false).map Grid.toRows)
private def box10678_14_gram2_left : Option (Grid 12) := box10678_14_gram2_leftRows.map Grid.ofRows
private theorem box10678_14_gram2_left_eq : splitChild? row10678Orientation.signs box10678_14_gram2_run0 0 0 3 4 (99233606396940) false = box10678_14_gram2_left := by decide +kernel

private def box10678_14_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10678Orientation.signs box10678_14_gram2_run0 0 0 3 4 (99233606396940) true).map Grid.toRows)
private def box10678_14_gram2_right : Option (Grid 12) := box10678_14_gram2_rightRows.map Grid.ofRows
private theorem box10678_14_gram2_right_eq : splitChild? row10678Orientation.signs box10678_14_gram2_run0 0 0 3 4 (99233606396940) true = box10678_14_gram2_right := by decide +kernel

private def box10678_14_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10678_14_gram2_left.bind (run row10678Orientation.signs 7 0x4031938490844391538491848143))).map Grid.toRows)
private def box10678_14_gram3_run0 : Option (Grid 12) := box10678_14_gram3_run0Rows.map Grid.ofRows
private theorem box10678_14_gram3_run0_eq : (box10678_14_gram2_left.bind (run row10678Orientation.signs 7 0x4031938490844391538491848143)) = box10678_14_gram3_run0 := by decide +kernel

private theorem box10678_14_gram3_run : box10678_14_gram2_left.bind (run row10678Orientation.signs 7 0x4031938490844391538491848143) = box10678_14_gram3_run0 :=
  box10678_14_gram3_run0_eq

private def box10678_14_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10678Orientation.signs box10678_14_gram3_run0 0 0 4 7 (-67289080423831) false).map Grid.toRows)
private def box10678_14_gram3_left : Option (Grid 12) := box10678_14_gram3_leftRows.map Grid.ofRows
private theorem box10678_14_gram3_left_eq : splitChild? row10678Orientation.signs box10678_14_gram3_run0 0 0 4 7 (-67289080423831) false = box10678_14_gram3_left := by decide +kernel

private def box10678_14_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10678Orientation.signs box10678_14_gram3_run0 0 0 4 7 (-67289080423831) true).map Grid.toRows)
private def box10678_14_gram3_right : Option (Grid 12) := box10678_14_gram3_rightRows.map Grid.ofRows
private theorem box10678_14_gram3_right_eq : splitChild? row10678Orientation.signs box10678_14_gram3_run0 0 0 4 7 (-67289080423831) true = box10678_14_gram3_right := by decide +kernel

private def box10678_14_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10678_14_gram3_left.bind (run row10678Orientation.signs 4 0x75b475baa5b4b4a7))).map Grid.toRows)
private def box10678_14_gram4_run0 : Option (Grid 12) := box10678_14_gram4_run0Rows.map Grid.ofRows
private theorem box10678_14_gram4_run0_eq : (box10678_14_gram3_left.bind (run row10678Orientation.signs 4 0x75b475baa5b4b4a7)) = box10678_14_gram4_run0 := by decide +kernel

private theorem box10678_14_gram4_run : box10678_14_gram3_left.bind (run row10678Orientation.signs 4 0x75b475baa5b4b4a7) = box10678_14_gram4_run0 :=
  box10678_14_gram4_run0_eq

private def box10678_14_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10678Orientation.signs box10678_14_gram4_run0 0 0 3 4 (80446655986000) false).map Grid.toRows)
private def box10678_14_gram4_left : Option (Grid 12) := box10678_14_gram4_leftRows.map Grid.ofRows
private theorem box10678_14_gram4_left_eq : splitChild? row10678Orientation.signs box10678_14_gram4_run0 0 0 3 4 (80446655986000) false = box10678_14_gram4_left := by decide +kernel

private def box10678_14_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10678Orientation.signs box10678_14_gram4_run0 0 0 3 4 (80446655986000) true).map Grid.toRows)
private def box10678_14_gram4_right : Option (Grid 12) := box10678_14_gram4_rightRows.map Grid.ofRows
private theorem box10678_14_gram4_right_eq : splitChild? row10678Orientation.signs box10678_14_gram4_run0 0 0 3 4 (80446655986000) true = box10678_14_gram4_right := by decide +kernel

private def box10678_14_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10678_14_gram4_left.bind (run row10678Orientation.signs 32 0x905295b192b1b95150b4b9a4b0a4b974b1745174b254b1547143b043a04350434391903142105198b375b1a4a194a0945384918451834083a9439543814393415340))).map Grid.toRows)
private def box10678_14_gram5_run0 : Option (Grid 12) := box10678_14_gram5_run0Rows.map Grid.ofRows
private theorem box10678_14_gram5_run0_eq : (box10678_14_gram4_left.bind (run row10678Orientation.signs 32 0x905295b192b1b95150b4b9a4b0a4b974b1745174b254b1547143b043a04350434391903142105198b375b1a4a194a0945384918451834083a9439543814393415340)) = box10678_14_gram5_run0 := by decide +kernel

private def box10678_14_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10678_14_gram5_run0.bind (run row10678Orientation.signs 1 0x9052))).map Grid.toRows)
private def box10678_14_gram5_run32 : Option (Grid 12) := box10678_14_gram5_run32Rows.map Grid.ofRows
private theorem box10678_14_gram5_run32_eq : (box10678_14_gram5_run0.bind (run row10678Orientation.signs 1 0x9052)) = box10678_14_gram5_run32 := by decide +kernel

private theorem box10678_14_gram5_run : box10678_14_gram4_left.bind (run row10678Orientation.signs 33 0x905295b192b1b95150b4b9a4b0a4b974b1745174b254b1547143b043a04350434391903142105198b375b1a4a194a0945384918451834083a9439543814393415340) = box10678_14_gram5_run32 :=
  run_from_eq row10678Orientation.signs 32 1 0x905295b192b1b95150b4b9a4b0a4b974b1745174b254b1547143b043a04350434391903142105198b375b1a4a194a0945384918451834083a9439543814393415340 box10678_14_gram5_run0_eq (box10678_14_gram5_run32_eq)

def box10678_14_gram5 : Tree 12 := .close 33 0x905295b192b1b95150b4b9a4b0a4b974b1745174b254b1547143b043a04350434391903142105198b375b1a4a194a0945384918451834083a9439543814393415340
private theorem box10678_14_gram5_checked : box10678_14_gram5.checkToFrom row10678Orientation.signs (fun _ => false) box10678_14_gram4_left = true :=
  Tree.checkToFrom_close_eq box10678_14_gram5_run (by decide +kernel)

private def box10678_14_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10678_14_gram4_right.bind (run row10678Orientation.signs 26 0x431040988094906292313240429660b46498869464b0b074b073b354b054923153404210b37593845084b0747054804350434031))).map Grid.toRows)
private def box10678_14_gram6_run0 : Option (Grid 12) := box10678_14_gram6_run0Rows.map Grid.ofRows
private theorem box10678_14_gram6_run0_eq : (box10678_14_gram4_right.bind (run row10678Orientation.signs 26 0x431040988094906292313240429660b46498869464b0b074b073b354b054923153404210b37593845084b0747054804350434031)) = box10678_14_gram6_run0 := by decide +kernel

private theorem box10678_14_gram6_run : box10678_14_gram4_right.bind (run row10678Orientation.signs 26 0x431040988094906292313240429660b46498869464b0b074b073b354b054923153404210b37593845084b0747054804350434031) = box10678_14_gram6_run0 :=
  box10678_14_gram6_run0_eq

def box10678_14_gram6 : Tree 12 := .close 26 0x431040988094906292313240429660b46498869464b0b074b073b354b054923153404210b37593845084b0747054804350434031
private theorem box10678_14_gram6_checked : box10678_14_gram6.checkToFrom row10678Orientation.signs (fun _ => false) box10678_14_gram4_right = true :=
  Tree.checkToFrom_close_eq box10678_14_gram6_run (by decide +kernel)

def box10678_14_gram4 : Tree 12 := .split 4 0x75b475baa5b4b4a7 3 4 (80446655986000) box10678_14_gram5 box10678_14_gram6
private theorem box10678_14_gram4_checked : box10678_14_gram4.checkToFrom row10678Orientation.signs (fun _ => false) box10678_14_gram3_left = true :=
  Tree.checkToFrom_split_eq box10678_14_gram4_run box10678_14_gram4_left_eq box10678_14_gram4_right_eq box10678_14_gram5_checked box10678_14_gram6_checked

private def box10678_14_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10678_14_gram3_right.bind (run row10678Orientation.signs 8 0x74304310409880947093907397437043))).map Grid.toRows)
private def box10678_14_gram7_run0 : Option (Grid 12) := box10678_14_gram7_run0Rows.map Grid.ofRows
private theorem box10678_14_gram7_run0_eq : (box10678_14_gram3_right.bind (run row10678Orientation.signs 8 0x74304310409880947093907397437043)) = box10678_14_gram7_run0 := by decide +kernel

private theorem box10678_14_gram7_run : box10678_14_gram3_right.bind (run row10678Orientation.signs 8 0x74304310409880947093907397437043) = box10678_14_gram7_run0 :=
  box10678_14_gram7_run0_eq

def box10678_14_gram7 : Tree 12 := .close 8 0x74304310409880947093907397437043
private theorem box10678_14_gram7_checked : box10678_14_gram7.checkToFrom row10678Orientation.signs (fun _ => false) box10678_14_gram3_right = true :=
  Tree.checkToFrom_close_eq box10678_14_gram7_run (by decide +kernel)

def box10678_14_gram3 : Tree 12 := .split 7 0x4031938490844391538491848143 4 7 (-67289080423831) box10678_14_gram4 box10678_14_gram7
private theorem box10678_14_gram3_checked : box10678_14_gram3.checkToFrom row10678Orientation.signs (fun _ => false) box10678_14_gram2_left = true :=
  Tree.checkToFrom_split_eq box10678_14_gram3_run box10678_14_gram3_left_eq box10678_14_gram3_right_eq box10678_14_gram4_checked box10678_14_gram7_checked

private def box10678_14_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10678_14_gram2_right.bind (run row10678Orientation.signs 22 0x75baa540b4a7b0a490845084a0438043431040314310a094a943403143109384908440314310403143104031))).map Grid.toRows)
private def box10678_14_gram8_run0 : Option (Grid 12) := box10678_14_gram8_run0Rows.map Grid.ofRows
private theorem box10678_14_gram8_run0_eq : (box10678_14_gram2_right.bind (run row10678Orientation.signs 22 0x75baa540b4a7b0a490845084a0438043431040314310a094a943403143109384908440314310403143104031)) = box10678_14_gram8_run0 := by decide +kernel

private theorem box10678_14_gram8_run : box10678_14_gram2_right.bind (run row10678Orientation.signs 22 0x75baa540b4a7b0a490845084a0438043431040314310a094a943403143109384908440314310403143104031) = box10678_14_gram8_run0 :=
  box10678_14_gram8_run0_eq

private def box10678_14_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10678Orientation.signs box10678_14_gram8_run0 0 0 4 7 (-68507079074571) false).map Grid.toRows)
private def box10678_14_gram8_left : Option (Grid 12) := box10678_14_gram8_leftRows.map Grid.ofRows
private theorem box10678_14_gram8_left_eq : splitChild? row10678Orientation.signs box10678_14_gram8_run0 0 0 4 7 (-68507079074571) false = box10678_14_gram8_left := by decide +kernel

private def box10678_14_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10678Orientation.signs box10678_14_gram8_run0 0 0 4 7 (-68507079074571) true).map Grid.toRows)
private def box10678_14_gram8_right : Option (Grid 12) := box10678_14_gram8_rightRows.map Grid.ofRows
private theorem box10678_14_gram8_right_eq : splitChild? row10678Orientation.signs box10678_14_gram8_run0 0 0 4 7 (-68507079074571) true = box10678_14_gram8_right := by decide +kernel

private def box10678_14_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10678_14_gram8_left.bind (run row10678Orientation.signs 32 0xb690b94060b990b6b096b98560b49084b054804390629231403164b09580b8404310649860b4b9a4918490845084b074b0548693b4a79384b07481438043704340316390))).map Grid.toRows)
private def box10678_14_gram9_run0 : Option (Grid 12) := box10678_14_gram9_run0Rows.map Grid.ofRows
private theorem box10678_14_gram9_run0_eq : (box10678_14_gram8_left.bind (run row10678Orientation.signs 32 0xb690b94060b990b6b096b98560b49084b054804390629231403164b09580b8404310649860b4b9a4918490845084b074b0548693b4a79384b07481438043704340316390)) = box10678_14_gram9_run0 := by decide +kernel

private def box10678_14_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10678_14_gram9_run0.bind (run row10678Orientation.signs 2 0xb690b940))).map Grid.toRows)
private def box10678_14_gram9_run32 : Option (Grid 12) := box10678_14_gram9_run32Rows.map Grid.ofRows
private theorem box10678_14_gram9_run32_eq : (box10678_14_gram9_run0.bind (run row10678Orientation.signs 2 0xb690b940)) = box10678_14_gram9_run32 := by decide +kernel

private theorem box10678_14_gram9_run : box10678_14_gram8_left.bind (run row10678Orientation.signs 34 0xb690b94060b990b6b096b98560b49084b054804390629231403164b09580b8404310649860b4b9a4918490845084b074b0548693b4a79384b07481438043704340316390) = box10678_14_gram9_run32 :=
  run_from_eq row10678Orientation.signs 32 2 0xb690b94060b990b6b096b98560b49084b054804390629231403164b09580b8404310649860b4b9a4918490845084b074b0548693b4a79384b07481438043704340316390 box10678_14_gram9_run0_eq (box10678_14_gram9_run32_eq)

def box10678_14_gram9 : Tree 12 := .close 34 0xb690b94060b990b6b096b98560b49084b054804390629231403164b09580b8404310649860b4b9a4918490845084b074b0548693b4a79384b07481438043704340316390
private theorem box10678_14_gram9_checked : box10678_14_gram9.checkToFrom row10678Orientation.signs (fun _ => false) box10678_14_gram8_left = true :=
  Tree.checkToFrom_close_eq box10678_14_gram9_run (by decide +kernel)

private def box10678_14_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10678_14_gram8_right.bind (run row10678Orientation.signs 10 0x7290725075409730908450845074709370434031))).map Grid.toRows)
private def box10678_14_gram10_run0 : Option (Grid 12) := box10678_14_gram10_run0Rows.map Grid.ofRows
private theorem box10678_14_gram10_run0_eq : (box10678_14_gram8_right.bind (run row10678Orientation.signs 10 0x7290725075409730908450845074709370434031)) = box10678_14_gram10_run0 := by decide +kernel

private theorem box10678_14_gram10_run : box10678_14_gram8_right.bind (run row10678Orientation.signs 10 0x7290725075409730908450845074709370434031) = box10678_14_gram10_run0 :=
  box10678_14_gram10_run0_eq

def box10678_14_gram10 : Tree 12 := .close 10 0x7290725075409730908450845074709370434031
private theorem box10678_14_gram10_checked : box10678_14_gram10.checkToFrom row10678Orientation.signs (fun _ => false) box10678_14_gram8_right = true :=
  Tree.checkToFrom_close_eq box10678_14_gram10_run (by decide +kernel)

def box10678_14_gram8 : Tree 12 := .split 22 0x75baa540b4a7b0a490845084a0438043431040314310a094a943403143109384908440314310403143104031 4 7 (-68507079074571) box10678_14_gram9 box10678_14_gram10
private theorem box10678_14_gram8_checked : box10678_14_gram8.checkToFrom row10678Orientation.signs (fun _ => false) box10678_14_gram2_right = true :=
  Tree.checkToFrom_split_eq box10678_14_gram8_run box10678_14_gram8_left_eq box10678_14_gram8_right_eq box10678_14_gram9_checked box10678_14_gram10_checked

def box10678_14_gram2 : Tree 12 := .split 6 0x431040314310403143104031 3 4 (99233606396940) box10678_14_gram3 box10678_14_gram8
private theorem box10678_14_gram2_checked : box10678_14_gram2.checkToFrom row10678Orientation.signs (fun _ => false) box10678_14_gram0_right = true :=
  Tree.checkToFrom_split_eq box10678_14_gram2_run box10678_14_gram2_left_eq box10678_14_gram2_right_eq box10678_14_gram3_checked box10678_14_gram8_checked

def box10678_14_gram0 : Tree 12 := .split 14 0x32102130321021303210213032102130321074ba9083439121303210 4 7 (-104701788894060) box10678_14_gram1 box10678_14_gram2
private theorem box10678_14_gram0_checked : box10678_14_gram0.checkToFrom row10678Orientation.signs (fun _ => false) box10678_14_start = true :=
  Tree.checkToFrom_split_eq box10678_14_gram0_run box10678_14_gram0_left_eq box10678_14_gram0_right_eq box10678_14_gram1_checked box10678_14_gram2_checked

def box10678_14 : CoherenceTree 12 := .box box10678_14_gram0

theorem box10678_14_checked : box10678_14.withAngles row10678Pattern row10678Orientation.signs row10678Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row10678Pattern) (s := row10678Orientation.signs) (cuts := row10678Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box10678_14_gram0)
    box10678_14_start_eq box10678_14_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
