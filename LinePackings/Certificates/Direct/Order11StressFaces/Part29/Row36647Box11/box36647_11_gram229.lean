module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box11.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box11.Bounds

/-! # Gram checks for row 36647 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36647_11_gram229_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram228_left.bind (run row36647Orientation.signs 3 0xa49686946194))).map Grid.toRows)
private def box36647_11_gram229_run0 : Option (Grid 11) := box36647_11_gram229_run0Rows.map Grid.ofRows
private theorem box36647_11_gram229_run0_eq : (box36647_11_gram228_left.bind (run row36647Orientation.signs 3 0xa49686946194)) = box36647_11_gram229_run0 := by decide +kernel

private theorem box36647_11_gram229_run : box36647_11_gram228_left.bind (run row36647Orientation.signs 3 0xa49686946194) = box36647_11_gram229_run0 :=
  box36647_11_gram229_run0_eq

private def box36647_11_gram229_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram229_run0 0 0 5 6 (124518222493661) false).map Grid.toRows)
private def box36647_11_gram229_left : Option (Grid 11) := box36647_11_gram229_leftRows.map Grid.ofRows
private theorem box36647_11_gram229_left_eq : splitChild? row36647Orientation.signs box36647_11_gram229_run0 0 0 5 6 (124518222493661) false = box36647_11_gram229_left := by decide +kernel

private def box36647_11_gram229_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram229_run0 0 0 5 6 (124518222493661) true).map Grid.toRows)
private def box36647_11_gram229_right : Option (Grid 11) := box36647_11_gram229_rightRows.map Grid.ofRows
private theorem box36647_11_gram229_right_eq : splitChild? row36647Orientation.signs box36647_11_gram229_run0 0 0 5 6 (124518222493661) true = box36647_11_gram229_right := by decide +kernel

private def box36647_11_gram230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram229_left.bind (run row36647Orientation.signs 8 0x86a461949154615243a821a6a465a2659564))).map Grid.toRows)
private def box36647_11_gram230_run0 : Option (Grid 11) := box36647_11_gram230_run0Rows.map Grid.ofRows
private theorem box36647_11_gram230_run0_eq : (box36647_11_gram229_left.bind (run row36647Orientation.signs 8 0x86a461949154615243a821a6a465a2659564)) = box36647_11_gram230_run0 := by decide +kernel

private def box36647_11_gram230_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram230_run0.bind (run row36647Orientation.signs 1 0x86a4))).map Grid.toRows)
private def box36647_11_gram230_run8 : Option (Grid 11) := box36647_11_gram230_run8Rows.map Grid.ofRows
private theorem box36647_11_gram230_run8_eq : (box36647_11_gram230_run0.bind (run row36647Orientation.signs 1 0x86a4)) = box36647_11_gram230_run8 := by decide +kernel

private theorem box36647_11_gram230_run : box36647_11_gram229_left.bind (run row36647Orientation.signs 9 0x86a461949154615243a821a6a465a2659564) = box36647_11_gram230_run8 :=
  run_from_eq row36647Orientation.signs 8 1 0x86a461949154615243a821a6a465a2659564 box36647_11_gram230_run0_eq (box36647_11_gram230_run8_eq)

private def box36647_11_gram230_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram230_run8 0 0 4 5 (12231384150709) false).map Grid.toRows)
private def box36647_11_gram230_left : Option (Grid 11) := box36647_11_gram230_leftRows.map Grid.ofRows
private theorem box36647_11_gram230_left_eq : splitChild? row36647Orientation.signs box36647_11_gram230_run8 0 0 4 5 (12231384150709) false = box36647_11_gram230_left := by decide +kernel

private def box36647_11_gram230_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram230_run8 0 0 4 5 (12231384150709) true).map Grid.toRows)
private def box36647_11_gram230_right : Option (Grid 11) := box36647_11_gram230_rightRows.map Grid.ofRows
private theorem box36647_11_gram230_right_eq : splitChild? row36647Orientation.signs box36647_11_gram230_run8 0 0 4 5 (12231384150709) true = box36647_11_gram230_right := by decide +kernel

private def box36647_11_gram231_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram230_left.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a6865485a6865485a6865485a6865485a6865485a6865485a67054605240515041))).map Grid.toRows)
private def box36647_11_gram231_run0 : Option (Grid 11) := box36647_11_gram231_run0Rows.map Grid.ofRows
private theorem box36647_11_gram231_run0_eq : (box36647_11_gram230_left.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a6865485a6865485a6865485a6865485a6865485a6865485a67054605240515041)) = box36647_11_gram231_run0 := by decide +kernel

private def box36647_11_gram231_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram231_run0.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a6865485a6865485a6865485a6865485a6))).map Grid.toRows)
private def box36647_11_gram231_run8 : Option (Grid 11) := box36647_11_gram231_run8Rows.map Grid.ofRows
private theorem box36647_11_gram231_run8_eq : (box36647_11_gram231_run0.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a6865485a6865485a6865485a6865485a6)) = box36647_11_gram231_run8 := by decide +kernel

private def box36647_11_gram231_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram231_run8.bind (run row36647Orientation.signs 7 0x85a6865485a6865485a6865485a6))).map Grid.toRows)
private def box36647_11_gram231_run16 : Option (Grid 11) := box36647_11_gram231_run16Rows.map Grid.ofRows
private theorem box36647_11_gram231_run16_eq : (box36647_11_gram231_run8.bind (run row36647Orientation.signs 7 0x85a6865485a6865485a6865485a6)) = box36647_11_gram231_run16 := by decide +kernel

private theorem box36647_11_gram231_run : box36647_11_gram230_left.bind (run row36647Orientation.signs 23 0x85a6865485a6865485a6865485a6865485a6865485a6865485a6865485a6865485a6865485a67054605240515041) = box36647_11_gram231_run16 :=
  run_from_eq row36647Orientation.signs 8 15 0x85a6865485a6865485a6865485a6865485a6865485a6865485a6865485a6865485a6865485a67054605240515041 box36647_11_gram231_run0_eq (run_from_eq row36647Orientation.signs 8 7 0x85a6865485a6865485a6865485a6865485a6865485a6865485a6865485a6 box36647_11_gram231_run8_eq (box36647_11_gram231_run16_eq))

private def box36647_11_gram231_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram231_run16 0 0 4 6 (-186899799350857) false).map Grid.toRows)
private def box36647_11_gram231_left : Option (Grid 11) := box36647_11_gram231_leftRows.map Grid.ofRows
private theorem box36647_11_gram231_left_eq : splitChild? row36647Orientation.signs box36647_11_gram231_run16 0 0 4 6 (-186899799350857) false = box36647_11_gram231_left := by decide +kernel

private def box36647_11_gram231_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram231_run16 0 0 4 6 (-186899799350857) true).map Grid.toRows)
private def box36647_11_gram231_right : Option (Grid 11) := box36647_11_gram231_rightRows.map Grid.ofRows
private theorem box36647_11_gram231_right_eq : splitChild? row36647Orientation.signs box36647_11_gram231_run16 0 0 4 6 (-186899799350857) true = box36647_11_gram231_right := by decide +kernel

private def box36647_11_gram232_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram231_left.bind (run row36647Orientation.signs 8 0x82303297928686549382821085a6816580658194986485648654925482549154506185a682a642a6869461949564))).map Grid.toRows)
private def box36647_11_gram232_run0 : Option (Grid 11) := box36647_11_gram232_run0Rows.map Grid.ofRows
private theorem box36647_11_gram232_run0_eq : (box36647_11_gram231_left.bind (run row36647Orientation.signs 8 0x82303297928686549382821085a6816580658194986485648654925482549154506185a682a642a6869461949564)) = box36647_11_gram232_run0 := by decide +kernel

private def box36647_11_gram232_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram232_run0.bind (run row36647Orientation.signs 8 0x82303297928686549382821085a681658065819498648564865492548254))).map Grid.toRows)
private def box36647_11_gram232_run8 : Option (Grid 11) := box36647_11_gram232_run8Rows.map Grid.ofRows
private theorem box36647_11_gram232_run8_eq : (box36647_11_gram232_run0.bind (run row36647Orientation.signs 8 0x82303297928686549382821085a681658065819498648564865492548254)) = box36647_11_gram232_run8 := by decide +kernel

private def box36647_11_gram232_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram232_run8.bind (run row36647Orientation.signs 7 0x82303297928686549382821085a6))).map Grid.toRows)
private def box36647_11_gram232_run16 : Option (Grid 11) := box36647_11_gram232_run16Rows.map Grid.ofRows
private theorem box36647_11_gram232_run16_eq : (box36647_11_gram232_run8.bind (run row36647Orientation.signs 7 0x82303297928686549382821085a6)) = box36647_11_gram232_run16 := by decide +kernel

private theorem box36647_11_gram232_run : box36647_11_gram231_left.bind (run row36647Orientation.signs 23 0x82303297928686549382821085a6816580658194986485648654925482549154506185a682a642a6869461949564) = box36647_11_gram232_run16 :=
  run_from_eq row36647Orientation.signs 8 15 0x82303297928686549382821085a6816580658194986485648654925482549154506185a682a642a6869461949564 box36647_11_gram232_run0_eq (run_from_eq row36647Orientation.signs 8 7 0x82303297928686549382821085a681658065819498648564865492548254 box36647_11_gram232_run8_eq (box36647_11_gram232_run16_eq))

def box36647_11_gram232 : Tree 11 := .close 23 0x82303297928686549382821085a6816580658194986485648654925482549154506185a682a642a6869461949564
private theorem box36647_11_gram232_checked : box36647_11_gram232.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram231_left = true :=
  Tree.checkToFrom_close_eq box36647_11_gram232_run (by decide +kernel)

private def box36647_11_gram233_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram231_right.bind (run row36647Orientation.signs 8 0xa58285628230329785a6a286928686548254938280613270821085a692a6a98681658065819498648654925482549154506185a682a642a64265216561949564856486546154))).map Grid.toRows)
private def box36647_11_gram233_run0 : Option (Grid 11) := box36647_11_gram233_run0Rows.map Grid.ofRows
private theorem box36647_11_gram233_run0_eq : (box36647_11_gram231_right.bind (run row36647Orientation.signs 8 0xa58285628230329785a6a286928686548254938280613270821085a692a6a98681658065819498648654925482549154506185a682a642a64265216561949564856486546154)) = box36647_11_gram233_run0 := by decide +kernel

private def box36647_11_gram233_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram233_run0.bind (run row36647Orientation.signs 8 0xa58285628230329785a6a286928686548254938280613270821085a692a6a98681658065819498648654925482549154506185a682a6))).map Grid.toRows)
private def box36647_11_gram233_run8 : Option (Grid 11) := box36647_11_gram233_run8Rows.map Grid.ofRows
private theorem box36647_11_gram233_run8_eq : (box36647_11_gram233_run0.bind (run row36647Orientation.signs 8 0xa58285628230329785a6a286928686548254938280613270821085a692a6a98681658065819498648654925482549154506185a682a6)) = box36647_11_gram233_run8 := by decide +kernel

private def box36647_11_gram233_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram233_run8.bind (run row36647Orientation.signs 8 0xa58285628230329785a6a286928686548254938280613270821085a692a6a986816580658194))).map Grid.toRows)
private def box36647_11_gram233_run16 : Option (Grid 11) := box36647_11_gram233_run16Rows.map Grid.ofRows
private theorem box36647_11_gram233_run16_eq : (box36647_11_gram233_run8.bind (run row36647Orientation.signs 8 0xa58285628230329785a6a286928686548254938280613270821085a692a6a986816580658194)) = box36647_11_gram233_run16 := by decide +kernel

private def box36647_11_gram233_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram233_run16.bind (run row36647Orientation.signs 8 0xa58285628230329785a6a28692868654825493828061))).map Grid.toRows)
private def box36647_11_gram233_run24 : Option (Grid 11) := box36647_11_gram233_run24Rows.map Grid.ofRows
private theorem box36647_11_gram233_run24_eq : (box36647_11_gram233_run16.bind (run row36647Orientation.signs 8 0xa58285628230329785a6a28692868654825493828061)) = box36647_11_gram233_run24 := by decide +kernel

private def box36647_11_gram233_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram233_run24.bind (run row36647Orientation.signs 3 0xa58285628230))).map Grid.toRows)
private def box36647_11_gram233_run32 : Option (Grid 11) := box36647_11_gram233_run32Rows.map Grid.ofRows
private theorem box36647_11_gram233_run32_eq : (box36647_11_gram233_run24.bind (run row36647Orientation.signs 3 0xa58285628230)) = box36647_11_gram233_run32 := by decide +kernel

private theorem box36647_11_gram233_run : box36647_11_gram231_right.bind (run row36647Orientation.signs 35 0xa58285628230329785a6a286928686548254938280613270821085a692a6a98681658065819498648654925482549154506185a682a642a64265216561949564856486546154) = box36647_11_gram233_run32 :=
  run_from_eq row36647Orientation.signs 8 27 0xa58285628230329785a6a286928686548254938280613270821085a692a6a98681658065819498648654925482549154506185a682a642a64265216561949564856486546154 box36647_11_gram233_run0_eq (run_from_eq row36647Orientation.signs 8 19 0xa58285628230329785a6a286928686548254938280613270821085a692a6a98681658065819498648654925482549154506185a682a6 box36647_11_gram233_run8_eq (run_from_eq row36647Orientation.signs 8 11 0xa58285628230329785a6a286928686548254938280613270821085a692a6a986816580658194 box36647_11_gram233_run16_eq (run_from_eq row36647Orientation.signs 8 3 0xa58285628230329785a6a28692868654825493828061 box36647_11_gram233_run24_eq (box36647_11_gram233_run32_eq))))

def box36647_11_gram233 : Tree 11 := .close 35 0xa58285628230329785a6a286928686548254938280613270821085a692a6a98681658065819498648654925482549154506185a682a642a64265216561949564856486546154
private theorem box36647_11_gram233_checked : box36647_11_gram233.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram231_right = true :=
  Tree.checkToFrom_close_eq box36647_11_gram233_run (by decide +kernel)

def box36647_11_gram231 : Tree 11 := .split 23 0x85a6865485a6865485a6865485a6865485a6865485a6865485a6865485a6865485a6865485a67054605240515041 4 6 (-186899799350857) box36647_11_gram232 box36647_11_gram233
private theorem box36647_11_gram231_checked : box36647_11_gram231.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram230_left = true :=
  Tree.checkToFrom_split_eq box36647_11_gram231_run box36647_11_gram231_left_eq box36647_11_gram231_right_eq box36647_11_gram232_checked box36647_11_gram233_checked

private def box36647_11_gram234_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram230_right.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a6865485a642515041))).map Grid.toRows)
private def box36647_11_gram234_run0 : Option (Grid 11) := box36647_11_gram234_run0Rows.map Grid.ofRows
private theorem box36647_11_gram234_run0_eq : (box36647_11_gram230_right.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a6865485a642515041)) = box36647_11_gram234_run0 := by decide +kernel

private def box36647_11_gram234_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram234_run0.bind (run row36647Orientation.signs 3 0x85a6865485a6))).map Grid.toRows)
private def box36647_11_gram234_run8 : Option (Grid 11) := box36647_11_gram234_run8Rows.map Grid.ofRows
private theorem box36647_11_gram234_run8_eq : (box36647_11_gram234_run0.bind (run row36647Orientation.signs 3 0x85a6865485a6)) = box36647_11_gram234_run8 := by decide +kernel

private theorem box36647_11_gram234_run : box36647_11_gram230_right.bind (run row36647Orientation.signs 11 0x85a6865485a6865485a6865485a6865485a642515041) = box36647_11_gram234_run8 :=
  run_from_eq row36647Orientation.signs 8 3 0x85a6865485a6865485a6865485a6865485a642515041 box36647_11_gram234_run0_eq (box36647_11_gram234_run8_eq)

private def box36647_11_gram234_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram234_run8 0 0 4 6 (-186899799350857) false).map Grid.toRows)
private def box36647_11_gram234_left : Option (Grid 11) := box36647_11_gram234_leftRows.map Grid.ofRows
private theorem box36647_11_gram234_left_eq : splitChild? row36647Orientation.signs box36647_11_gram234_run8 0 0 4 6 (-186899799350857) false = box36647_11_gram234_left := by decide +kernel

private def box36647_11_gram234_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram234_run8 0 0 4 6 (-186899799350857) true).map Grid.toRows)
private def box36647_11_gram234_right : Option (Grid 11) := box36647_11_gram234_rightRows.map Grid.ofRows
private theorem box36647_11_gram234_right_eq : splitChild? row36647Orientation.signs box36647_11_gram234_run8 0 0 4 6 (-186899799350857) true = box36647_11_gram234_right := by decide +kernel

private def box36647_11_gram235_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram234_left.bind (run row36647Orientation.signs 8 0x4397938787967496768593854385937576949574875374538542534232708230539742a6749593854385325443a8a498539785a67083938232708210805470834051502180659864875486549254825421546052502185a682a642a6a9869586749586542154a49885a642a6a98698648654a49885a6a9869864865485a6865485a6819485648654915485a681a6a4652165869495646154))).map Grid.toRows)
private def box36647_11_gram235_run0 : Option (Grid 11) := box36647_11_gram235_run0Rows.map Grid.ofRows
private theorem box36647_11_gram235_run0_eq : (box36647_11_gram234_left.bind (run row36647Orientation.signs 8 0x4397938787967496768593854385937576949574875374538542534232708230539742a6749593854385325443a8a498539785a67083938232708210805470834051502180659864875486549254825421546052502185a682a642a6a9869586749586542154a49885a642a6a98698648654a49885a6a9869864865485a6865485a6819485648654915485a681a6a4652165869495646154)) = box36647_11_gram235_run0 := by decide +kernel

private def box36647_11_gram235_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram235_run0.bind (run row36647Orientation.signs 8 0x4397938787967496768593854385937576949574875374538542534232708230539742a6749593854385325443a8a498539785a67083938232708210805470834051502180659864875486549254825421546052502185a682a642a6a9869586749586542154a49885a642a6a98698648654a49885a6a9869864865485a6865485a6819485648654))).map Grid.toRows)
private def box36647_11_gram235_run8 : Option (Grid 11) := box36647_11_gram235_run8Rows.map Grid.ofRows
private theorem box36647_11_gram235_run8_eq : (box36647_11_gram235_run0.bind (run row36647Orientation.signs 8 0x4397938787967496768593854385937576949574875374538542534232708230539742a6749593854385325443a8a498539785a67083938232708210805470834051502180659864875486549254825421546052502185a682a642a6a9869586749586542154a49885a642a6a98698648654a49885a6a9869864865485a6865485a6819485648654)) = box36647_11_gram235_run8 := by decide +kernel

private def box36647_11_gram235_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram235_run8.bind (run row36647Orientation.signs 8 0x4397938787967496768593854385937576949574875374538542534232708230539742a6749593854385325443a8a498539785a67083938232708210805470834051502180659864875486549254825421546052502185a682a642a6a9869586749586542154a49885a642a6a98698648654a49885a6a986))).map Grid.toRows)
private def box36647_11_gram235_run16 : Option (Grid 11) := box36647_11_gram235_run16Rows.map Grid.ofRows
private theorem box36647_11_gram235_run16_eq : (box36647_11_gram235_run8.bind (run row36647Orientation.signs 8 0x4397938787967496768593854385937576949574875374538542534232708230539742a6749593854385325443a8a498539785a67083938232708210805470834051502180659864875486549254825421546052502185a682a642a6a9869586749586542154a49885a642a6a98698648654a49885a6a986)) = box36647_11_gram235_run16 := by decide +kernel

private def box36647_11_gram235_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram235_run16.bind (run row36647Orientation.signs 8 0x4397938787967496768593854385937576949574875374538542534232708230539742a6749593854385325443a8a498539785a67083938232708210805470834051502180659864875486549254825421546052502185a682a642a6a9869586749586542154a498))).map Grid.toRows)
private def box36647_11_gram235_run24 : Option (Grid 11) := box36647_11_gram235_run24Rows.map Grid.ofRows
private theorem box36647_11_gram235_run24_eq : (box36647_11_gram235_run16.bind (run row36647Orientation.signs 8 0x4397938787967496768593854385937576949574875374538542534232708230539742a6749593854385325443a8a498539785a67083938232708210805470834051502180659864875486549254825421546052502185a682a642a6a9869586749586542154a498)) = box36647_11_gram235_run24 := by decide +kernel

private def box36647_11_gram235_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram235_run24.bind (run row36647Orientation.signs 8 0x4397938787967496768593854385937576949574875374538542534232708230539742a6749593854385325443a8a498539785a67083938232708210805470834051502180659864875486549254825421546052502185a6))).map Grid.toRows)
private def box36647_11_gram235_run32 : Option (Grid 11) := box36647_11_gram235_run32Rows.map Grid.ofRows
private theorem box36647_11_gram235_run32_eq : (box36647_11_gram235_run24.bind (run row36647Orientation.signs 8 0x4397938787967496768593854385937576949574875374538542534232708230539742a6749593854385325443a8a498539785a67083938232708210805470834051502180659864875486549254825421546052502185a6)) = box36647_11_gram235_run32 := by decide +kernel

private def box36647_11_gram235_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram235_run32.bind (run row36647Orientation.signs 8 0x4397938787967496768593854385937576949574875374538542534232708230539742a6749593854385325443a8a498539785a67083938232708210805470834051502180659864))).map Grid.toRows)
private def box36647_11_gram235_run40 : Option (Grid 11) := box36647_11_gram235_run40Rows.map Grid.ofRows
private theorem box36647_11_gram235_run40_eq : (box36647_11_gram235_run32.bind (run row36647Orientation.signs 8 0x4397938787967496768593854385937576949574875374538542534232708230539742a6749593854385325443a8a498539785a67083938232708210805470834051502180659864)) = box36647_11_gram235_run40 := by decide +kernel

private def box36647_11_gram235_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram235_run40.bind (run row36647Orientation.signs 8 0x4397938787967496768593854385937576949574875374538542534232708230539742a6749593854385325443a8a498539785a670839382))).map Grid.toRows)
private def box36647_11_gram235_run48 : Option (Grid 11) := box36647_11_gram235_run48Rows.map Grid.ofRows
private theorem box36647_11_gram235_run48_eq : (box36647_11_gram235_run40.bind (run row36647Orientation.signs 8 0x4397938787967496768593854385937576949574875374538542534232708230539742a6749593854385325443a8a498539785a670839382)) = box36647_11_gram235_run48 := by decide +kernel

private def box36647_11_gram235_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram235_run48.bind (run row36647Orientation.signs 8 0x4397938787967496768593854385937576949574875374538542534232708230539742a674959385))).map Grid.toRows)
private def box36647_11_gram235_run56 : Option (Grid 11) := box36647_11_gram235_run56Rows.map Grid.ofRows
private theorem box36647_11_gram235_run56_eq : (box36647_11_gram235_run48.bind (run row36647Orientation.signs 8 0x4397938787967496768593854385937576949574875374538542534232708230539742a674959385)) = box36647_11_gram235_run56 := by decide +kernel

private def box36647_11_gram235_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram235_run56.bind (run row36647Orientation.signs 8 0x439793878796749676859385438593757694957487537453))).map Grid.toRows)
private def box36647_11_gram235_run64 : Option (Grid 11) := box36647_11_gram235_run64Rows.map Grid.ofRows
private theorem box36647_11_gram235_run64_eq : (box36647_11_gram235_run56.bind (run row36647Orientation.signs 8 0x439793878796749676859385438593757694957487537453)) = box36647_11_gram235_run64 := by decide +kernel

private def box36647_11_gram235_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram235_run64.bind (run row36647Orientation.signs 4 0x4397938787967496))).map Grid.toRows)
private def box36647_11_gram235_run72 : Option (Grid 11) := box36647_11_gram235_run72Rows.map Grid.ofRows
private theorem box36647_11_gram235_run72_eq : (box36647_11_gram235_run64.bind (run row36647Orientation.signs 4 0x4397938787967496)) = box36647_11_gram235_run72 := by decide +kernel

private theorem box36647_11_gram235_run : box36647_11_gram234_left.bind (run row36647Orientation.signs 76 0x4397938787967496768593854385937576949574875374538542534232708230539742a6749593854385325443a8a498539785a67083938232708210805470834051502180659864875486549254825421546052502185a682a642a6a9869586749586542154a49885a642a6a98698648654a49885a6a9869864865485a6865485a6819485648654915485a681a6a4652165869495646154) = box36647_11_gram235_run72 :=
  run_from_eq row36647Orientation.signs 8 68 0x4397938787967496768593854385937576949574875374538542534232708230539742a6749593854385325443a8a498539785a67083938232708210805470834051502180659864875486549254825421546052502185a682a642a6a9869586749586542154a49885a642a6a98698648654a49885a6a9869864865485a6865485a6819485648654915485a681a6a4652165869495646154 box36647_11_gram235_run0_eq (run_from_eq row36647Orientation.signs 8 60 0x4397938787967496768593854385937576949574875374538542534232708230539742a6749593854385325443a8a498539785a67083938232708210805470834051502180659864875486549254825421546052502185a682a642a6a9869586749586542154a49885a642a6a98698648654a49885a6a9869864865485a6865485a6819485648654 box36647_11_gram235_run8_eq (run_from_eq row36647Orientation.signs 8 52 0x4397938787967496768593854385937576949574875374538542534232708230539742a6749593854385325443a8a498539785a67083938232708210805470834051502180659864875486549254825421546052502185a682a642a6a9869586749586542154a49885a642a6a98698648654a49885a6a986 box36647_11_gram235_run16_eq (run_from_eq row36647Orientation.signs 8 44 0x4397938787967496768593854385937576949574875374538542534232708230539742a6749593854385325443a8a498539785a67083938232708210805470834051502180659864875486549254825421546052502185a682a642a6a9869586749586542154a498 box36647_11_gram235_run24_eq (run_from_eq row36647Orientation.signs 8 36 0x4397938787967496768593854385937576949574875374538542534232708230539742a6749593854385325443a8a498539785a67083938232708210805470834051502180659864875486549254825421546052502185a6 box36647_11_gram235_run32_eq (run_from_eq row36647Orientation.signs 8 28 0x4397938787967496768593854385937576949574875374538542534232708230539742a6749593854385325443a8a498539785a67083938232708210805470834051502180659864 box36647_11_gram235_run40_eq (run_from_eq row36647Orientation.signs 8 20 0x4397938787967496768593854385937576949574875374538542534232708230539742a6749593854385325443a8a498539785a670839382 box36647_11_gram235_run48_eq (run_from_eq row36647Orientation.signs 8 12 0x4397938787967496768593854385937576949574875374538542534232708230539742a674959385 box36647_11_gram235_run56_eq (run_from_eq row36647Orientation.signs 8 4 0x439793878796749676859385438593757694957487537453 box36647_11_gram235_run64_eq (box36647_11_gram235_run72_eq)))))))))

def box36647_11_gram235 : Tree 11 := .close 76 0x4397938787967496768593854385937576949574875374538542534232708230539742a6749593854385325443a8a498539785a67083938232708210805470834051502180659864875486549254825421546052502185a682a642a6a9869586749586542154a49885a642a6a98698648654a49885a6a9869864865485a6865485a6819485648654915485a681a6a4652165869495646154
private theorem box36647_11_gram235_checked : box36647_11_gram235.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram234_left = true :=
  Tree.checkToFrom_close_eq box36647_11_gram235_run (by decide +kernel)

private def box36647_11_gram236_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram234_right.bind (run row36647Orientation.signs 8 0x865486a2658286528230321085a6865432543120539785a693854385986486543254539793823270821080547083506185a682a68165806598648754865460524051502185a686542154506185a621658194865492549154615485a642a674956194956485648654))).map Grid.toRows)
private def box36647_11_gram236_run0 : Option (Grid 11) := box36647_11_gram236_run0Rows.map Grid.ofRows
private theorem box36647_11_gram236_run0_eq : (box36647_11_gram234_right.bind (run row36647Orientation.signs 8 0x865486a2658286528230321085a6865432543120539785a693854385986486543254539793823270821080547083506185a682a68165806598648754865460524051502185a686542154506185a621658194865492549154615485a642a674956194956485648654)) = box36647_11_gram236_run0 := by decide +kernel

private def box36647_11_gram236_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram236_run0.bind (run row36647Orientation.signs 8 0x865486a2658286528230321085a6865432543120539785a693854385986486543254539793823270821080547083506185a682a68165806598648754865460524051502185a686542154506185a621658194865492549154))).map Grid.toRows)
private def box36647_11_gram236_run8 : Option (Grid 11) := box36647_11_gram236_run8Rows.map Grid.ofRows
private theorem box36647_11_gram236_run8_eq : (box36647_11_gram236_run0.bind (run row36647Orientation.signs 8 0x865486a2658286528230321085a6865432543120539785a693854385986486543254539793823270821080547083506185a682a68165806598648754865460524051502185a686542154506185a621658194865492549154)) = box36647_11_gram236_run8 := by decide +kernel

private def box36647_11_gram236_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram236_run8.bind (run row36647Orientation.signs 8 0x865486a2658286528230321085a6865432543120539785a693854385986486543254539793823270821080547083506185a682a68165806598648754865460524051502185a68654))).map Grid.toRows)
private def box36647_11_gram236_run16 : Option (Grid 11) := box36647_11_gram236_run16Rows.map Grid.ofRows
private theorem box36647_11_gram236_run16_eq : (box36647_11_gram236_run8.bind (run row36647Orientation.signs 8 0x865486a2658286528230321085a6865432543120539785a693854385986486543254539793823270821080547083506185a682a68165806598648754865460524051502185a68654)) = box36647_11_gram236_run16 := by decide +kernel

private def box36647_11_gram236_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram236_run16.bind (run row36647Orientation.signs 8 0x865486a2658286528230321085a6865432543120539785a693854385986486543254539793823270821080547083506185a682a681658065))).map Grid.toRows)
private def box36647_11_gram236_run24 : Option (Grid 11) := box36647_11_gram236_run24Rows.map Grid.ofRows
private theorem box36647_11_gram236_run24_eq : (box36647_11_gram236_run16.bind (run row36647Orientation.signs 8 0x865486a2658286528230321085a6865432543120539785a693854385986486543254539793823270821080547083506185a682a681658065)) = box36647_11_gram236_run24 := by decide +kernel

private def box36647_11_gram236_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram236_run24.bind (run row36647Orientation.signs 8 0x865486a2658286528230321085a6865432543120539785a693854385986486543254539793823270))).map Grid.toRows)
private def box36647_11_gram236_run32 : Option (Grid 11) := box36647_11_gram236_run32Rows.map Grid.ofRows
private theorem box36647_11_gram236_run32_eq : (box36647_11_gram236_run24.bind (run row36647Orientation.signs 8 0x865486a2658286528230321085a6865432543120539785a693854385986486543254539793823270)) = box36647_11_gram236_run32 := by decide +kernel

private def box36647_11_gram236_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram236_run32.bind (run row36647Orientation.signs 8 0x865486a2658286528230321085a6865432543120539785a6))).map Grid.toRows)
private def box36647_11_gram236_run40 : Option (Grid 11) := box36647_11_gram236_run40Rows.map Grid.ofRows
private theorem box36647_11_gram236_run40_eq : (box36647_11_gram236_run32.bind (run row36647Orientation.signs 8 0x865486a2658286528230321085a6865432543120539785a6)) = box36647_11_gram236_run40 := by decide +kernel

private def box36647_11_gram236_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram236_run40.bind (run row36647Orientation.signs 4 0x865486a265828652))).map Grid.toRows)
private def box36647_11_gram236_run48 : Option (Grid 11) := box36647_11_gram236_run48Rows.map Grid.ofRows
private theorem box36647_11_gram236_run48_eq : (box36647_11_gram236_run40.bind (run row36647Orientation.signs 4 0x865486a265828652)) = box36647_11_gram236_run48 := by decide +kernel

private theorem box36647_11_gram236_run : box36647_11_gram234_right.bind (run row36647Orientation.signs 52 0x865486a2658286528230321085a6865432543120539785a693854385986486543254539793823270821080547083506185a682a68165806598648754865460524051502185a686542154506185a621658194865492549154615485a642a674956194956485648654) = box36647_11_gram236_run48 :=
  run_from_eq row36647Orientation.signs 8 44 0x865486a2658286528230321085a6865432543120539785a693854385986486543254539793823270821080547083506185a682a68165806598648754865460524051502185a686542154506185a621658194865492549154615485a642a674956194956485648654 box36647_11_gram236_run0_eq (run_from_eq row36647Orientation.signs 8 36 0x865486a2658286528230321085a6865432543120539785a693854385986486543254539793823270821080547083506185a682a68165806598648754865460524051502185a686542154506185a621658194865492549154 box36647_11_gram236_run8_eq (run_from_eq row36647Orientation.signs 8 28 0x865486a2658286528230321085a6865432543120539785a693854385986486543254539793823270821080547083506185a682a68165806598648754865460524051502185a68654 box36647_11_gram236_run16_eq (run_from_eq row36647Orientation.signs 8 20 0x865486a2658286528230321085a6865432543120539785a693854385986486543254539793823270821080547083506185a682a681658065 box36647_11_gram236_run24_eq (run_from_eq row36647Orientation.signs 8 12 0x865486a2658286528230321085a6865432543120539785a693854385986486543254539793823270 box36647_11_gram236_run32_eq (run_from_eq row36647Orientation.signs 8 4 0x865486a2658286528230321085a6865432543120539785a6 box36647_11_gram236_run40_eq (box36647_11_gram236_run48_eq))))))

def box36647_11_gram236 : Tree 11 := .close 52 0x865486a2658286528230321085a6865432543120539785a693854385986486543254539793823270821080547083506185a682a68165806598648754865460524051502185a686542154506185a621658194865492549154615485a642a674956194956485648654
private theorem box36647_11_gram236_checked : box36647_11_gram236.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram234_right = true :=
  Tree.checkToFrom_close_eq box36647_11_gram236_run (by decide +kernel)

def box36647_11_gram234 : Tree 11 := .split 11 0x85a6865485a6865485a6865485a6865485a642515041 4 6 (-186899799350857) box36647_11_gram235 box36647_11_gram236
private theorem box36647_11_gram234_checked : box36647_11_gram234.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram230_right = true :=
  Tree.checkToFrom_split_eq box36647_11_gram234_run box36647_11_gram234_left_eq box36647_11_gram234_right_eq box36647_11_gram235_checked box36647_11_gram236_checked

def box36647_11_gram230 : Tree 11 := .split 9 0x86a461949154615243a821a6a465a2659564 4 5 (12231384150709) box36647_11_gram231 box36647_11_gram234
private theorem box36647_11_gram230_checked : box36647_11_gram230.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram229_left = true :=
  Tree.checkToFrom_split_eq box36647_11_gram230_run box36647_11_gram230_left_eq box36647_11_gram230_right_eq box36647_11_gram231_checked box36647_11_gram234_checked

private def box36647_11_gram237_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram229_right.bind (run row36647Orientation.signs 3 0x42a6a2655062))).map Grid.toRows)
private def box36647_11_gram237_run0 : Option (Grid 11) := box36647_11_gram237_run0Rows.map Grid.ofRows
private theorem box36647_11_gram237_run0_eq : (box36647_11_gram229_right.bind (run row36647Orientation.signs 3 0x42a6a2655062)) = box36647_11_gram237_run0 := by decide +kernel

private theorem box36647_11_gram237_run : box36647_11_gram229_right.bind (run row36647Orientation.signs 3 0x42a6a2655062) = box36647_11_gram237_run0 :=
  box36647_11_gram237_run0_eq

private def box36647_11_gram237_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram237_run0 0 0 4 5 (12231384150709) false).map Grid.toRows)
private def box36647_11_gram237_left : Option (Grid 11) := box36647_11_gram237_leftRows.map Grid.ofRows
private theorem box36647_11_gram237_left_eq : splitChild? row36647Orientation.signs box36647_11_gram237_run0 0 0 4 5 (12231384150709) false = box36647_11_gram237_left := by decide +kernel

private def box36647_11_gram237_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram237_run0 0 0 4 5 (12231384150709) true).map Grid.toRows)
private def box36647_11_gram237_right : Option (Grid 11) := box36647_11_gram237_rightRows.map Grid.ofRows
private theorem box36647_11_gram237_right_eq : splitChild? row36647Orientation.signs box36647_11_gram237_run0 0 0 4 5 (12231384150709) true = box36647_11_gram237_right := by decide +kernel

private def box36647_11_gram238_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram237_left.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a6865485a686a443a8a465915460525041))).map Grid.toRows)
private def box36647_11_gram238_run0 : Option (Grid 11) := box36647_11_gram238_run0Rows.map Grid.ofRows
private theorem box36647_11_gram238_run0_eq : (box36647_11_gram237_left.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a6865485a686a443a8a465915460525041)) = box36647_11_gram238_run0 := by decide +kernel

private def box36647_11_gram238_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram238_run0.bind (run row36647Orientation.signs 7 0x85a6865485a6865485a6865485a6))).map Grid.toRows)
private def box36647_11_gram238_run8 : Option (Grid 11) := box36647_11_gram238_run8Rows.map Grid.ofRows
private theorem box36647_11_gram238_run8_eq : (box36647_11_gram238_run0.bind (run row36647Orientation.signs 7 0x85a6865485a6865485a6865485a6)) = box36647_11_gram238_run8 := by decide +kernel

private theorem box36647_11_gram238_run : box36647_11_gram237_left.bind (run row36647Orientation.signs 15 0x85a6865485a6865485a6865485a6865485a686a443a8a465915460525041) = box36647_11_gram238_run8 :=
  run_from_eq row36647Orientation.signs 8 7 0x85a6865485a6865485a6865485a6865485a686a443a8a465915460525041 box36647_11_gram238_run0_eq (box36647_11_gram238_run8_eq)

private def box36647_11_gram238_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram238_run8 0 0 4 6 (-186899799350857) false).map Grid.toRows)
private def box36647_11_gram238_left : Option (Grid 11) := box36647_11_gram238_leftRows.map Grid.ofRows
private theorem box36647_11_gram238_left_eq : splitChild? row36647Orientation.signs box36647_11_gram238_run8 0 0 4 6 (-186899799350857) false = box36647_11_gram238_left := by decide +kernel

private def box36647_11_gram238_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram238_run8 0 0 4 6 (-186899799350857) true).map Grid.toRows)
private def box36647_11_gram238_right : Option (Grid 11) := box36647_11_gram238_rightRows.map Grid.ofRows
private theorem box36647_11_gram238_right_eq : splitChild? row36647Orientation.signs box36647_11_gram238_run8 0 0 4 6 (-186899799350857) true = box36647_11_gram238_right := by decide +kernel

private def box36647_11_gram239_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram238_left.bind (run row36647Orientation.signs 8 0x8231218081603160215063208210508680656384865482548154605285a650868654605285a65086819485648654915485a682a621a642658694619495648654))).map Grid.toRows)
private def box36647_11_gram239_run0 : Option (Grid 11) := box36647_11_gram239_run0Rows.map Grid.ofRows
private theorem box36647_11_gram239_run0_eq : (box36647_11_gram238_left.bind (run row36647Orientation.signs 8 0x8231218081603160215063208210508680656384865482548154605285a650868654605285a65086819485648654915485a682a621a642658694619495648654)) = box36647_11_gram239_run0 := by decide +kernel

private def box36647_11_gram239_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram239_run0.bind (run row36647Orientation.signs 8 0x8231218081603160215063208210508680656384865482548154605285a650868654605285a650868194856486549154))).map Grid.toRows)
private def box36647_11_gram239_run8 : Option (Grid 11) := box36647_11_gram239_run8Rows.map Grid.ofRows
private theorem box36647_11_gram239_run8_eq : (box36647_11_gram239_run0.bind (run row36647Orientation.signs 8 0x8231218081603160215063208210508680656384865482548154605285a650868654605285a650868194856486549154)) = box36647_11_gram239_run8 := by decide +kernel

private def box36647_11_gram239_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram239_run8.bind (run row36647Orientation.signs 8 0x8231218081603160215063208210508680656384865482548154605285a65086))).map Grid.toRows)
private def box36647_11_gram239_run16 : Option (Grid 11) := box36647_11_gram239_run16Rows.map Grid.ofRows
private theorem box36647_11_gram239_run16_eq : (box36647_11_gram239_run8.bind (run row36647Orientation.signs 8 0x8231218081603160215063208210508680656384865482548154605285a65086)) = box36647_11_gram239_run16 := by decide +kernel

private def box36647_11_gram239_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram239_run16.bind (run row36647Orientation.signs 8 0x82312180816031602150632082105086))).map Grid.toRows)
private def box36647_11_gram239_run24 : Option (Grid 11) := box36647_11_gram239_run24Rows.map Grid.ofRows
private theorem box36647_11_gram239_run24_eq : (box36647_11_gram239_run16.bind (run row36647Orientation.signs 8 0x82312180816031602150632082105086)) = box36647_11_gram239_run24 := by decide +kernel

private theorem box36647_11_gram239_run : box36647_11_gram238_left.bind (run row36647Orientation.signs 32 0x8231218081603160215063208210508680656384865482548154605285a650868654605285a65086819485648654915485a682a621a642658694619495648654) = box36647_11_gram239_run24 :=
  run_from_eq row36647Orientation.signs 8 24 0x8231218081603160215063208210508680656384865482548154605285a650868654605285a65086819485648654915485a682a621a642658694619495648654 box36647_11_gram239_run0_eq (run_from_eq row36647Orientation.signs 8 16 0x8231218081603160215063208210508680656384865482548154605285a650868654605285a650868194856486549154 box36647_11_gram239_run8_eq (run_from_eq row36647Orientation.signs 8 8 0x8231218081603160215063208210508680656384865482548154605285a65086 box36647_11_gram239_run16_eq (box36647_11_gram239_run24_eq)))

def box36647_11_gram239 : Tree 11 := .close 32 0x8231218081603160215063208210508680656384865482548154605285a650868654605285a65086819485648654915485a682a621a642658694619495648654
private theorem box36647_11_gram239_checked : box36647_11_gram239.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram238_left = true :=
  Tree.checkToFrom_close_eq box36647_11_gram239_run (by decide +kernel)

private def box36647_11_gram240_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram238_right.bind (run row36647Orientation.signs 8 0x432121a03280a1603160215063208210a09850988096a98690864385815490546052405250619041539785a65086985486548254938260524052821085a65086806563849854865482548154605285a6508686549254915485a682a621a642656194956485648654))).map Grid.toRows)
private def box36647_11_gram240_run0 : Option (Grid 11) := box36647_11_gram240_run0Rows.map Grid.ofRows
private theorem box36647_11_gram240_run0_eq : (box36647_11_gram238_right.bind (run row36647Orientation.signs 8 0x432121a03280a1603160215063208210a09850988096a98690864385815490546052405250619041539785a65086985486548254938260524052821085a65086806563849854865482548154605285a6508686549254915485a682a621a642656194956485648654)) = box36647_11_gram240_run0 := by decide +kernel

private def box36647_11_gram240_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram240_run0.bind (run row36647Orientation.signs 8 0x432121a03280a1603160215063208210a09850988096a98690864385815490546052405250619041539785a65086985486548254938260524052821085a65086806563849854865482548154605285a65086865492549154))).map Grid.toRows)
private def box36647_11_gram240_run8 : Option (Grid 11) := box36647_11_gram240_run8Rows.map Grid.ofRows
private theorem box36647_11_gram240_run8_eq : (box36647_11_gram240_run0.bind (run row36647Orientation.signs 8 0x432121a03280a1603160215063208210a09850988096a98690864385815490546052405250619041539785a65086985486548254938260524052821085a65086806563849854865482548154605285a65086865492549154)) = box36647_11_gram240_run8 := by decide +kernel

private def box36647_11_gram240_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram240_run8.bind (run row36647Orientation.signs 8 0x432121a03280a1603160215063208210a09850988096a98690864385815490546052405250619041539785a65086985486548254938260524052821085a650868065638498548654))).map Grid.toRows)
private def box36647_11_gram240_run16 : Option (Grid 11) := box36647_11_gram240_run16Rows.map Grid.ofRows
private theorem box36647_11_gram240_run16_eq : (box36647_11_gram240_run8.bind (run row36647Orientation.signs 8 0x432121a03280a1603160215063208210a09850988096a98690864385815490546052405250619041539785a65086985486548254938260524052821085a650868065638498548654)) = box36647_11_gram240_run16 := by decide +kernel

private def box36647_11_gram240_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram240_run16.bind (run row36647Orientation.signs 8 0x432121a03280a1603160215063208210a09850988096a98690864385815490546052405250619041539785a6508698548654825493826052))).map Grid.toRows)
private def box36647_11_gram240_run24 : Option (Grid 11) := box36647_11_gram240_run24Rows.map Grid.ofRows
private theorem box36647_11_gram240_run24_eq : (box36647_11_gram240_run16.bind (run row36647Orientation.signs 8 0x432121a03280a1603160215063208210a09850988096a98690864385815490546052405250619041539785a6508698548654825493826052)) = box36647_11_gram240_run24 := by decide +kernel

private def box36647_11_gram240_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram240_run24.bind (run row36647Orientation.signs 8 0x432121a03280a1603160215063208210a09850988096a98690864385815490546052405250619041))).map Grid.toRows)
private def box36647_11_gram240_run32 : Option (Grid 11) := box36647_11_gram240_run32Rows.map Grid.ofRows
private theorem box36647_11_gram240_run32_eq : (box36647_11_gram240_run24.bind (run row36647Orientation.signs 8 0x432121a03280a1603160215063208210a09850988096a98690864385815490546052405250619041)) = box36647_11_gram240_run32 := by decide +kernel

private def box36647_11_gram240_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram240_run32.bind (run row36647Orientation.signs 8 0x432121a03280a1603160215063208210a09850988096a986))).map Grid.toRows)
private def box36647_11_gram240_run40 : Option (Grid 11) := box36647_11_gram240_run40Rows.map Grid.ofRows
private theorem box36647_11_gram240_run40_eq : (box36647_11_gram240_run32.bind (run row36647Orientation.signs 8 0x432121a03280a1603160215063208210a09850988096a986)) = box36647_11_gram240_run40 := by decide +kernel

private def box36647_11_gram240_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram240_run40.bind (run row36647Orientation.signs 4 0x432121a03280a160))).map Grid.toRows)
private def box36647_11_gram240_run48 : Option (Grid 11) := box36647_11_gram240_run48Rows.map Grid.ofRows
private theorem box36647_11_gram240_run48_eq : (box36647_11_gram240_run40.bind (run row36647Orientation.signs 4 0x432121a03280a160)) = box36647_11_gram240_run48 := by decide +kernel

private theorem box36647_11_gram240_run : box36647_11_gram238_right.bind (run row36647Orientation.signs 52 0x432121a03280a1603160215063208210a09850988096a98690864385815490546052405250619041539785a65086985486548254938260524052821085a65086806563849854865482548154605285a6508686549254915485a682a621a642656194956485648654) = box36647_11_gram240_run48 :=
  run_from_eq row36647Orientation.signs 8 44 0x432121a03280a1603160215063208210a09850988096a98690864385815490546052405250619041539785a65086985486548254938260524052821085a65086806563849854865482548154605285a6508686549254915485a682a621a642656194956485648654 box36647_11_gram240_run0_eq (run_from_eq row36647Orientation.signs 8 36 0x432121a03280a1603160215063208210a09850988096a98690864385815490546052405250619041539785a65086985486548254938260524052821085a65086806563849854865482548154605285a65086865492549154 box36647_11_gram240_run8_eq (run_from_eq row36647Orientation.signs 8 28 0x432121a03280a1603160215063208210a09850988096a98690864385815490546052405250619041539785a65086985486548254938260524052821085a650868065638498548654 box36647_11_gram240_run16_eq (run_from_eq row36647Orientation.signs 8 20 0x432121a03280a1603160215063208210a09850988096a98690864385815490546052405250619041539785a6508698548654825493826052 box36647_11_gram240_run24_eq (run_from_eq row36647Orientation.signs 8 12 0x432121a03280a1603160215063208210a09850988096a98690864385815490546052405250619041 box36647_11_gram240_run32_eq (run_from_eq row36647Orientation.signs 8 4 0x432121a03280a1603160215063208210a09850988096a986 box36647_11_gram240_run40_eq (box36647_11_gram240_run48_eq))))))

def box36647_11_gram240 : Tree 11 := .close 52 0x432121a03280a1603160215063208210a09850988096a98690864385815490546052405250619041539785a65086985486548254938260524052821085a65086806563849854865482548154605285a6508686549254915485a682a621a642656194956485648654
private theorem box36647_11_gram240_checked : box36647_11_gram240.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram238_right = true :=
  Tree.checkToFrom_close_eq box36647_11_gram240_run (by decide +kernel)

def box36647_11_gram238 : Tree 11 := .split 15 0x85a6865485a6865485a6865485a6865485a686a443a8a465915460525041 4 6 (-186899799350857) box36647_11_gram239 box36647_11_gram240
private theorem box36647_11_gram238_checked : box36647_11_gram238.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram237_left = true :=
  Tree.checkToFrom_split_eq box36647_11_gram238_run box36647_11_gram238_left_eq box36647_11_gram238_right_eq box36647_11_gram239_checked box36647_11_gram240_checked

private def box36647_11_gram241_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram237_right.bind (run row36647Orientation.signs 1 0x8154))).map Grid.toRows)
private def box36647_11_gram241_run0 : Option (Grid 11) := box36647_11_gram241_run0Rows.map Grid.ofRows
private theorem box36647_11_gram241_run0_eq : (box36647_11_gram237_right.bind (run row36647Orientation.signs 1 0x8154)) = box36647_11_gram241_run0 := by decide +kernel

private theorem box36647_11_gram241_run : box36647_11_gram237_right.bind (run row36647Orientation.signs 1 0x8154) = box36647_11_gram241_run0 :=
  box36647_11_gram241_run0_eq

private def box36647_11_gram241_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram241_run0 0 0 4 6 (-186899799350857) false).map Grid.toRows)
private def box36647_11_gram241_left : Option (Grid 11) := box36647_11_gram241_leftRows.map Grid.ofRows
private theorem box36647_11_gram241_left_eq : splitChild? row36647Orientation.signs box36647_11_gram241_run0 0 0 4 6 (-186899799350857) false = box36647_11_gram241_left := by decide +kernel

private def box36647_11_gram241_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram241_run0 0 0 4 6 (-186899799350857) true).map Grid.toRows)
private def box36647_11_gram241_right : Option (Grid 11) := box36647_11_gram241_rightRows.map Grid.ofRows
private theorem box36647_11_gram241_right_eq : splitChild? row36647Orientation.signs box36647_11_gram241_run0 0 0 4 6 (-186899799350857) true = box36647_11_gram241_right := by decide +kernel

private def box36647_11_gram242_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram241_left.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a621a686a461949154a46586949564))).map Grid.toRows)
private def box36647_11_gram242_run0 : Option (Grid 11) := box36647_11_gram242_run0Rows.map Grid.ofRows
private theorem box36647_11_gram242_run0_eq : (box36647_11_gram241_left.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a621a686a461949154a46586949564)) = box36647_11_gram242_run0 := by decide +kernel

private def box36647_11_gram242_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram242_run0.bind (run row36647Orientation.signs 6 0x85a6865485a6865485a68654))).map Grid.toRows)
private def box36647_11_gram242_run8 : Option (Grid 11) := box36647_11_gram242_run8Rows.map Grid.ofRows
private theorem box36647_11_gram242_run8_eq : (box36647_11_gram242_run0.bind (run row36647Orientation.signs 6 0x85a6865485a6865485a68654)) = box36647_11_gram242_run8 := by decide +kernel

private theorem box36647_11_gram242_run : box36647_11_gram241_left.bind (run row36647Orientation.signs 14 0x85a6865485a6865485a6865485a621a686a461949154a46586949564) = box36647_11_gram242_run8 :=
  run_from_eq row36647Orientation.signs 8 6 0x85a6865485a6865485a6865485a621a686a461949154a46586949564 box36647_11_gram242_run0_eq (box36647_11_gram242_run8_eq)

private def box36647_11_gram242_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram242_run8 0 0 5 6 (136994537865100) false).map Grid.toRows)
private def box36647_11_gram242_left : Option (Grid 11) := box36647_11_gram242_leftRows.map Grid.ofRows
private theorem box36647_11_gram242_left_eq : splitChild? row36647Orientation.signs box36647_11_gram242_run8 0 0 5 6 (136994537865100) false = box36647_11_gram242_left := by decide +kernel

private def box36647_11_gram242_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram242_run8 0 0 5 6 (136994537865100) true).map Grid.toRows)
private def box36647_11_gram242_right : Option (Grid 11) := box36647_11_gram242_rightRows.map Grid.ofRows
private theorem box36647_11_gram242_right_eq : splitChild? row36647Orientation.signs box36647_11_gram242_run8 0 0 5 6 (136994537865100) true = box36647_11_gram242_right := by decide +kernel

private def box36647_11_gram243_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram242_left.bind (run row36647Orientation.signs 8 0x5084504240818120821085a682a68065819486549154605250614051502185a681a6a26542652165956486546154))).map Grid.toRows)
private def box36647_11_gram243_run0 : Option (Grid 11) := box36647_11_gram243_run0Rows.map Grid.ofRows
private theorem box36647_11_gram243_run0_eq : (box36647_11_gram242_left.bind (run row36647Orientation.signs 8 0x5084504240818120821085a682a68065819486549154605250614051502185a681a6a26542652165956486546154)) = box36647_11_gram243_run0 := by decide +kernel

private def box36647_11_gram243_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram243_run0.bind (run row36647Orientation.signs 8 0x5084504240818120821085a682a680658194865491546052506140515021))).map Grid.toRows)
private def box36647_11_gram243_run8 : Option (Grid 11) := box36647_11_gram243_run8Rows.map Grid.ofRows
private theorem box36647_11_gram243_run8_eq : (box36647_11_gram243_run0.bind (run row36647Orientation.signs 8 0x5084504240818120821085a682a680658194865491546052506140515021)) = box36647_11_gram243_run8 := by decide +kernel

private def box36647_11_gram243_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram243_run8.bind (run row36647Orientation.signs 7 0x5084504240818120821085a682a6))).map Grid.toRows)
private def box36647_11_gram243_run16 : Option (Grid 11) := box36647_11_gram243_run16Rows.map Grid.ofRows
private theorem box36647_11_gram243_run16_eq : (box36647_11_gram243_run8.bind (run row36647Orientation.signs 7 0x5084504240818120821085a682a6)) = box36647_11_gram243_run16 := by decide +kernel

private theorem box36647_11_gram243_run : box36647_11_gram242_left.bind (run row36647Orientation.signs 23 0x5084504240818120821085a682a68065819486549154605250614051502185a681a6a26542652165956486546154) = box36647_11_gram243_run16 :=
  run_from_eq row36647Orientation.signs 8 15 0x5084504240818120821085a682a68065819486549154605250614051502185a681a6a26542652165956486546154 box36647_11_gram243_run0_eq (run_from_eq row36647Orientation.signs 8 7 0x5084504240818120821085a682a680658194865491546052506140515021 box36647_11_gram243_run8_eq (box36647_11_gram243_run16_eq))

def box36647_11_gram243 : Tree 11 := .close 23 0x5084504240818120821085a682a68065819486549154605250614051502185a681a6a26542652165956486546154
private theorem box36647_11_gram243_checked : box36647_11_gram243.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram242_left = true :=
  Tree.checkToFrom_close_eq box36647_11_gram243_run (by decide +kernel)

private def box36647_11_gram244_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram242_right.bind (run row36647Orientation.signs 8 0x82308254325443a85397a342327093a843a87083a342a49885a6a986985486544382821043a8a49885a681a6a986a3858065865482546052506185a68654615285a682a62165619498548654915485a6a2654265956486545062))).map Grid.toRows)
private def box36647_11_gram244_run0 : Option (Grid 11) := box36647_11_gram244_run0Rows.map Grid.ofRows
private theorem box36647_11_gram244_run0_eq : (box36647_11_gram242_right.bind (run row36647Orientation.signs 8 0x82308254325443a85397a342327093a843a87083a342a49885a6a986985486544382821043a8a49885a681a6a986a3858065865482546052506185a68654615285a682a62165619498548654915485a6a2654265956486545062)) = box36647_11_gram244_run0 := by decide +kernel

private def box36647_11_gram244_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram244_run0.bind (run row36647Orientation.signs 8 0x82308254325443a85397a342327093a843a87083a342a49885a6a986985486544382821043a8a49885a681a6a986a3858065865482546052506185a68654615285a682a6216561949854))).map Grid.toRows)
private def box36647_11_gram244_run8 : Option (Grid 11) := box36647_11_gram244_run8Rows.map Grid.ofRows
private theorem box36647_11_gram244_run8_eq : (box36647_11_gram244_run0.bind (run row36647Orientation.signs 8 0x82308254325443a85397a342327093a843a87083a342a49885a6a986985486544382821043a8a49885a681a6a986a3858065865482546052506185a68654615285a682a6216561949854)) = box36647_11_gram244_run8 := by decide +kernel

private def box36647_11_gram244_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram244_run8.bind (run row36647Orientation.signs 8 0x82308254325443a85397a342327093a843a87083a342a49885a6a986985486544382821043a8a49885a681a6a986a38580658654825460525061))).map Grid.toRows)
private def box36647_11_gram244_run16 : Option (Grid 11) := box36647_11_gram244_run16Rows.map Grid.ofRows
private theorem box36647_11_gram244_run16_eq : (box36647_11_gram244_run8.bind (run row36647Orientation.signs 8 0x82308254325443a85397a342327093a843a87083a342a49885a6a986985486544382821043a8a49885a681a6a986a38580658654825460525061)) = box36647_11_gram244_run16 := by decide +kernel

private def box36647_11_gram244_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram244_run16.bind (run row36647Orientation.signs 8 0x82308254325443a85397a342327093a843a87083a342a49885a6a986985486544382821043a8a49885a6))).map Grid.toRows)
private def box36647_11_gram244_run24 : Option (Grid 11) := box36647_11_gram244_run24Rows.map Grid.ofRows
private theorem box36647_11_gram244_run24_eq : (box36647_11_gram244_run16.bind (run row36647Orientation.signs 8 0x82308254325443a85397a342327093a843a87083a342a49885a6a986985486544382821043a8a49885a6)) = box36647_11_gram244_run24 := by decide +kernel

private def box36647_11_gram244_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram244_run24.bind (run row36647Orientation.signs 8 0x82308254325443a85397a342327093a843a87083a342a49885a6))).map Grid.toRows)
private def box36647_11_gram244_run32 : Option (Grid 11) := box36647_11_gram244_run32Rows.map Grid.ofRows
private theorem box36647_11_gram244_run32_eq : (box36647_11_gram244_run24.bind (run row36647Orientation.signs 8 0x82308254325443a85397a342327093a843a87083a342a49885a6)) = box36647_11_gram244_run32 := by decide +kernel

private def box36647_11_gram244_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram244_run32.bind (run row36647Orientation.signs 5 0x82308254325443a85397))).map Grid.toRows)
private def box36647_11_gram244_run40 : Option (Grid 11) := box36647_11_gram244_run40Rows.map Grid.ofRows
private theorem box36647_11_gram244_run40_eq : (box36647_11_gram244_run32.bind (run row36647Orientation.signs 5 0x82308254325443a85397)) = box36647_11_gram244_run40 := by decide +kernel

private theorem box36647_11_gram244_run : box36647_11_gram242_right.bind (run row36647Orientation.signs 45 0x82308254325443a85397a342327093a843a87083a342a49885a6a986985486544382821043a8a49885a681a6a986a3858065865482546052506185a68654615285a682a62165619498548654915485a6a2654265956486545062) = box36647_11_gram244_run40 :=
  run_from_eq row36647Orientation.signs 8 37 0x82308254325443a85397a342327093a843a87083a342a49885a6a986985486544382821043a8a49885a681a6a986a3858065865482546052506185a68654615285a682a62165619498548654915485a6a2654265956486545062 box36647_11_gram244_run0_eq (run_from_eq row36647Orientation.signs 8 29 0x82308254325443a85397a342327093a843a87083a342a49885a6a986985486544382821043a8a49885a681a6a986a3858065865482546052506185a68654615285a682a6216561949854 box36647_11_gram244_run8_eq (run_from_eq row36647Orientation.signs 8 21 0x82308254325443a85397a342327093a843a87083a342a49885a6a986985486544382821043a8a49885a681a6a986a38580658654825460525061 box36647_11_gram244_run16_eq (run_from_eq row36647Orientation.signs 8 13 0x82308254325443a85397a342327093a843a87083a342a49885a6a986985486544382821043a8a49885a6 box36647_11_gram244_run24_eq (run_from_eq row36647Orientation.signs 8 5 0x82308254325443a85397a342327093a843a87083a342a49885a6 box36647_11_gram244_run32_eq (box36647_11_gram244_run40_eq)))))

def box36647_11_gram244 : Tree 11 := .close 45 0x82308254325443a85397a342327093a843a87083a342a49885a6a986985486544382821043a8a49885a681a6a986a3858065865482546052506185a68654615285a682a62165619498548654915485a6a2654265956486545062
private theorem box36647_11_gram244_checked : box36647_11_gram244.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram242_right = true :=
  Tree.checkToFrom_close_eq box36647_11_gram244_run (by decide +kernel)

def box36647_11_gram242 : Tree 11 := .split 14 0x85a6865485a6865485a6865485a621a686a461949154a46586949564 5 6 (136994537865100) box36647_11_gram243 box36647_11_gram244
private theorem box36647_11_gram242_checked : box36647_11_gram242.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram241_left = true :=
  Tree.checkToFrom_split_eq box36647_11_gram242_run box36647_11_gram242_left_eq box36647_11_gram242_right_eq box36647_11_gram243_checked box36647_11_gram244_checked

private def box36647_11_gram245_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram241_right.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a686542154615285a6216586546154425185a6216586a4819461949154615221a6a465426561949564))).map Grid.toRows)
private def box36647_11_gram245_run0 : Option (Grid 11) := box36647_11_gram245_run0Rows.map Grid.ofRows
private theorem box36647_11_gram245_run0_eq : (box36647_11_gram241_right.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a686542154615285a6216586546154425185a6216586a4819461949154615221a6a465426561949564)) = box36647_11_gram245_run0 := by decide +kernel

private def box36647_11_gram245_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram245_run0.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a686542154615285a6216586546154425185a6216586a48194))).map Grid.toRows)
private def box36647_11_gram245_run8 : Option (Grid 11) := box36647_11_gram245_run8Rows.map Grid.ofRows
private theorem box36647_11_gram245_run8_eq : (box36647_11_gram245_run0.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a686542154615285a6216586546154425185a6216586a48194)) = box36647_11_gram245_run8 := by decide +kernel

private def box36647_11_gram245_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram245_run8.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a686542154615285a6))).map Grid.toRows)
private def box36647_11_gram245_run16 : Option (Grid 11) := box36647_11_gram245_run16Rows.map Grid.ofRows
private theorem box36647_11_gram245_run16_eq : (box36647_11_gram245_run8.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a686542154615285a6)) = box36647_11_gram245_run16 := by decide +kernel

private def box36647_11_gram245_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram245_run16.bind (run row36647Orientation.signs 3 0x85a6865485a6))).map Grid.toRows)
private def box36647_11_gram245_run24 : Option (Grid 11) := box36647_11_gram245_run24Rows.map Grid.ofRows
private theorem box36647_11_gram245_run24_eq : (box36647_11_gram245_run16.bind (run row36647Orientation.signs 3 0x85a6865485a6)) = box36647_11_gram245_run24 := by decide +kernel

private theorem box36647_11_gram245_run : box36647_11_gram241_right.bind (run row36647Orientation.signs 27 0x85a6865485a6865485a6865485a686542154615285a6216586546154425185a6216586a4819461949154615221a6a465426561949564) = box36647_11_gram245_run24 :=
  run_from_eq row36647Orientation.signs 8 19 0x85a6865485a6865485a6865485a686542154615285a6216586546154425185a6216586a4819461949154615221a6a465426561949564 box36647_11_gram245_run0_eq (run_from_eq row36647Orientation.signs 8 11 0x85a6865485a6865485a6865485a686542154615285a6216586546154425185a6216586a48194 box36647_11_gram245_run8_eq (run_from_eq row36647Orientation.signs 8 3 0x85a6865485a6865485a6865485a686542154615285a6 box36647_11_gram245_run16_eq (box36647_11_gram245_run24_eq)))

private def box36647_11_gram245_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram245_run24 0 0 5 6 (136994537865100) false).map Grid.toRows)
private def box36647_11_gram245_left : Option (Grid 11) := box36647_11_gram245_leftRows.map Grid.ofRows
private theorem box36647_11_gram245_left_eq : splitChild? row36647Orientation.signs box36647_11_gram245_run24 0 0 5 6 (136994537865100) false = box36647_11_gram245_left := by decide +kernel

private def box36647_11_gram245_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram245_run24 0 0 5 6 (136994537865100) true).map Grid.toRows)
private def box36647_11_gram245_right : Option (Grid 11) := box36647_11_gram245_rightRows.map Grid.ofRows
private theorem box36647_11_gram245_right_eq : splitChild? row36647Orientation.signs box36647_11_gram245_run24 0 0 5 6 (136994537865100) true = box36647_11_gram245_right := by decide +kernel

private def box36647_11_gram246_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram245_left.bind (run row36647Orientation.signs 8 0x80737042408180418120821082a6806581948754865472549154605250614051502185a681a67495a2654265a1652165956485648654))).map Grid.toRows)
private def box36647_11_gram246_run0 : Option (Grid 11) := box36647_11_gram246_run0Rows.map Grid.ofRows
private theorem box36647_11_gram246_run0_eq : (box36647_11_gram245_left.bind (run row36647Orientation.signs 8 0x80737042408180418120821082a6806581948754865472549154605250614051502185a681a67495a2654265a1652165956485648654)) = box36647_11_gram246_run0 := by decide +kernel

private def box36647_11_gram246_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram246_run0.bind (run row36647Orientation.signs 8 0x80737042408180418120821082a6806581948754865472549154605250614051502185a681a6))).map Grid.toRows)
private def box36647_11_gram246_run8 : Option (Grid 11) := box36647_11_gram246_run8Rows.map Grid.ofRows
private theorem box36647_11_gram246_run8_eq : (box36647_11_gram246_run0.bind (run row36647Orientation.signs 8 0x80737042408180418120821082a6806581948754865472549154605250614051502185a681a6)) = box36647_11_gram246_run8 := by decide +kernel

private def box36647_11_gram246_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram246_run8.bind (run row36647Orientation.signs 8 0x80737042408180418120821082a68065819487548654))).map Grid.toRows)
private def box36647_11_gram246_run16 : Option (Grid 11) := box36647_11_gram246_run16Rows.map Grid.ofRows
private theorem box36647_11_gram246_run16_eq : (box36647_11_gram246_run8.bind (run row36647Orientation.signs 8 0x80737042408180418120821082a68065819487548654)) = box36647_11_gram246_run16 := by decide +kernel

private def box36647_11_gram246_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram246_run16.bind (run row36647Orientation.signs 3 0x807370424081))).map Grid.toRows)
private def box36647_11_gram246_run24 : Option (Grid 11) := box36647_11_gram246_run24Rows.map Grid.ofRows
private theorem box36647_11_gram246_run24_eq : (box36647_11_gram246_run16.bind (run row36647Orientation.signs 3 0x807370424081)) = box36647_11_gram246_run24 := by decide +kernel

private theorem box36647_11_gram246_run : box36647_11_gram245_left.bind (run row36647Orientation.signs 27 0x80737042408180418120821082a6806581948754865472549154605250614051502185a681a67495a2654265a1652165956485648654) = box36647_11_gram246_run24 :=
  run_from_eq row36647Orientation.signs 8 19 0x80737042408180418120821082a6806581948754865472549154605250614051502185a681a67495a2654265a1652165956485648654 box36647_11_gram246_run0_eq (run_from_eq row36647Orientation.signs 8 11 0x80737042408180418120821082a6806581948754865472549154605250614051502185a681a6 box36647_11_gram246_run8_eq (run_from_eq row36647Orientation.signs 8 3 0x80737042408180418120821082a68065819487548654 box36647_11_gram246_run16_eq (box36647_11_gram246_run24_eq)))

def box36647_11_gram246 : Tree 11 := .close 27 0x80737042408180418120821082a6806581948754865472549154605250614051502185a681a67495a2654265a1652165956485648654
private theorem box36647_11_gram246_checked : box36647_11_gram246.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram245_left = true :=
  Tree.checkToFrom_close_eq box36647_11_gram246_run (by decide +kernel)

private def box36647_11_gram247_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram245_right.bind (run row36647Orientation.signs 8 0x508450424081405185418160812081a6a16580658654825461526052506185a682a642652165865461546152605250618230))).map Grid.toRows)
private def box36647_11_gram247_run0 : Option (Grid 11) := box36647_11_gram247_run0Rows.map Grid.ofRows
private theorem box36647_11_gram247_run0_eq : (box36647_11_gram245_right.bind (run row36647Orientation.signs 8 0x508450424081405185418160812081a6a16580658654825461526052506185a682a642652165865461546152605250618230)) = box36647_11_gram247_run0 := by decide +kernel

private def box36647_11_gram247_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram247_run0.bind (run row36647Orientation.signs 8 0x508450424081405185418160812081a6a16580658654825461526052506185a682a6))).map Grid.toRows)
private def box36647_11_gram247_run8 : Option (Grid 11) := box36647_11_gram247_run8Rows.map Grid.ofRows
private theorem box36647_11_gram247_run8_eq : (box36647_11_gram247_run0.bind (run row36647Orientation.signs 8 0x508450424081405185418160812081a6a16580658654825461526052506185a682a6)) = box36647_11_gram247_run8 := by decide +kernel

private def box36647_11_gram247_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram247_run8.bind (run row36647Orientation.signs 8 0x508450424081405185418160812081a6a165))).map Grid.toRows)
private def box36647_11_gram247_run16 : Option (Grid 11) := box36647_11_gram247_run16Rows.map Grid.ofRows
private theorem box36647_11_gram247_run16_eq : (box36647_11_gram247_run8.bind (run row36647Orientation.signs 8 0x508450424081405185418160812081a6a165)) = box36647_11_gram247_run16 := by decide +kernel

private def box36647_11_gram247_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram247_run16.bind (run row36647Orientation.signs 1 0x5084))).map Grid.toRows)
private def box36647_11_gram247_run24 : Option (Grid 11) := box36647_11_gram247_run24Rows.map Grid.ofRows
private theorem box36647_11_gram247_run24_eq : (box36647_11_gram247_run16.bind (run row36647Orientation.signs 1 0x5084)) = box36647_11_gram247_run24 := by decide +kernel

private theorem box36647_11_gram247_run : box36647_11_gram245_right.bind (run row36647Orientation.signs 25 0x508450424081405185418160812081a6a16580658654825461526052506185a682a642652165865461546152605250618230) = box36647_11_gram247_run24 :=
  run_from_eq row36647Orientation.signs 8 17 0x508450424081405185418160812081a6a16580658654825461526052506185a682a642652165865461546152605250618230 box36647_11_gram247_run0_eq (run_from_eq row36647Orientation.signs 8 9 0x508450424081405185418160812081a6a16580658654825461526052506185a682a6 box36647_11_gram247_run8_eq (run_from_eq row36647Orientation.signs 8 1 0x508450424081405185418160812081a6a165 box36647_11_gram247_run16_eq (box36647_11_gram247_run24_eq)))

def box36647_11_gram247 : Tree 11 := .close 25 0x508450424081405185418160812081a6a16580658654825461526052506185a682a642652165865461546152605250618230
private theorem box36647_11_gram247_checked : box36647_11_gram247.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram245_right = true :=
  Tree.checkToFrom_close_eq box36647_11_gram247_run (by decide +kernel)

def box36647_11_gram245 : Tree 11 := .split 27 0x85a6865485a6865485a6865485a686542154615285a6216586546154425185a6216586a4819461949154615221a6a465426561949564 5 6 (136994537865100) box36647_11_gram246 box36647_11_gram247
private theorem box36647_11_gram245_checked : box36647_11_gram245.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram241_right = true :=
  Tree.checkToFrom_split_eq box36647_11_gram245_run box36647_11_gram245_left_eq box36647_11_gram245_right_eq box36647_11_gram246_checked box36647_11_gram247_checked

def box36647_11_gram241 : Tree 11 := .split 1 0x8154 4 6 (-186899799350857) box36647_11_gram242 box36647_11_gram245
private theorem box36647_11_gram241_checked : box36647_11_gram241.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram237_right = true :=
  Tree.checkToFrom_split_eq box36647_11_gram241_run box36647_11_gram241_left_eq box36647_11_gram241_right_eq box36647_11_gram242_checked box36647_11_gram245_checked

def box36647_11_gram237 : Tree 11 := .split 3 0x42a6a2655062 4 5 (12231384150709) box36647_11_gram238 box36647_11_gram241
private theorem box36647_11_gram237_checked : box36647_11_gram237.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram229_right = true :=
  Tree.checkToFrom_split_eq box36647_11_gram237_run box36647_11_gram237_left_eq box36647_11_gram237_right_eq box36647_11_gram238_checked box36647_11_gram241_checked

def box36647_11_gram229 : Tree 11 := .split 3 0xa49686946194 5 6 (124518222493661) box36647_11_gram230 box36647_11_gram237
theorem box36647_11_gram229_checked : box36647_11_gram229.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram228_left = true :=
  Tree.checkToFrom_split_eq box36647_11_gram229_run box36647_11_gram229_left_eq box36647_11_gram229_right_eq box36647_11_gram230_checked box36647_11_gram237_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
