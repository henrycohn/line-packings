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
private def box36647_11_gram325_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram324_left.bind (run row36647Orientation.signs 3 0x82a686949864))).map Grid.toRows)
private def box36647_11_gram325_run0 : Option (Grid 11) := box36647_11_gram325_run0Rows.map Grid.ofRows
private theorem box36647_11_gram325_run0_eq : (box36647_11_gram324_left.bind (run row36647Orientation.signs 3 0x82a686949864)) = box36647_11_gram325_run0 := by decide +kernel

private theorem box36647_11_gram325_run : box36647_11_gram324_left.bind (run row36647Orientation.signs 3 0x82a686949864) = box36647_11_gram325_run0 :=
  box36647_11_gram325_run0_eq

private def box36647_11_gram325_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram325_run0 0 0 4 5 (12231384150709) false).map Grid.toRows)
private def box36647_11_gram325_left : Option (Grid 11) := box36647_11_gram325_leftRows.map Grid.ofRows
private theorem box36647_11_gram325_left_eq : splitChild? row36647Orientation.signs box36647_11_gram325_run0 0 0 4 5 (12231384150709) false = box36647_11_gram325_left := by decide +kernel

private def box36647_11_gram325_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram325_run0 0 0 4 5 (12231384150709) true).map Grid.toRows)
private def box36647_11_gram325_right : Option (Grid 11) := box36647_11_gram325_rightRows.map Grid.ofRows
private theorem box36647_11_gram325_right_eq : splitChild? row36647Orientation.signs box36647_11_gram325_run0 0 0 4 5 (12231384150709) true = box36647_11_gram325_right := by decide +kernel

private def box36647_11_gram326_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram325_left.bind (run row36647Orientation.signs 8 0x9041405142a69154815450626052a4515041))).map Grid.toRows)
private def box36647_11_gram326_run0 : Option (Grid 11) := box36647_11_gram326_run0Rows.map Grid.ofRows
private theorem box36647_11_gram326_run0_eq : (box36647_11_gram325_left.bind (run row36647Orientation.signs 8 0x9041405142a69154815450626052a4515041)) = box36647_11_gram326_run0 := by decide +kernel

private def box36647_11_gram326_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram326_run0.bind (run row36647Orientation.signs 1 0x9041))).map Grid.toRows)
private def box36647_11_gram326_run8 : Option (Grid 11) := box36647_11_gram326_run8Rows.map Grid.ofRows
private theorem box36647_11_gram326_run8_eq : (box36647_11_gram326_run0.bind (run row36647Orientation.signs 1 0x9041)) = box36647_11_gram326_run8 := by decide +kernel

private theorem box36647_11_gram326_run : box36647_11_gram325_left.bind (run row36647Orientation.signs 9 0x9041405142a69154815450626052a4515041) = box36647_11_gram326_run8 :=
  run_from_eq row36647Orientation.signs 8 1 0x9041405142a69154815450626052a4515041 box36647_11_gram326_run0_eq (box36647_11_gram326_run8_eq)

private def box36647_11_gram326_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram326_run8 0 0 4 6 (-186899799350857) false).map Grid.toRows)
private def box36647_11_gram326_left : Option (Grid 11) := box36647_11_gram326_leftRows.map Grid.ofRows
private theorem box36647_11_gram326_left_eq : splitChild? row36647Orientation.signs box36647_11_gram326_run8 0 0 4 6 (-186899799350857) false = box36647_11_gram326_left := by decide +kernel

private def box36647_11_gram326_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram326_run8 0 0 4 6 (-186899799350857) true).map Grid.toRows)
private def box36647_11_gram326_right : Option (Grid 11) := box36647_11_gram326_rightRows.map Grid.ofRows
private theorem box36647_11_gram326_right_eq : splitChild? row36647Orientation.signs box36647_11_gram326_run8 0 0 4 6 (-186899799350857) true = box36647_11_gram326_right := by decide +kernel

private def box36647_11_gram327_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram326_left.bind (run row36647Orientation.signs 8 0x85a6867282a9a964985485a6a46586949564))).map Grid.toRows)
private def box36647_11_gram327_run0 : Option (Grid 11) := box36647_11_gram327_run0Rows.map Grid.ofRows
private theorem box36647_11_gram327_run0_eq : (box36647_11_gram326_left.bind (run row36647Orientation.signs 8 0x85a6867282a9a964985485a6a46586949564)) = box36647_11_gram327_run0 := by decide +kernel

private def box36647_11_gram327_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram327_run0.bind (run row36647Orientation.signs 1 0x85a6))).map Grid.toRows)
private def box36647_11_gram327_run8 : Option (Grid 11) := box36647_11_gram327_run8Rows.map Grid.ofRows
private theorem box36647_11_gram327_run8_eq : (box36647_11_gram327_run0.bind (run row36647Orientation.signs 1 0x85a6)) = box36647_11_gram327_run8 := by decide +kernel

private theorem box36647_11_gram327_run : box36647_11_gram326_left.bind (run row36647Orientation.signs 9 0x85a6867282a9a964985485a6a46586949564) = box36647_11_gram327_run8 :=
  run_from_eq row36647Orientation.signs 8 1 0x85a6867282a9a964985485a6a46586949564 box36647_11_gram327_run0_eq (box36647_11_gram327_run8_eq)

private def box36647_11_gram327_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram327_run8 0 0 5 6 (161947168607978) false).map Grid.toRows)
private def box36647_11_gram327_left : Option (Grid 11) := box36647_11_gram327_leftRows.map Grid.ofRows
private theorem box36647_11_gram327_left_eq : splitChild? row36647Orientation.signs box36647_11_gram327_run8 0 0 5 6 (161947168607978) false = box36647_11_gram327_left := by decide +kernel

private def box36647_11_gram327_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram327_run8 0 0 5 6 (161947168607978) true).map Grid.toRows)
private def box36647_11_gram327_right : Option (Grid 11) := box36647_11_gram327_rightRows.map Grid.ofRows
private theorem box36647_11_gram327_right_eq : splitChild? row36647Orientation.signs box36647_11_gram327_run8 0 0 5 6 (161947168607978) true = box36647_11_gram327_right := by decide +kernel

private def box36647_11_gram328_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram327_left.bind (run row36647Orientation.signs 8 0x908690856085806550849854865490545062805260524052821085a650868654825481548054605285a6865485a6426580658654))).map Grid.toRows)
private def box36647_11_gram328_run0 : Option (Grid 11) := box36647_11_gram328_run0Rows.map Grid.ofRows
private theorem box36647_11_gram328_run0_eq : (box36647_11_gram327_left.bind (run row36647Orientation.signs 8 0x908690856085806550849854865490545062805260524052821085a650868654825481548054605285a6865485a6426580658654)) = box36647_11_gram328_run0 := by decide +kernel

private def box36647_11_gram328_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram328_run0.bind (run row36647Orientation.signs 8 0x908690856085806550849854865490545062805260524052821085a65086865482548154))).map Grid.toRows)
private def box36647_11_gram328_run8 : Option (Grid 11) := box36647_11_gram328_run8Rows.map Grid.ofRows
private theorem box36647_11_gram328_run8_eq : (box36647_11_gram328_run0.bind (run row36647Orientation.signs 8 0x908690856085806550849854865490545062805260524052821085a65086865482548154)) = box36647_11_gram328_run8 := by decide +kernel

private def box36647_11_gram328_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram328_run8.bind (run row36647Orientation.signs 8 0x9086908560858065508498548654905450628052))).map Grid.toRows)
private def box36647_11_gram328_run16 : Option (Grid 11) := box36647_11_gram328_run16Rows.map Grid.ofRows
private theorem box36647_11_gram328_run16_eq : (box36647_11_gram328_run8.bind (run row36647Orientation.signs 8 0x9086908560858065508498548654905450628052)) = box36647_11_gram328_run16 := by decide +kernel

private def box36647_11_gram328_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram328_run16.bind (run row36647Orientation.signs 2 0x90869085))).map Grid.toRows)
private def box36647_11_gram328_run24 : Option (Grid 11) := box36647_11_gram328_run24Rows.map Grid.ofRows
private theorem box36647_11_gram328_run24_eq : (box36647_11_gram328_run16.bind (run row36647Orientation.signs 2 0x90869085)) = box36647_11_gram328_run24 := by decide +kernel

private theorem box36647_11_gram328_run : box36647_11_gram327_left.bind (run row36647Orientation.signs 26 0x908690856085806550849854865490545062805260524052821085a650868654825481548054605285a6865485a6426580658654) = box36647_11_gram328_run24 :=
  run_from_eq row36647Orientation.signs 8 18 0x908690856085806550849854865490545062805260524052821085a650868654825481548054605285a6865485a6426580658654 box36647_11_gram328_run0_eq (run_from_eq row36647Orientation.signs 8 10 0x908690856085806550849854865490545062805260524052821085a65086865482548154 box36647_11_gram328_run8_eq (run_from_eq row36647Orientation.signs 8 2 0x9086908560858065508498548654905450628052 box36647_11_gram328_run16_eq (box36647_11_gram328_run24_eq)))

def box36647_11_gram328 : Tree 11 := .close 26 0x908690856085806550849854865490545062805260524052821085a650868654825481548054605285a6865485a6426580658654
private theorem box36647_11_gram328_checked : box36647_11_gram328.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram327_left = true :=
  Tree.checkToFrom_close_eq box36647_11_gram328_run (by decide +kernel)

private def box36647_11_gram329_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram327_right.bind (run row36647Orientation.signs 8 0x20a992a890a8a098908598549054a083a392a9829562a0625062605292a8509885a6985486549041821082a985a681a686548054405185a66194a96498548654915486725062605282a985a686a521a58095a465a2659564))).map Grid.toRows)
private def box36647_11_gram329_run0 : Option (Grid 11) := box36647_11_gram329_run0Rows.map Grid.ofRows
private theorem box36647_11_gram329_run0_eq : (box36647_11_gram327_right.bind (run row36647Orientation.signs 8 0x20a992a890a8a098908598549054a083a392a9829562a0625062605292a8509885a6985486549041821082a985a681a686548054405185a66194a96498548654915486725062605282a985a686a521a58095a465a2659564)) = box36647_11_gram329_run0 := by decide +kernel

private def box36647_11_gram329_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram329_run0.bind (run row36647Orientation.signs 8 0x20a992a890a8a098908598549054a083a392a9829562a0625062605292a8509885a6985486549041821082a985a681a686548054405185a66194a964985486549154867250626052))).map Grid.toRows)
private def box36647_11_gram329_run8 : Option (Grid 11) := box36647_11_gram329_run8Rows.map Grid.ofRows
private theorem box36647_11_gram329_run8_eq : (box36647_11_gram329_run0.bind (run row36647Orientation.signs 8 0x20a992a890a8a098908598549054a083a392a9829562a0625062605292a8509885a6985486549041821082a985a681a686548054405185a66194a964985486549154867250626052)) = box36647_11_gram329_run8 := by decide +kernel

private def box36647_11_gram329_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram329_run8.bind (run row36647Orientation.signs 8 0x20a992a890a8a098908598549054a083a392a9829562a0625062605292a8509885a6985486549041821082a985a681a686548054405185a6))).map Grid.toRows)
private def box36647_11_gram329_run16 : Option (Grid 11) := box36647_11_gram329_run16Rows.map Grid.ofRows
private theorem box36647_11_gram329_run16_eq : (box36647_11_gram329_run8.bind (run row36647Orientation.signs 8 0x20a992a890a8a098908598549054a083a392a9829562a0625062605292a8509885a6985486549041821082a985a681a686548054405185a6)) = box36647_11_gram329_run16 := by decide +kernel

private def box36647_11_gram329_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram329_run16.bind (run row36647Orientation.signs 8 0x20a992a890a8a098908598549054a083a392a9829562a0625062605292a8509885a6985486549041))).map Grid.toRows)
private def box36647_11_gram329_run24 : Option (Grid 11) := box36647_11_gram329_run24Rows.map Grid.ofRows
private theorem box36647_11_gram329_run24_eq : (box36647_11_gram329_run16.bind (run row36647Orientation.signs 8 0x20a992a890a8a098908598549054a083a392a9829562a0625062605292a8509885a6985486549041)) = box36647_11_gram329_run24 := by decide +kernel

private def box36647_11_gram329_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram329_run24.bind (run row36647Orientation.signs 8 0x20a992a890a8a098908598549054a083a392a9829562a062))).map Grid.toRows)
private def box36647_11_gram329_run32 : Option (Grid 11) := box36647_11_gram329_run32Rows.map Grid.ofRows
private theorem box36647_11_gram329_run32_eq : (box36647_11_gram329_run24.bind (run row36647Orientation.signs 8 0x20a992a890a8a098908598549054a083a392a9829562a062)) = box36647_11_gram329_run32 := by decide +kernel

private def box36647_11_gram329_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram329_run32.bind (run row36647Orientation.signs 4 0x20a992a890a8a098))).map Grid.toRows)
private def box36647_11_gram329_run40 : Option (Grid 11) := box36647_11_gram329_run40Rows.map Grid.ofRows
private theorem box36647_11_gram329_run40_eq : (box36647_11_gram329_run32.bind (run row36647Orientation.signs 4 0x20a992a890a8a098)) = box36647_11_gram329_run40 := by decide +kernel

private theorem box36647_11_gram329_run : box36647_11_gram327_right.bind (run row36647Orientation.signs 44 0x20a992a890a8a098908598549054a083a392a9829562a0625062605292a8509885a6985486549041821082a985a681a686548054405185a66194a96498548654915486725062605282a985a686a521a58095a465a2659564) = box36647_11_gram329_run40 :=
  run_from_eq row36647Orientation.signs 8 36 0x20a992a890a8a098908598549054a083a392a9829562a0625062605292a8509885a6985486549041821082a985a681a686548054405185a66194a96498548654915486725062605282a985a686a521a58095a465a2659564 box36647_11_gram329_run0_eq (run_from_eq row36647Orientation.signs 8 28 0x20a992a890a8a098908598549054a083a392a9829562a0625062605292a8509885a6985486549041821082a985a681a686548054405185a66194a964985486549154867250626052 box36647_11_gram329_run8_eq (run_from_eq row36647Orientation.signs 8 20 0x20a992a890a8a098908598549054a083a392a9829562a0625062605292a8509885a6985486549041821082a985a681a686548054405185a6 box36647_11_gram329_run16_eq (run_from_eq row36647Orientation.signs 8 12 0x20a992a890a8a098908598549054a083a392a9829562a0625062605292a8509885a6985486549041 box36647_11_gram329_run24_eq (run_from_eq row36647Orientation.signs 8 4 0x20a992a890a8a098908598549054a083a392a9829562a062 box36647_11_gram329_run32_eq (box36647_11_gram329_run40_eq)))))

def box36647_11_gram329 : Tree 11 := .close 44 0x20a992a890a8a098908598549054a083a392a9829562a0625062605292a8509885a6985486549041821082a985a681a686548054405185a66194a96498548654915486725062605282a985a686a521a58095a465a2659564
private theorem box36647_11_gram329_checked : box36647_11_gram329.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram327_right = true :=
  Tree.checkToFrom_close_eq box36647_11_gram329_run (by decide +kernel)

def box36647_11_gram327 : Tree 11 := .split 9 0x85a6867282a9a964985485a6a46586949564 5 6 (161947168607978) box36647_11_gram328 box36647_11_gram329
private theorem box36647_11_gram327_checked : box36647_11_gram327.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram326_left = true :=
  Tree.checkToFrom_split_eq box36647_11_gram327_run box36647_11_gram327_left_eq box36647_11_gram327_right_eq box36647_11_gram328_checked box36647_11_gram329_checked

private def box36647_11_gram330_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram326_right.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a6865485a6865485a6865485a68065865485a6865485a6865485a6865485a686a443a8a465))).map Grid.toRows)
private def box36647_11_gram330_run0 : Option (Grid 11) := box36647_11_gram330_run0Rows.map Grid.ofRows
private theorem box36647_11_gram330_run0_eq : (box36647_11_gram326_right.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a6865485a6865485a6865485a68065865485a6865485a6865485a6865485a686a443a8a465)) = box36647_11_gram330_run0 := by decide +kernel

private def box36647_11_gram330_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram330_run0.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a6865485a6865485a6865485a68065865485a68654))).map Grid.toRows)
private def box36647_11_gram330_run8 : Option (Grid 11) := box36647_11_gram330_run8Rows.map Grid.ofRows
private theorem box36647_11_gram330_run8_eq : (box36647_11_gram330_run0.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a6865485a6865485a6865485a68065865485a68654)) = box36647_11_gram330_run8 := by decide +kernel

private def box36647_11_gram330_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram330_run8.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a6865485a6))).map Grid.toRows)
private def box36647_11_gram330_run16 : Option (Grid 11) := box36647_11_gram330_run16Rows.map Grid.ofRows
private theorem box36647_11_gram330_run16_eq : (box36647_11_gram330_run8.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a6865485a6)) = box36647_11_gram330_run16 := by decide +kernel

private def box36647_11_gram330_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram330_run16.bind (run row36647Orientation.signs 1 0x85a6))).map Grid.toRows)
private def box36647_11_gram330_run24 : Option (Grid 11) := box36647_11_gram330_run24Rows.map Grid.ofRows
private theorem box36647_11_gram330_run24_eq : (box36647_11_gram330_run16.bind (run row36647Orientation.signs 1 0x85a6)) = box36647_11_gram330_run24 := by decide +kernel

private theorem box36647_11_gram330_run : box36647_11_gram326_right.bind (run row36647Orientation.signs 25 0x85a6865485a6865485a6865485a6865485a6865485a6865485a68065865485a6865485a6865485a6865485a686a443a8a465) = box36647_11_gram330_run24 :=
  run_from_eq row36647Orientation.signs 8 17 0x85a6865485a6865485a6865485a6865485a6865485a6865485a68065865485a6865485a6865485a6865485a686a443a8a465 box36647_11_gram330_run0_eq (run_from_eq row36647Orientation.signs 8 9 0x85a6865485a6865485a6865485a6865485a6865485a6865485a68065865485a68654 box36647_11_gram330_run8_eq (run_from_eq row36647Orientation.signs 8 1 0x85a6865485a6865485a6865485a6865485a6 box36647_11_gram330_run16_eq (box36647_11_gram330_run24_eq)))

private def box36647_11_gram330_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram330_run24 0 0 5 6 (161947168607978) false).map Grid.toRows)
private def box36647_11_gram330_left : Option (Grid 11) := box36647_11_gram330_leftRows.map Grid.ofRows
private theorem box36647_11_gram330_left_eq : splitChild? row36647Orientation.signs box36647_11_gram330_run24 0 0 5 6 (161947168607978) false = box36647_11_gram330_left := by decide +kernel

private def box36647_11_gram330_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram330_run24 0 0 5 6 (161947168607978) true).map Grid.toRows)
private def box36647_11_gram330_right : Option (Grid 11) := box36647_11_gram330_rightRows.map Grid.ofRows
private theorem box36647_11_gram330_right_eq : splitChild? row36647Orientation.signs box36647_11_gram330_run24 0 0 5 6 (161947168607978) true = box36647_11_gram330_right := by decide +kernel

private def box36647_11_gram331_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram330_left.bind (run row36647Orientation.signs 8 0x509885a69586908686a59854905450628652605240528542821085a6508680658654825481542154605285a6426595648654))).map Grid.toRows)
private def box36647_11_gram331_run0 : Option (Grid 11) := box36647_11_gram331_run0Rows.map Grid.ofRows
private theorem box36647_11_gram331_run0_eq : (box36647_11_gram330_left.bind (run row36647Orientation.signs 8 0x509885a69586908686a59854905450628652605240528542821085a6508680658654825481542154605285a6426595648654)) = box36647_11_gram331_run0 := by decide +kernel

private def box36647_11_gram331_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram331_run0.bind (run row36647Orientation.signs 8 0x509885a69586908686a59854905450628652605240528542821085a6508680658654))).map Grid.toRows)
private def box36647_11_gram331_run8 : Option (Grid 11) := box36647_11_gram331_run8Rows.map Grid.ofRows
private theorem box36647_11_gram331_run8_eq : (box36647_11_gram331_run0.bind (run row36647Orientation.signs 8 0x509885a69586908686a59854905450628652605240528542821085a6508680658654)) = box36647_11_gram331_run8 := by decide +kernel

private def box36647_11_gram331_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram331_run8.bind (run row36647Orientation.signs 8 0x509885a69586908686a59854905450628652))).map Grid.toRows)
private def box36647_11_gram331_run16 : Option (Grid 11) := box36647_11_gram331_run16Rows.map Grid.ofRows
private theorem box36647_11_gram331_run16_eq : (box36647_11_gram331_run8.bind (run row36647Orientation.signs 8 0x509885a69586908686a59854905450628652)) = box36647_11_gram331_run16 := by decide +kernel

private def box36647_11_gram331_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram331_run16.bind (run row36647Orientation.signs 1 0x5098))).map Grid.toRows)
private def box36647_11_gram331_run24 : Option (Grid 11) := box36647_11_gram331_run24Rows.map Grid.ofRows
private theorem box36647_11_gram331_run24_eq : (box36647_11_gram331_run16.bind (run row36647Orientation.signs 1 0x5098)) = box36647_11_gram331_run24 := by decide +kernel

private theorem box36647_11_gram331_run : box36647_11_gram330_left.bind (run row36647Orientation.signs 25 0x509885a69586908686a59854905450628652605240528542821085a6508680658654825481542154605285a6426595648654) = box36647_11_gram331_run24 :=
  run_from_eq row36647Orientation.signs 8 17 0x509885a69586908686a59854905450628652605240528542821085a6508680658654825481542154605285a6426595648654 box36647_11_gram331_run0_eq (run_from_eq row36647Orientation.signs 8 9 0x509885a69586908686a59854905450628652605240528542821085a6508680658654 box36647_11_gram331_run8_eq (run_from_eq row36647Orientation.signs 8 1 0x509885a69586908686a59854905450628652 box36647_11_gram331_run16_eq (box36647_11_gram331_run24_eq)))

def box36647_11_gram331 : Tree 11 := .close 25 0x509885a69586908686a59854905450628652605240528542821085a6508680658654825481542154605285a6426595648654
private theorem box36647_11_gram331_checked : box36647_11_gram331.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram330_left = true :=
  Tree.checkToFrom_close_eq box36647_11_gram331_run (by decide +kernel)

private def box36647_11_gram332_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram330_right.bind (run row36647Orientation.signs 8 0x80323241432121a03160823082a943a8a098a98686a598548054a083a062506260528542a34232a19041327031608210509885a663849854865481543154438285427061405190413270821082a985a66194a9649854865491548154715421548054637250626052405185a6a4657465a2654265956486547062506276526052))).map Grid.toRows)
private def box36647_11_gram332_run0 : Option (Grid 11) := box36647_11_gram332_run0Rows.map Grid.ofRows
private theorem box36647_11_gram332_run0_eq : (box36647_11_gram330_right.bind (run row36647Orientation.signs 8 0x80323241432121a03160823082a943a8a098a98686a598548054a083a062506260528542a34232a19041327031608210509885a663849854865481543154438285427061405190413270821082a985a66194a9649854865491548154715421548054637250626052405185a6a4657465a2654265956486547062506276526052)) = box36647_11_gram332_run0 := by decide +kernel

private def box36647_11_gram332_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram332_run0.bind (run row36647Orientation.signs 8 0x80323241432121a03160823082a943a8a098a98686a598548054a083a062506260528542a34232a19041327031608210509885a663849854865481543154438285427061405190413270821082a985a66194a9649854865491548154715421548054637250626052405185a6a4657465))).map Grid.toRows)
private def box36647_11_gram332_run8 : Option (Grid 11) := box36647_11_gram332_run8Rows.map Grid.ofRows
private theorem box36647_11_gram332_run8_eq : (box36647_11_gram332_run0.bind (run row36647Orientation.signs 8 0x80323241432121a03160823082a943a8a098a98686a598548054a083a062506260528542a34232a19041327031608210509885a663849854865481543154438285427061405190413270821082a985a66194a9649854865491548154715421548054637250626052405185a6a4657465)) = box36647_11_gram332_run8 := by decide +kernel

private def box36647_11_gram332_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram332_run8.bind (run row36647Orientation.signs 8 0x80323241432121a03160823082a943a8a098a98686a598548054a083a062506260528542a34232a19041327031608210509885a663849854865481543154438285427061405190413270821082a985a66194a964985486549154815471542154))).map Grid.toRows)
private def box36647_11_gram332_run16 : Option (Grid 11) := box36647_11_gram332_run16Rows.map Grid.ofRows
private theorem box36647_11_gram332_run16_eq : (box36647_11_gram332_run8.bind (run row36647Orientation.signs 8 0x80323241432121a03160823082a943a8a098a98686a598548054a083a062506260528542a34232a19041327031608210509885a663849854865481543154438285427061405190413270821082a985a66194a964985486549154815471542154)) = box36647_11_gram332_run16 := by decide +kernel

private def box36647_11_gram332_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram332_run16.bind (run row36647Orientation.signs 8 0x80323241432121a03160823082a943a8a098a98686a598548054a083a062506260528542a34232a19041327031608210509885a663849854865481543154438285427061405190413270821082a985a6))).map Grid.toRows)
private def box36647_11_gram332_run24 : Option (Grid 11) := box36647_11_gram332_run24Rows.map Grid.ofRows
private theorem box36647_11_gram332_run24_eq : (box36647_11_gram332_run16.bind (run row36647Orientation.signs 8 0x80323241432121a03160823082a943a8a098a98686a598548054a083a062506260528542a34232a19041327031608210509885a663849854865481543154438285427061405190413270821082a985a6)) = box36647_11_gram332_run24 := by decide +kernel

private def box36647_11_gram332_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram332_run24.bind (run row36647Orientation.signs 8 0x80323241432121a03160823082a943a8a098a98686a598548054a083a062506260528542a34232a19041327031608210509885a6638498548654815431544382))).map Grid.toRows)
private def box36647_11_gram332_run32 : Option (Grid 11) := box36647_11_gram332_run32Rows.map Grid.ofRows
private theorem box36647_11_gram332_run32_eq : (box36647_11_gram332_run24.bind (run row36647Orientation.signs 8 0x80323241432121a03160823082a943a8a098a98686a598548054a083a062506260528542a34232a19041327031608210509885a6638498548654815431544382)) = box36647_11_gram332_run32 := by decide +kernel

private def box36647_11_gram332_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram332_run32.bind (run row36647Orientation.signs 8 0x80323241432121a03160823082a943a8a098a98686a598548054a083a062506260528542a34232a19041327031608210))).map Grid.toRows)
private def box36647_11_gram332_run40 : Option (Grid 11) := box36647_11_gram332_run40Rows.map Grid.ofRows
private theorem box36647_11_gram332_run40_eq : (box36647_11_gram332_run32.bind (run row36647Orientation.signs 8 0x80323241432121a03160823082a943a8a098a98686a598548054a083a062506260528542a34232a19041327031608210)) = box36647_11_gram332_run40 := by decide +kernel

private def box36647_11_gram332_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram332_run40.bind (run row36647Orientation.signs 8 0x80323241432121a03160823082a943a8a098a98686a598548054a083a0625062))).map Grid.toRows)
private def box36647_11_gram332_run48 : Option (Grid 11) := box36647_11_gram332_run48Rows.map Grid.ofRows
private theorem box36647_11_gram332_run48_eq : (box36647_11_gram332_run40.bind (run row36647Orientation.signs 8 0x80323241432121a03160823082a943a8a098a98686a598548054a083a0625062)) = box36647_11_gram332_run48 := by decide +kernel

private def box36647_11_gram332_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram332_run48.bind (run row36647Orientation.signs 8 0x80323241432121a03160823082a943a8))).map Grid.toRows)
private def box36647_11_gram332_run56 : Option (Grid 11) := box36647_11_gram332_run56Rows.map Grid.ofRows
private theorem box36647_11_gram332_run56_eq : (box36647_11_gram332_run48.bind (run row36647Orientation.signs 8 0x80323241432121a03160823082a943a8)) = box36647_11_gram332_run56 := by decide +kernel

private theorem box36647_11_gram332_run : box36647_11_gram330_right.bind (run row36647Orientation.signs 64 0x80323241432121a03160823082a943a8a098a98686a598548054a083a062506260528542a34232a19041327031608210509885a663849854865481543154438285427061405190413270821082a985a66194a9649854865491548154715421548054637250626052405185a6a4657465a2654265956486547062506276526052) = box36647_11_gram332_run56 :=
  run_from_eq row36647Orientation.signs 8 56 0x80323241432121a03160823082a943a8a098a98686a598548054a083a062506260528542a34232a19041327031608210509885a663849854865481543154438285427061405190413270821082a985a66194a9649854865491548154715421548054637250626052405185a6a4657465a2654265956486547062506276526052 box36647_11_gram332_run0_eq (run_from_eq row36647Orientation.signs 8 48 0x80323241432121a03160823082a943a8a098a98686a598548054a083a062506260528542a34232a19041327031608210509885a663849854865481543154438285427061405190413270821082a985a66194a9649854865491548154715421548054637250626052405185a6a4657465 box36647_11_gram332_run8_eq (run_from_eq row36647Orientation.signs 8 40 0x80323241432121a03160823082a943a8a098a98686a598548054a083a062506260528542a34232a19041327031608210509885a663849854865481543154438285427061405190413270821082a985a66194a964985486549154815471542154 box36647_11_gram332_run16_eq (run_from_eq row36647Orientation.signs 8 32 0x80323241432121a03160823082a943a8a098a98686a598548054a083a062506260528542a34232a19041327031608210509885a663849854865481543154438285427061405190413270821082a985a6 box36647_11_gram332_run24_eq (run_from_eq row36647Orientation.signs 8 24 0x80323241432121a03160823082a943a8a098a98686a598548054a083a062506260528542a34232a19041327031608210509885a6638498548654815431544382 box36647_11_gram332_run32_eq (run_from_eq row36647Orientation.signs 8 16 0x80323241432121a03160823082a943a8a098a98686a598548054a083a062506260528542a34232a19041327031608210 box36647_11_gram332_run40_eq (run_from_eq row36647Orientation.signs 8 8 0x80323241432121a03160823082a943a8a098a98686a598548054a083a0625062 box36647_11_gram332_run48_eq (box36647_11_gram332_run56_eq)))))))

def box36647_11_gram332 : Tree 11 := .close 64 0x80323241432121a03160823082a943a8a098a98686a598548054a083a062506260528542a34232a19041327031608210509885a663849854865481543154438285427061405190413270821082a985a66194a9649854865491548154715421548054637250626052405185a6a4657465a2654265956486547062506276526052
private theorem box36647_11_gram332_checked : box36647_11_gram332.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram330_right = true :=
  Tree.checkToFrom_close_eq box36647_11_gram332_run (by decide +kernel)

def box36647_11_gram330 : Tree 11 := .split 25 0x85a6865485a6865485a6865485a6865485a6865485a6865485a68065865485a6865485a6865485a6865485a686a443a8a465 5 6 (161947168607978) box36647_11_gram331 box36647_11_gram332
private theorem box36647_11_gram330_checked : box36647_11_gram330.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram326_right = true :=
  Tree.checkToFrom_split_eq box36647_11_gram330_run box36647_11_gram330_left_eq box36647_11_gram330_right_eq box36647_11_gram331_checked box36647_11_gram332_checked

def box36647_11_gram326 : Tree 11 := .split 9 0x9041405142a69154815450626052a4515041 4 6 (-186899799350857) box36647_11_gram327 box36647_11_gram330
private theorem box36647_11_gram326_checked : box36647_11_gram326.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram325_left = true :=
  Tree.checkToFrom_split_eq box36647_11_gram326_run box36647_11_gram326_left_eq box36647_11_gram326_right_eq box36647_11_gram327_checked box36647_11_gram330_checked

private def box36647_11_gram333_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram325_right.bind (run row36647Orientation.signs 1 0xa052))).map Grid.toRows)
private def box36647_11_gram333_run0 : Option (Grid 11) := box36647_11_gram333_run0Rows.map Grid.ofRows
private theorem box36647_11_gram333_run0_eq : (box36647_11_gram325_right.bind (run row36647Orientation.signs 1 0xa052)) = box36647_11_gram333_run0 := by decide +kernel

private theorem box36647_11_gram333_run : box36647_11_gram325_right.bind (run row36647Orientation.signs 1 0xa052) = box36647_11_gram333_run0 :=
  box36647_11_gram333_run0_eq

private def box36647_11_gram333_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram333_run0 0 0 4 6 (-186899799350857) false).map Grid.toRows)
private def box36647_11_gram333_left : Option (Grid 11) := box36647_11_gram333_leftRows.map Grid.ofRows
private theorem box36647_11_gram333_left_eq : splitChild? row36647Orientation.signs box36647_11_gram333_run0 0 0 4 6 (-186899799350857) false = box36647_11_gram333_left := by decide +kernel

private def box36647_11_gram333_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram333_run0 0 0 4 6 (-186899799350857) true).map Grid.toRows)
private def box36647_11_gram333_right : Option (Grid 11) := box36647_11_gram333_rightRows.map Grid.ofRows
private theorem box36647_11_gram333_right_eq : splitChild? row36647Orientation.signs box36647_11_gram333_run0 0 0 4 6 (-186899799350857) true = box36647_11_gram333_right := by decide +kernel

private def box36647_11_gram334_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram333_left.bind (run row36647Orientation.signs 6 0x6194915442a6a49686949564))).map Grid.toRows)
private def box36647_11_gram334_run0 : Option (Grid 11) := box36647_11_gram334_run0Rows.map Grid.ofRows
private theorem box36647_11_gram334_run0_eq : (box36647_11_gram333_left.bind (run row36647Orientation.signs 6 0x6194915442a6a49686949564)) = box36647_11_gram334_run0 := by decide +kernel

private theorem box36647_11_gram334_run : box36647_11_gram333_left.bind (run row36647Orientation.signs 6 0x6194915442a6a49686949564) = box36647_11_gram334_run0 :=
  box36647_11_gram334_run0_eq

private def box36647_11_gram334_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram334_run0 0 0 5 6 (161947168607978) false).map Grid.toRows)
private def box36647_11_gram334_left : Option (Grid 11) := box36647_11_gram334_leftRows.map Grid.ofRows
private theorem box36647_11_gram334_left_eq : splitChild? row36647Orientation.signs box36647_11_gram334_run0 0 0 5 6 (161947168607978) false = box36647_11_gram334_left := by decide +kernel

private def box36647_11_gram334_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram334_run0 0 0 5 6 (161947168607978) true).map Grid.toRows)
private def box36647_11_gram334_right : Option (Grid 11) := box36647_11_gram334_rightRows.map Grid.ofRows
private theorem box36647_11_gram334_right_eq : splitChild? row36647Orientation.signs box36647_11_gram334_run0 0 0 5 6 (161947168607978) true = box36647_11_gram334_right := by decide +kernel

private def box36647_11_gram335_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram334_left.bind (run row36647Orientation.signs 8 0x85a6865485a6806586545062605285a68654867282a985a686a5a9649854506185a621a5a465a2656154))).map Grid.toRows)
private def box36647_11_gram335_run0 : Option (Grid 11) := box36647_11_gram335_run0Rows.map Grid.ofRows
private theorem box36647_11_gram335_run0_eq : (box36647_11_gram334_left.bind (run row36647Orientation.signs 8 0x85a6865485a6806586545062605285a68654867282a985a686a5a9649854506185a621a5a465a2656154)) = box36647_11_gram335_run0 := by decide +kernel

private def box36647_11_gram335_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram335_run0.bind (run row36647Orientation.signs 8 0x85a6865485a6806586545062605285a68654867282a985a686a5))).map Grid.toRows)
private def box36647_11_gram335_run8 : Option (Grid 11) := box36647_11_gram335_run8Rows.map Grid.ofRows
private theorem box36647_11_gram335_run8_eq : (box36647_11_gram335_run0.bind (run row36647Orientation.signs 8 0x85a6865485a6806586545062605285a68654867282a985a686a5)) = box36647_11_gram335_run8 := by decide +kernel

private def box36647_11_gram335_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram335_run8.bind (run row36647Orientation.signs 5 0x85a6865485a680658654))).map Grid.toRows)
private def box36647_11_gram335_run16 : Option (Grid 11) := box36647_11_gram335_run16Rows.map Grid.ofRows
private theorem box36647_11_gram335_run16_eq : (box36647_11_gram335_run8.bind (run row36647Orientation.signs 5 0x85a6865485a680658654)) = box36647_11_gram335_run16 := by decide +kernel

private theorem box36647_11_gram335_run : box36647_11_gram334_left.bind (run row36647Orientation.signs 21 0x85a6865485a6806586545062605285a68654867282a985a686a5a9649854506185a621a5a465a2656154) = box36647_11_gram335_run16 :=
  run_from_eq row36647Orientation.signs 8 13 0x85a6865485a6806586545062605285a68654867282a985a686a5a9649854506185a621a5a465a2656154 box36647_11_gram335_run0_eq (run_from_eq row36647Orientation.signs 8 5 0x85a6865485a6806586545062605285a68654867282a985a686a5 box36647_11_gram335_run8_eq (box36647_11_gram335_run16_eq))

private def box36647_11_gram335_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram335_run16 0 0 4 5 (18469541836428) false).map Grid.toRows)
private def box36647_11_gram335_left : Option (Grid 11) := box36647_11_gram335_leftRows.map Grid.ofRows
private theorem box36647_11_gram335_left_eq : splitChild? row36647Orientation.signs box36647_11_gram335_run16 0 0 4 5 (18469541836428) false = box36647_11_gram335_left := by decide +kernel

private def box36647_11_gram335_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram335_run16 0 0 4 5 (18469541836428) true).map Grid.toRows)
private def box36647_11_gram335_right : Option (Grid 11) := box36647_11_gram335_rightRows.map Grid.ofRows
private theorem box36647_11_gram335_right_eq : splitChild? row36647Orientation.signs box36647_11_gram335_run16 0 0 4 5 (18469541836428) true = box36647_11_gram335_right := by decide +kernel

private def box36647_11_gram336_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram335_left.bind (run row36647Orientation.signs 8 0x5084504240818120821082a985a681a6a986216561949854865491548054405185a64265956486548154))).map Grid.toRows)
private def box36647_11_gram336_run0 : Option (Grid 11) := box36647_11_gram336_run0Rows.map Grid.ofRows
private theorem box36647_11_gram336_run0_eq : (box36647_11_gram335_left.bind (run row36647Orientation.signs 8 0x5084504240818120821082a985a681a6a986216561949854865491548054405185a64265956486548154)) = box36647_11_gram336_run0 := by decide +kernel

private def box36647_11_gram336_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram336_run0.bind (run row36647Orientation.signs 8 0x5084504240818120821082a985a681a6a9862165619498548654))).map Grid.toRows)
private def box36647_11_gram336_run8 : Option (Grid 11) := box36647_11_gram336_run8Rows.map Grid.ofRows
private theorem box36647_11_gram336_run8_eq : (box36647_11_gram336_run0.bind (run row36647Orientation.signs 8 0x5084504240818120821082a985a681a6a9862165619498548654)) = box36647_11_gram336_run8 := by decide +kernel

private def box36647_11_gram336_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram336_run8.bind (run row36647Orientation.signs 5 0x50845042408181208210))).map Grid.toRows)
private def box36647_11_gram336_run16 : Option (Grid 11) := box36647_11_gram336_run16Rows.map Grid.ofRows
private theorem box36647_11_gram336_run16_eq : (box36647_11_gram336_run8.bind (run row36647Orientation.signs 5 0x50845042408181208210)) = box36647_11_gram336_run16 := by decide +kernel

private theorem box36647_11_gram336_run : box36647_11_gram335_left.bind (run row36647Orientation.signs 21 0x5084504240818120821082a985a681a6a986216561949854865491548054405185a64265956486548154) = box36647_11_gram336_run16 :=
  run_from_eq row36647Orientation.signs 8 13 0x5084504240818120821082a985a681a6a986216561949854865491548054405185a64265956486548154 box36647_11_gram336_run0_eq (run_from_eq row36647Orientation.signs 8 5 0x5084504240818120821082a985a681a6a9862165619498548654 box36647_11_gram336_run8_eq (box36647_11_gram336_run16_eq))

def box36647_11_gram336 : Tree 11 := .close 21 0x5084504240818120821082a985a681a6a986216561949854865491548054405185a64265956486548154
private theorem box36647_11_gram336_checked : box36647_11_gram336.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram335_left = true :=
  Tree.checkToFrom_close_eq box36647_11_gram336_run (by decide +kernel)

private def box36647_11_gram337_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram335_right.bind (run row36647Orientation.signs 8 0x542040a8a49840855084805450424081a961a061405150218120821082a985a681a6a165985486546154215480546052a9615061405185a6216561948654915450626052506185a64265619495648654915481546154))).map Grid.toRows)
private def box36647_11_gram337_run0 : Option (Grid 11) := box36647_11_gram337_run0Rows.map Grid.ofRows
private theorem box36647_11_gram337_run0_eq : (box36647_11_gram335_right.bind (run row36647Orientation.signs 8 0x542040a8a49840855084805450424081a961a061405150218120821082a985a681a6a165985486546154215480546052a9615061405185a6216561948654915450626052506185a64265619495648654915481546154)) = box36647_11_gram337_run0 := by decide +kernel

private def box36647_11_gram337_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram337_run0.bind (run row36647Orientation.signs 8 0x542040a8a49840855084805450424081a961a061405150218120821082a985a681a6a165985486546154215480546052a9615061405185a62165619486549154506260525061))).map Grid.toRows)
private def box36647_11_gram337_run8 : Option (Grid 11) := box36647_11_gram337_run8Rows.map Grid.ofRows
private theorem box36647_11_gram337_run8_eq : (box36647_11_gram337_run0.bind (run row36647Orientation.signs 8 0x542040a8a49840855084805450424081a961a061405150218120821082a985a681a6a165985486546154215480546052a9615061405185a62165619486549154506260525061)) = box36647_11_gram337_run8 := by decide +kernel

private def box36647_11_gram337_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram337_run8.bind (run row36647Orientation.signs 8 0x542040a8a49840855084805450424081a961a061405150218120821082a985a681a6a165985486546154215480546052a96150614051))).map Grid.toRows)
private def box36647_11_gram337_run16 : Option (Grid 11) := box36647_11_gram337_run16Rows.map Grid.ofRows
private theorem box36647_11_gram337_run16_eq : (box36647_11_gram337_run8.bind (run row36647Orientation.signs 8 0x542040a8a49840855084805450424081a961a061405150218120821082a985a681a6a165985486546154215480546052a96150614051)) = box36647_11_gram337_run16 := by decide +kernel

private def box36647_11_gram337_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram337_run16.bind (run row36647Orientation.signs 8 0x542040a8a49840855084805450424081a961a061405150218120821082a985a681a6a1659854))).map Grid.toRows)
private def box36647_11_gram337_run24 : Option (Grid 11) := box36647_11_gram337_run24Rows.map Grid.ofRows
private theorem box36647_11_gram337_run24_eq : (box36647_11_gram337_run16.bind (run row36647Orientation.signs 8 0x542040a8a49840855084805450424081a961a061405150218120821082a985a681a6a1659854)) = box36647_11_gram337_run24 := by decide +kernel

private def box36647_11_gram337_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram337_run24.bind (run row36647Orientation.signs 8 0x542040a8a49840855084805450424081a961a0614051))).map Grid.toRows)
private def box36647_11_gram337_run32 : Option (Grid 11) := box36647_11_gram337_run32Rows.map Grid.ofRows
private theorem box36647_11_gram337_run32_eq : (box36647_11_gram337_run24.bind (run row36647Orientation.signs 8 0x542040a8a49840855084805450424081a961a0614051)) = box36647_11_gram337_run32 := by decide +kernel

private def box36647_11_gram337_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram337_run32.bind (run row36647Orientation.signs 3 0x542040a8a498))).map Grid.toRows)
private def box36647_11_gram337_run40 : Option (Grid 11) := box36647_11_gram337_run40Rows.map Grid.ofRows
private theorem box36647_11_gram337_run40_eq : (box36647_11_gram337_run32.bind (run row36647Orientation.signs 3 0x542040a8a498)) = box36647_11_gram337_run40 := by decide +kernel

private theorem box36647_11_gram337_run : box36647_11_gram335_right.bind (run row36647Orientation.signs 43 0x542040a8a49840855084805450424081a961a061405150218120821082a985a681a6a165985486546154215480546052a9615061405185a6216561948654915450626052506185a64265619495648654915481546154) = box36647_11_gram337_run40 :=
  run_from_eq row36647Orientation.signs 8 35 0x542040a8a49840855084805450424081a961a061405150218120821082a985a681a6a165985486546154215480546052a9615061405185a6216561948654915450626052506185a64265619495648654915481546154 box36647_11_gram337_run0_eq (run_from_eq row36647Orientation.signs 8 27 0x542040a8a49840855084805450424081a961a061405150218120821082a985a681a6a165985486546154215480546052a9615061405185a62165619486549154506260525061 box36647_11_gram337_run8_eq (run_from_eq row36647Orientation.signs 8 19 0x542040a8a49840855084805450424081a961a061405150218120821082a985a681a6a165985486546154215480546052a96150614051 box36647_11_gram337_run16_eq (run_from_eq row36647Orientation.signs 8 11 0x542040a8a49840855084805450424081a961a061405150218120821082a985a681a6a1659854 box36647_11_gram337_run24_eq (run_from_eq row36647Orientation.signs 8 3 0x542040a8a49840855084805450424081a961a0614051 box36647_11_gram337_run32_eq (box36647_11_gram337_run40_eq)))))

def box36647_11_gram337 : Tree 11 := .close 43 0x542040a8a49840855084805450424081a961a061405150218120821082a985a681a6a165985486546154215480546052a9615061405185a6216561948654915450626052506185a64265619495648654915481546154
private theorem box36647_11_gram337_checked : box36647_11_gram337.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram335_right = true :=
  Tree.checkToFrom_close_eq box36647_11_gram337_run (by decide +kernel)

def box36647_11_gram335 : Tree 11 := .split 21 0x85a6865485a6806586545062605285a68654867282a985a686a5a9649854506185a621a5a465a2656154 4 5 (18469541836428) box36647_11_gram336 box36647_11_gram337
private theorem box36647_11_gram335_checked : box36647_11_gram335.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram334_left = true :=
  Tree.checkToFrom_split_eq box36647_11_gram335_run box36647_11_gram335_left_eq box36647_11_gram335_right_eq box36647_11_gram336_checked box36647_11_gram337_checked

private def box36647_11_gram338_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram334_right.bind (run row36647Orientation.signs 8 0x85a686728742823082a99854405185a642968095925486725062605290a1a961a0615061904182a985a64296927686a56194a96498549254915485a6a4657465a26542659564615450627652a05260525061))).map Grid.toRows)
private def box36647_11_gram338_run0 : Option (Grid 11) := box36647_11_gram338_run0Rows.map Grid.ofRows
private theorem box36647_11_gram338_run0_eq : (box36647_11_gram334_right.bind (run row36647Orientation.signs 8 0x85a686728742823082a99854405185a642968095925486725062605290a1a961a0615061904182a985a64296927686a56194a96498549254915485a6a4657465a26542659564615450627652a05260525061)) = box36647_11_gram338_run0 := by decide +kernel

private def box36647_11_gram338_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram338_run0.bind (run row36647Orientation.signs 8 0x85a686728742823082a99854405185a642968095925486725062605290a1a961a0615061904182a985a64296927686a56194a96498549254915485a6a4657465a265))).map Grid.toRows)
private def box36647_11_gram338_run8 : Option (Grid 11) := box36647_11_gram338_run8Rows.map Grid.ofRows
private theorem box36647_11_gram338_run8_eq : (box36647_11_gram338_run0.bind (run row36647Orientation.signs 8 0x85a686728742823082a99854405185a642968095925486725062605290a1a961a0615061904182a985a64296927686a56194a96498549254915485a6a4657465a265)) = box36647_11_gram338_run8 := by decide +kernel

private def box36647_11_gram338_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram338_run8.bind (run row36647Orientation.signs 8 0x85a686728742823082a99854405185a642968095925486725062605290a1a961a0615061904182a985a64296927686a56194))).map Grid.toRows)
private def box36647_11_gram338_run16 : Option (Grid 11) := box36647_11_gram338_run16Rows.map Grid.ofRows
private theorem box36647_11_gram338_run16_eq : (box36647_11_gram338_run8.bind (run row36647Orientation.signs 8 0x85a686728742823082a99854405185a642968095925486725062605290a1a961a0615061904182a985a64296927686a56194)) = box36647_11_gram338_run16 := by decide +kernel

private def box36647_11_gram338_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram338_run16.bind (run row36647Orientation.signs 8 0x85a686728742823082a99854405185a642968095925486725062605290a1a961a061))).map Grid.toRows)
private def box36647_11_gram338_run24 : Option (Grid 11) := box36647_11_gram338_run24Rows.map Grid.ofRows
private theorem box36647_11_gram338_run24_eq : (box36647_11_gram338_run16.bind (run row36647Orientation.signs 8 0x85a686728742823082a99854405185a642968095925486725062605290a1a961a061)) = box36647_11_gram338_run24 := by decide +kernel

private def box36647_11_gram338_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram338_run24.bind (run row36647Orientation.signs 8 0x85a686728742823082a99854405185a64296))).map Grid.toRows)
private def box36647_11_gram338_run32 : Option (Grid 11) := box36647_11_gram338_run32Rows.map Grid.ofRows
private theorem box36647_11_gram338_run32_eq : (box36647_11_gram338_run24.bind (run row36647Orientation.signs 8 0x85a686728742823082a99854405185a64296)) = box36647_11_gram338_run32 := by decide +kernel

private def box36647_11_gram338_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram338_run32.bind (run row36647Orientation.signs 1 0x85a6))).map Grid.toRows)
private def box36647_11_gram338_run40 : Option (Grid 11) := box36647_11_gram338_run40Rows.map Grid.ofRows
private theorem box36647_11_gram338_run40_eq : (box36647_11_gram338_run32.bind (run row36647Orientation.signs 1 0x85a6)) = box36647_11_gram338_run40 := by decide +kernel

private theorem box36647_11_gram338_run : box36647_11_gram334_right.bind (run row36647Orientation.signs 41 0x85a686728742823082a99854405185a642968095925486725062605290a1a961a0615061904182a985a64296927686a56194a96498549254915485a6a4657465a26542659564615450627652a05260525061) = box36647_11_gram338_run40 :=
  run_from_eq row36647Orientation.signs 8 33 0x85a686728742823082a99854405185a642968095925486725062605290a1a961a0615061904182a985a64296927686a56194a96498549254915485a6a4657465a26542659564615450627652a05260525061 box36647_11_gram338_run0_eq (run_from_eq row36647Orientation.signs 8 25 0x85a686728742823082a99854405185a642968095925486725062605290a1a961a0615061904182a985a64296927686a56194a96498549254915485a6a4657465a265 box36647_11_gram338_run8_eq (run_from_eq row36647Orientation.signs 8 17 0x85a686728742823082a99854405185a642968095925486725062605290a1a961a0615061904182a985a64296927686a56194 box36647_11_gram338_run16_eq (run_from_eq row36647Orientation.signs 8 9 0x85a686728742823082a99854405185a642968095925486725062605290a1a961a061 box36647_11_gram338_run24_eq (run_from_eq row36647Orientation.signs 8 1 0x85a686728742823082a99854405185a64296 box36647_11_gram338_run32_eq (box36647_11_gram338_run40_eq)))))

private def box36647_11_gram338_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram338_run40 0 0 4 5 (18469541836428) false).map Grid.toRows)
private def box36647_11_gram338_left : Option (Grid 11) := box36647_11_gram338_leftRows.map Grid.ofRows
private theorem box36647_11_gram338_left_eq : splitChild? row36647Orientation.signs box36647_11_gram338_run40 0 0 4 5 (18469541836428) false = box36647_11_gram338_left := by decide +kernel

private def box36647_11_gram338_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram338_run40 0 0 4 5 (18469541836428) true).map Grid.toRows)
private def box36647_11_gram338_right : Option (Grid 11) := box36647_11_gram338_rightRows.map Grid.ofRows
private theorem box36647_11_gram338_right_eq : splitChild? row36647Orientation.signs box36647_11_gram338_run40 0 0 4 5 (18469541836428) true = box36647_11_gram338_right := by decide +kernel

private def box36647_11_gram339_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram338_left.bind (run row36647Orientation.signs 8 0x80545042408140518541812082a981a9429621656194985492549154805450626052a961506185a621a64296426561949564865492549154815461544051))).map Grid.toRows)
private def box36647_11_gram339_run0 : Option (Grid 11) := box36647_11_gram339_run0Rows.map Grid.ofRows
private theorem box36647_11_gram339_run0_eq : (box36647_11_gram338_left.bind (run row36647Orientation.signs 8 0x80545042408140518541812082a981a9429621656194985492549154805450626052a961506185a621a64296426561949564865492549154815461544051)) = box36647_11_gram339_run0 := by decide +kernel

private def box36647_11_gram339_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram339_run0.bind (run row36647Orientation.signs 8 0x80545042408140518541812082a981a9429621656194985492549154805450626052a961506185a621a642964265))).map Grid.toRows)
private def box36647_11_gram339_run8 : Option (Grid 11) := box36647_11_gram339_run8Rows.map Grid.ofRows
private theorem box36647_11_gram339_run8_eq : (box36647_11_gram339_run0.bind (run row36647Orientation.signs 8 0x80545042408140518541812082a981a9429621656194985492549154805450626052a961506185a621a642964265)) = box36647_11_gram339_run8 := by decide +kernel

private def box36647_11_gram339_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram339_run8.bind (run row36647Orientation.signs 8 0x80545042408140518541812082a981a94296216561949854925491548054))).map Grid.toRows)
private def box36647_11_gram339_run16 : Option (Grid 11) := box36647_11_gram339_run16Rows.map Grid.ofRows
private theorem box36647_11_gram339_run16_eq : (box36647_11_gram339_run8.bind (run row36647Orientation.signs 8 0x80545042408140518541812082a981a94296216561949854925491548054)) = box36647_11_gram339_run16 := by decide +kernel

private def box36647_11_gram339_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram339_run16.bind (run row36647Orientation.signs 7 0x80545042408140518541812082a9))).map Grid.toRows)
private def box36647_11_gram339_run24 : Option (Grid 11) := box36647_11_gram339_run24Rows.map Grid.ofRows
private theorem box36647_11_gram339_run24_eq : (box36647_11_gram339_run16.bind (run row36647Orientation.signs 7 0x80545042408140518541812082a9)) = box36647_11_gram339_run24 := by decide +kernel

private theorem box36647_11_gram339_run : box36647_11_gram338_left.bind (run row36647Orientation.signs 31 0x80545042408140518541812082a981a9429621656194985492549154805450626052a961506185a621a64296426561949564865492549154815461544051) = box36647_11_gram339_run24 :=
  run_from_eq row36647Orientation.signs 8 23 0x80545042408140518541812082a981a9429621656194985492549154805450626052a961506185a621a64296426561949564865492549154815461544051 box36647_11_gram339_run0_eq (run_from_eq row36647Orientation.signs 8 15 0x80545042408140518541812082a981a9429621656194985492549154805450626052a961506185a621a642964265 box36647_11_gram339_run8_eq (run_from_eq row36647Orientation.signs 8 7 0x80545042408140518541812082a981a94296216561949854925491548054 box36647_11_gram339_run16_eq (box36647_11_gram339_run24_eq)))

def box36647_11_gram339 : Tree 11 := .close 31 0x80545042408140518541812082a981a9429621656194985492549154805450626052a961506185a621a64296426561949564865492549154815461544051
private theorem box36647_11_gram339_checked : box36647_11_gram339.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram338_left = true :=
  Tree.checkToFrom_close_eq box36647_11_gram339_run (by decide +kernel)

private def box36647_11_gram340_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram338_right.bind (run row36647Orientation.signs 8 0x5084504240814051812085a982a981a921a9429698549254805450626052a961506142964265619495649254915481546154))).map Grid.toRows)
private def box36647_11_gram340_run0 : Option (Grid 11) := box36647_11_gram340_run0Rows.map Grid.ofRows
private theorem box36647_11_gram340_run0_eq : (box36647_11_gram338_right.bind (run row36647Orientation.signs 8 0x5084504240814051812085a982a981a921a9429698549254805450626052a961506142964265619495649254915481546154)) = box36647_11_gram340_run0 := by decide +kernel

private def box36647_11_gram340_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram340_run0.bind (run row36647Orientation.signs 8 0x5084504240814051812085a982a981a921a9429698549254805450626052a9615061))).map Grid.toRows)
private def box36647_11_gram340_run8 : Option (Grid 11) := box36647_11_gram340_run8Rows.map Grid.ofRows
private theorem box36647_11_gram340_run8_eq : (box36647_11_gram340_run0.bind (run row36647Orientation.signs 8 0x5084504240814051812085a982a981a921a9429698549254805450626052a9615061)) = box36647_11_gram340_run8 := by decide +kernel

private def box36647_11_gram340_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram340_run8.bind (run row36647Orientation.signs 8 0x5084504240814051812085a982a981a921a9))).map Grid.toRows)
private def box36647_11_gram340_run16 : Option (Grid 11) := box36647_11_gram340_run16Rows.map Grid.ofRows
private theorem box36647_11_gram340_run16_eq : (box36647_11_gram340_run8.bind (run row36647Orientation.signs 8 0x5084504240814051812085a982a981a921a9)) = box36647_11_gram340_run16 := by decide +kernel

private def box36647_11_gram340_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram340_run16.bind (run row36647Orientation.signs 1 0x5084))).map Grid.toRows)
private def box36647_11_gram340_run24 : Option (Grid 11) := box36647_11_gram340_run24Rows.map Grid.ofRows
private theorem box36647_11_gram340_run24_eq : (box36647_11_gram340_run16.bind (run row36647Orientation.signs 1 0x5084)) = box36647_11_gram340_run24 := by decide +kernel

private theorem box36647_11_gram340_run : box36647_11_gram338_right.bind (run row36647Orientation.signs 25 0x5084504240814051812085a982a981a921a9429698549254805450626052a961506142964265619495649254915481546154) = box36647_11_gram340_run24 :=
  run_from_eq row36647Orientation.signs 8 17 0x5084504240814051812085a982a981a921a9429698549254805450626052a961506142964265619495649254915481546154 box36647_11_gram340_run0_eq (run_from_eq row36647Orientation.signs 8 9 0x5084504240814051812085a982a981a921a9429698549254805450626052a9615061 box36647_11_gram340_run8_eq (run_from_eq row36647Orientation.signs 8 1 0x5084504240814051812085a982a981a921a9 box36647_11_gram340_run16_eq (box36647_11_gram340_run24_eq)))

def box36647_11_gram340 : Tree 11 := .close 25 0x5084504240814051812085a982a981a921a9429698549254805450626052a961506142964265619495649254915481546154
private theorem box36647_11_gram340_checked : box36647_11_gram340.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram338_right = true :=
  Tree.checkToFrom_close_eq box36647_11_gram340_run (by decide +kernel)

def box36647_11_gram338 : Tree 11 := .split 41 0x85a686728742823082a99854405185a642968095925486725062605290a1a961a0615061904182a985a64296927686a56194a96498549254915485a6a4657465a26542659564615450627652a05260525061 4 5 (18469541836428) box36647_11_gram339 box36647_11_gram340
private theorem box36647_11_gram338_checked : box36647_11_gram338.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram334_right = true :=
  Tree.checkToFrom_split_eq box36647_11_gram338_run box36647_11_gram338_left_eq box36647_11_gram338_right_eq box36647_11_gram339_checked box36647_11_gram340_checked

def box36647_11_gram334 : Tree 11 := .split 6 0x6194915442a6a49686949564 5 6 (161947168607978) box36647_11_gram335 box36647_11_gram338
private theorem box36647_11_gram334_checked : box36647_11_gram334.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram333_left = true :=
  Tree.checkToFrom_split_eq box36647_11_gram334_run box36647_11_gram334_left_eq box36647_11_gram334_right_eq box36647_11_gram335_checked box36647_11_gram338_checked

private def box36647_11_gram341_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram333_right.bind (run row36647Orientation.signs 1 0x42a6))).map Grid.toRows)
private def box36647_11_gram341_run0 : Option (Grid 11) := box36647_11_gram341_run0Rows.map Grid.ofRows
private theorem box36647_11_gram341_run0_eq : (box36647_11_gram333_right.bind (run row36647Orientation.signs 1 0x42a6)) = box36647_11_gram341_run0 := by decide +kernel

private theorem box36647_11_gram341_run : box36647_11_gram333_right.bind (run row36647Orientation.signs 1 0x42a6) = box36647_11_gram341_run0 :=
  box36647_11_gram341_run0_eq

private def box36647_11_gram341_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram341_run0 0 0 5 6 (161947168607978) false).map Grid.toRows)
private def box36647_11_gram341_left : Option (Grid 11) := box36647_11_gram341_leftRows.map Grid.ofRows
private theorem box36647_11_gram341_left_eq : splitChild? row36647Orientation.signs box36647_11_gram341_run0 0 0 5 6 (161947168607978) false = box36647_11_gram341_left := by decide +kernel

private def box36647_11_gram341_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram341_run0 0 0 5 6 (161947168607978) true).map Grid.toRows)
private def box36647_11_gram341_right : Option (Grid 11) := box36647_11_gram341_rightRows.map Grid.ofRows
private theorem box36647_11_gram341_right_eq : splitChild? row36647Orientation.signs box36647_11_gram341_run0 0 0 5 6 (161947168607978) true = box36647_11_gram341_right := by decide +kernel

private def box36647_11_gram342_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram341_left.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a6865485a6865485a6865450626052506185a68654615285a6216586a46194915421a5a465a26542659564))).map Grid.toRows)
private def box36647_11_gram342_run0 : Option (Grid 11) := box36647_11_gram342_run0Rows.map Grid.ofRows
private theorem box36647_11_gram342_run0_eq : (box36647_11_gram341_left.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a6865485a6865485a6865450626052506185a68654615285a6216586a46194915421a5a465a26542659564)) = box36647_11_gram342_run0 := by decide +kernel

private def box36647_11_gram342_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram342_run0.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a6865485a6865485a6865450626052506185a68654615285a62165))).map Grid.toRows)
private def box36647_11_gram342_run8 : Option (Grid 11) := box36647_11_gram342_run8Rows.map Grid.ofRows
private theorem box36647_11_gram342_run8_eq : (box36647_11_gram342_run0.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a6865485a6865485a6865450626052506185a68654615285a62165)) = box36647_11_gram342_run8 := by decide +kernel

private def box36647_11_gram342_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram342_run8.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a6865485a6865485a68654))).map Grid.toRows)
private def box36647_11_gram342_run16 : Option (Grid 11) := box36647_11_gram342_run16Rows.map Grid.ofRows
private theorem box36647_11_gram342_run16_eq : (box36647_11_gram342_run8.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a6865485a6865485a68654)) = box36647_11_gram342_run16 := by decide +kernel

private def box36647_11_gram342_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram342_run16.bind (run row36647Orientation.signs 4 0x85a6865485a68654))).map Grid.toRows)
private def box36647_11_gram342_run24 : Option (Grid 11) := box36647_11_gram342_run24Rows.map Grid.ofRows
private theorem box36647_11_gram342_run24_eq : (box36647_11_gram342_run16.bind (run row36647Orientation.signs 4 0x85a6865485a68654)) = box36647_11_gram342_run24 := by decide +kernel

private theorem box36647_11_gram342_run : box36647_11_gram341_left.bind (run row36647Orientation.signs 28 0x85a6865485a6865485a6865485a6865485a6865485a6865450626052506185a68654615285a6216586a46194915421a5a465a26542659564) = box36647_11_gram342_run24 :=
  run_from_eq row36647Orientation.signs 8 20 0x85a6865485a6865485a6865485a6865485a6865485a6865450626052506185a68654615285a6216586a46194915421a5a465a26542659564 box36647_11_gram342_run0_eq (run_from_eq row36647Orientation.signs 8 12 0x85a6865485a6865485a6865485a6865485a6865485a6865450626052506185a68654615285a62165 box36647_11_gram342_run8_eq (run_from_eq row36647Orientation.signs 8 4 0x85a6865485a6865485a6865485a6865485a6865485a68654 box36647_11_gram342_run16_eq (box36647_11_gram342_run24_eq)))

private def box36647_11_gram342_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram342_run24 0 0 4 5 (18469541836428) false).map Grid.toRows)
private def box36647_11_gram342_left : Option (Grid 11) := box36647_11_gram342_leftRows.map Grid.ofRows
private theorem box36647_11_gram342_left_eq : splitChild? row36647Orientation.signs box36647_11_gram342_run24 0 0 4 5 (18469541836428) false = box36647_11_gram342_left := by decide +kernel

private def box36647_11_gram342_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram342_run24 0 0 4 5 (18469541836428) true).map Grid.toRows)
private def box36647_11_gram342_right : Option (Grid 11) := box36647_11_gram342_rightRows.map Grid.ofRows
private theorem box36647_11_gram342_right_eq : splitChild? row36647Orientation.signs box36647_11_gram342_run24 0 0 4 5 (18469541836428) true = box36647_11_gram342_right := by decide +kernel

private def box36647_11_gram343_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram342_left.bind (run row36647Orientation.signs 8 0x40a84085a0655084805450424081405150218120821085a681a64265a1652165806586548254815461545062605242515041))).map Grid.toRows)
private def box36647_11_gram343_run0 : Option (Grid 11) := box36647_11_gram343_run0Rows.map Grid.ofRows
private theorem box36647_11_gram343_run0_eq : (box36647_11_gram342_left.bind (run row36647Orientation.signs 8 0x40a84085a0655084805450424081405150218120821085a681a64265a1652165806586548254815461545062605242515041)) = box36647_11_gram343_run0 := by decide +kernel

private def box36647_11_gram343_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram343_run0.bind (run row36647Orientation.signs 8 0x40a84085a0655084805450424081405150218120821085a681a64265a16521658065))).map Grid.toRows)
private def box36647_11_gram343_run8 : Option (Grid 11) := box36647_11_gram343_run8Rows.map Grid.ofRows
private theorem box36647_11_gram343_run8_eq : (box36647_11_gram343_run0.bind (run row36647Orientation.signs 8 0x40a84085a0655084805450424081405150218120821085a681a64265a16521658065)) = box36647_11_gram343_run8 := by decide +kernel

private def box36647_11_gram343_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram343_run8.bind (run row36647Orientation.signs 8 0x40a84085a065508480545042408140515021))).map Grid.toRows)
private def box36647_11_gram343_run16 : Option (Grid 11) := box36647_11_gram343_run16Rows.map Grid.ofRows
private theorem box36647_11_gram343_run16_eq : (box36647_11_gram343_run8.bind (run row36647Orientation.signs 8 0x40a84085a065508480545042408140515021)) = box36647_11_gram343_run16 := by decide +kernel

private def box36647_11_gram343_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram343_run16.bind (run row36647Orientation.signs 1 0x40a8))).map Grid.toRows)
private def box36647_11_gram343_run24 : Option (Grid 11) := box36647_11_gram343_run24Rows.map Grid.ofRows
private theorem box36647_11_gram343_run24_eq : (box36647_11_gram343_run16.bind (run row36647Orientation.signs 1 0x40a8)) = box36647_11_gram343_run24 := by decide +kernel

private theorem box36647_11_gram343_run : box36647_11_gram342_left.bind (run row36647Orientation.signs 25 0x40a84085a0655084805450424081405150218120821085a681a64265a1652165806586548254815461545062605242515041) = box36647_11_gram343_run24 :=
  run_from_eq row36647Orientation.signs 8 17 0x40a84085a0655084805450424081405150218120821085a681a64265a1652165806586548254815461545062605242515041 box36647_11_gram343_run0_eq (run_from_eq row36647Orientation.signs 8 9 0x40a84085a0655084805450424081405150218120821085a681a64265a16521658065 box36647_11_gram343_run8_eq (run_from_eq row36647Orientation.signs 8 1 0x40a84085a065508480545042408140515021 box36647_11_gram343_run16_eq (box36647_11_gram343_run24_eq)))

def box36647_11_gram343 : Tree 11 := .close 25 0x40a84085a0655084805450424081405150218120821085a681a64265a1652165806586548254815461545062605242515041
private theorem box36647_11_gram343_checked : box36647_11_gram343.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram342_left = true :=
  Tree.checkToFrom_close_eq box36647_11_gram343_run (by decide +kernel)

private def box36647_11_gram344_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram342_right.bind (run row36647Orientation.signs 8 0x8041812040a882548054a452a0614051a021502181a64265a1658065615421544251))).map Grid.toRows)
private def box36647_11_gram344_run0 : Option (Grid 11) := box36647_11_gram344_run0Rows.map Grid.ofRows
private theorem box36647_11_gram344_run0_eq : (box36647_11_gram342_right.bind (run row36647Orientation.signs 8 0x8041812040a882548054a452a0614051a021502181a64265a1658065615421544251)) = box36647_11_gram344_run0 := by decide +kernel

private def box36647_11_gram344_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram344_run0.bind (run row36647Orientation.signs 8 0x8041812040a882548054a452a0614051a021))).map Grid.toRows)
private def box36647_11_gram344_run8 : Option (Grid 11) := box36647_11_gram344_run8Rows.map Grid.ofRows
private theorem box36647_11_gram344_run8_eq : (box36647_11_gram344_run0.bind (run row36647Orientation.signs 8 0x8041812040a882548054a452a0614051a021)) = box36647_11_gram344_run8 := by decide +kernel

private def box36647_11_gram344_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram344_run8.bind (run row36647Orientation.signs 1 0x8041))).map Grid.toRows)
private def box36647_11_gram344_run16 : Option (Grid 11) := box36647_11_gram344_run16Rows.map Grid.ofRows
private theorem box36647_11_gram344_run16_eq : (box36647_11_gram344_run8.bind (run row36647Orientation.signs 1 0x8041)) = box36647_11_gram344_run16 := by decide +kernel

private theorem box36647_11_gram344_run : box36647_11_gram342_right.bind (run row36647Orientation.signs 17 0x8041812040a882548054a452a0614051a021502181a64265a1658065615421544251) = box36647_11_gram344_run16 :=
  run_from_eq row36647Orientation.signs 8 9 0x8041812040a882548054a452a0614051a021502181a64265a1658065615421544251 box36647_11_gram344_run0_eq (run_from_eq row36647Orientation.signs 8 1 0x8041812040a882548054a452a0614051a021 box36647_11_gram344_run8_eq (box36647_11_gram344_run16_eq))

def box36647_11_gram344 : Tree 11 := .close 17 0x8041812040a882548054a452a0614051a021502181a64265a1658065615421544251
private theorem box36647_11_gram344_checked : box36647_11_gram344.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram342_right = true :=
  Tree.checkToFrom_close_eq box36647_11_gram344_run (by decide +kernel)

def box36647_11_gram342 : Tree 11 := .split 28 0x85a6865485a6865485a6865485a6865485a6865485a6865450626052506185a68654615285a6216586a46194915421a5a465a26542659564 4 5 (18469541836428) box36647_11_gram343 box36647_11_gram344
private theorem box36647_11_gram342_checked : box36647_11_gram342.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram341_left = true :=
  Tree.checkToFrom_split_eq box36647_11_gram342_run box36647_11_gram342_left_eq box36647_11_gram342_right_eq box36647_11_gram343_checked box36647_11_gram344_checked

private def box36647_11_gram345_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram341_right.bind (run row36647Orientation.signs 8 0x867285a982a921a676a56194a96498549154a75285a6a465a2659564))).map Grid.toRows)
private def box36647_11_gram345_run0 : Option (Grid 11) := box36647_11_gram345_run0Rows.map Grid.ofRows
private theorem box36647_11_gram345_run0_eq : (box36647_11_gram341_right.bind (run row36647Orientation.signs 8 0x867285a982a921a676a56194a96498549154a75285a6a465a2659564)) = box36647_11_gram345_run0 := by decide +kernel

private def box36647_11_gram345_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram345_run0.bind (run row36647Orientation.signs 6 0x867285a982a921a676a56194))).map Grid.toRows)
private def box36647_11_gram345_run8 : Option (Grid 11) := box36647_11_gram345_run8Rows.map Grid.ofRows
private theorem box36647_11_gram345_run8_eq : (box36647_11_gram345_run0.bind (run row36647Orientation.signs 6 0x867285a982a921a676a56194)) = box36647_11_gram345_run8 := by decide +kernel

private theorem box36647_11_gram345_run : box36647_11_gram341_right.bind (run row36647Orientation.signs 14 0x867285a982a921a676a56194a96498549154a75285a6a465a2659564) = box36647_11_gram345_run8 :=
  run_from_eq row36647Orientation.signs 8 6 0x867285a982a921a676a56194a96498549154a75285a6a465a2659564 box36647_11_gram345_run0_eq (box36647_11_gram345_run8_eq)

private def box36647_11_gram345_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram345_run8 0 0 4 5 (18469541836428) false).map Grid.toRows)
private def box36647_11_gram345_left : Option (Grid 11) := box36647_11_gram345_leftRows.map Grid.ofRows
private theorem box36647_11_gram345_left_eq : splitChild? row36647Orientation.signs box36647_11_gram345_run8 0 0 4 5 (18469541836428) false = box36647_11_gram345_left := by decide +kernel

private def box36647_11_gram345_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram345_run8 0 0 4 5 (18469541836428) true).map Grid.toRows)
private def box36647_11_gram345_right : Option (Grid 11) := box36647_11_gram345_rightRows.map Grid.ofRows
private theorem box36647_11_gram345_right_eq : splitChild? row36647Orientation.signs box36647_11_gram345_run8 0 0 4 5 (18469541836428) true = box36647_11_gram345_right := by decide +kernel

private def box36647_11_gram346_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram345_left.bind (run row36647Orientation.signs 8 0xa482823032a13160638431544382821082a99854805485a6865485a6865485a68654637250626052a961405181a985a680656194865491545062605243a885a6a465426595648654815461545062605242515041))).map Grid.toRows)
private def box36647_11_gram346_run0 : Option (Grid 11) := box36647_11_gram346_run0Rows.map Grid.ofRows
private theorem box36647_11_gram346_run0_eq : (box36647_11_gram345_left.bind (run row36647Orientation.signs 8 0xa482823032a13160638431544382821082a99854805485a6865485a6865485a68654637250626052a961405181a985a680656194865491545062605243a885a6a465426595648654815461545062605242515041)) = box36647_11_gram346_run0 := by decide +kernel

private def box36647_11_gram346_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram346_run0.bind (run row36647Orientation.signs 8 0xa482823032a13160638431544382821082a99854805485a6865485a6865485a68654637250626052a961405181a985a680656194865491545062605243a885a6a4654265))).map Grid.toRows)
private def box36647_11_gram346_run8 : Option (Grid 11) := box36647_11_gram346_run8Rows.map Grid.ofRows
private theorem box36647_11_gram346_run8_eq : (box36647_11_gram346_run0.bind (run row36647Orientation.signs 8 0xa482823032a13160638431544382821082a99854805485a6865485a6865485a68654637250626052a961405181a985a680656194865491545062605243a885a6a4654265)) = box36647_11_gram346_run8 := by decide +kernel

private def box36647_11_gram346_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram346_run8.bind (run row36647Orientation.signs 8 0xa482823032a13160638431544382821082a99854805485a6865485a6865485a68654637250626052a961405181a985a680656194))).map Grid.toRows)
private def box36647_11_gram346_run16 : Option (Grid 11) := box36647_11_gram346_run16Rows.map Grid.ofRows
private theorem box36647_11_gram346_run16_eq : (box36647_11_gram346_run8.bind (run row36647Orientation.signs 8 0xa482823032a13160638431544382821082a99854805485a6865485a6865485a68654637250626052a961405181a985a680656194)) = box36647_11_gram346_run16 := by decide +kernel

private def box36647_11_gram346_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram346_run16.bind (run row36647Orientation.signs 8 0xa482823032a13160638431544382821082a99854805485a6865485a6865485a686546372))).map Grid.toRows)
private def box36647_11_gram346_run24 : Option (Grid 11) := box36647_11_gram346_run24Rows.map Grid.ofRows
private theorem box36647_11_gram346_run24_eq : (box36647_11_gram346_run16.bind (run row36647Orientation.signs 8 0xa482823032a13160638431544382821082a99854805485a6865485a6865485a686546372)) = box36647_11_gram346_run24 := by decide +kernel

private def box36647_11_gram346_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram346_run24.bind (run row36647Orientation.signs 8 0xa482823032a13160638431544382821082a99854))).map Grid.toRows)
private def box36647_11_gram346_run32 : Option (Grid 11) := box36647_11_gram346_run32Rows.map Grid.ofRows
private theorem box36647_11_gram346_run32_eq : (box36647_11_gram346_run24.bind (run row36647Orientation.signs 8 0xa482823032a13160638431544382821082a99854)) = box36647_11_gram346_run32 := by decide +kernel

private def box36647_11_gram346_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram346_run32.bind (run row36647Orientation.signs 2 0xa4828230))).map Grid.toRows)
private def box36647_11_gram346_run40 : Option (Grid 11) := box36647_11_gram346_run40Rows.map Grid.ofRows
private theorem box36647_11_gram346_run40_eq : (box36647_11_gram346_run32.bind (run row36647Orientation.signs 2 0xa4828230)) = box36647_11_gram346_run40 := by decide +kernel

private theorem box36647_11_gram346_run : box36647_11_gram345_left.bind (run row36647Orientation.signs 42 0xa482823032a13160638431544382821082a99854805485a6865485a6865485a68654637250626052a961405181a985a680656194865491545062605243a885a6a465426595648654815461545062605242515041) = box36647_11_gram346_run40 :=
  run_from_eq row36647Orientation.signs 8 34 0xa482823032a13160638431544382821082a99854805485a6865485a6865485a68654637250626052a961405181a985a680656194865491545062605243a885a6a465426595648654815461545062605242515041 box36647_11_gram346_run0_eq (run_from_eq row36647Orientation.signs 8 26 0xa482823032a13160638431544382821082a99854805485a6865485a6865485a68654637250626052a961405181a985a680656194865491545062605243a885a6a4654265 box36647_11_gram346_run8_eq (run_from_eq row36647Orientation.signs 8 18 0xa482823032a13160638431544382821082a99854805485a6865485a6865485a68654637250626052a961405181a985a680656194 box36647_11_gram346_run16_eq (run_from_eq row36647Orientation.signs 8 10 0xa482823032a13160638431544382821082a99854805485a6865485a6865485a686546372 box36647_11_gram346_run24_eq (run_from_eq row36647Orientation.signs 8 2 0xa482823032a13160638431544382821082a99854 box36647_11_gram346_run32_eq (box36647_11_gram346_run40_eq)))))

def box36647_11_gram346 : Tree 11 := .close 42 0xa482823032a13160638431544382821082a99854805485a6865485a6865485a68654637250626052a961405181a985a680656194865491545062605243a885a6a465426595648654815461545062605242515041
private theorem box36647_11_gram346_checked : box36647_11_gram346.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram345_left = true :=
  Tree.checkToFrom_close_eq box36647_11_gram346_run (by decide +kernel)

private def box36647_11_gram347_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram345_right.bind (run row36647Orientation.signs 8 0x105450424081405150218120821082a9985421548054a961506140518041502185a981a94296a1659254915461542154a9614051426521656194956491548154615450624251))).map Grid.toRows)
private def box36647_11_gram347_run0 : Option (Grid 11) := box36647_11_gram347_run0Rows.map Grid.ofRows
private theorem box36647_11_gram347_run0_eq : (box36647_11_gram345_right.bind (run row36647Orientation.signs 8 0x105450424081405150218120821082a9985421548054a961506140518041502185a981a94296a1659254915461542154a9614051426521656194956491548154615450624251)) = box36647_11_gram347_run0 := by decide +kernel

private def box36647_11_gram347_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram347_run0.bind (run row36647Orientation.signs 8 0x105450424081405150218120821082a9985421548054a961506140518041502185a981a94296a1659254915461542154a96140514265))).map Grid.toRows)
private def box36647_11_gram347_run8 : Option (Grid 11) := box36647_11_gram347_run8Rows.map Grid.ofRows
private theorem box36647_11_gram347_run8_eq : (box36647_11_gram347_run0.bind (run row36647Orientation.signs 8 0x105450424081405150218120821082a9985421548054a961506140518041502185a981a94296a1659254915461542154a96140514265)) = box36647_11_gram347_run8 := by decide +kernel

private def box36647_11_gram347_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram347_run8.bind (run row36647Orientation.signs 8 0x105450424081405150218120821082a9985421548054a961506140518041502185a981a94296))).map Grid.toRows)
private def box36647_11_gram347_run16 : Option (Grid 11) := box36647_11_gram347_run16Rows.map Grid.ofRows
private theorem box36647_11_gram347_run16_eq : (box36647_11_gram347_run8.bind (run row36647Orientation.signs 8 0x105450424081405150218120821082a9985421548054a961506140518041502185a981a94296)) = box36647_11_gram347_run16 := by decide +kernel

private def box36647_11_gram347_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram347_run16.bind (run row36647Orientation.signs 8 0x105450424081405150218120821082a9985421548054))).map Grid.toRows)
private def box36647_11_gram347_run24 : Option (Grid 11) := box36647_11_gram347_run24Rows.map Grid.ofRows
private theorem box36647_11_gram347_run24_eq : (box36647_11_gram347_run16.bind (run row36647Orientation.signs 8 0x105450424081405150218120821082a9985421548054)) = box36647_11_gram347_run24 := by decide +kernel

private def box36647_11_gram347_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram347_run24.bind (run row36647Orientation.signs 3 0x105450424081))).map Grid.toRows)
private def box36647_11_gram347_run32 : Option (Grid 11) := box36647_11_gram347_run32Rows.map Grid.ofRows
private theorem box36647_11_gram347_run32_eq : (box36647_11_gram347_run24.bind (run row36647Orientation.signs 3 0x105450424081)) = box36647_11_gram347_run32 := by decide +kernel

private theorem box36647_11_gram347_run : box36647_11_gram345_right.bind (run row36647Orientation.signs 35 0x105450424081405150218120821082a9985421548054a961506140518041502185a981a94296a1659254915461542154a9614051426521656194956491548154615450624251) = box36647_11_gram347_run32 :=
  run_from_eq row36647Orientation.signs 8 27 0x105450424081405150218120821082a9985421548054a961506140518041502185a981a94296a1659254915461542154a9614051426521656194956491548154615450624251 box36647_11_gram347_run0_eq (run_from_eq row36647Orientation.signs 8 19 0x105450424081405150218120821082a9985421548054a961506140518041502185a981a94296a1659254915461542154a96140514265 box36647_11_gram347_run8_eq (run_from_eq row36647Orientation.signs 8 11 0x105450424081405150218120821082a9985421548054a961506140518041502185a981a94296 box36647_11_gram347_run16_eq (run_from_eq row36647Orientation.signs 8 3 0x105450424081405150218120821082a9985421548054 box36647_11_gram347_run24_eq (box36647_11_gram347_run32_eq))))

def box36647_11_gram347 : Tree 11 := .close 35 0x105450424081405150218120821082a9985421548054a961506140518041502185a981a94296a1659254915461542154a9614051426521656194956491548154615450624251
private theorem box36647_11_gram347_checked : box36647_11_gram347.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram345_right = true :=
  Tree.checkToFrom_close_eq box36647_11_gram347_run (by decide +kernel)

def box36647_11_gram345 : Tree 11 := .split 14 0x867285a982a921a676a56194a96498549154a75285a6a465a2659564 4 5 (18469541836428) box36647_11_gram346 box36647_11_gram347
private theorem box36647_11_gram345_checked : box36647_11_gram345.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram341_right = true :=
  Tree.checkToFrom_split_eq box36647_11_gram345_run box36647_11_gram345_left_eq box36647_11_gram345_right_eq box36647_11_gram346_checked box36647_11_gram347_checked

def box36647_11_gram341 : Tree 11 := .split 1 0x42a6 5 6 (161947168607978) box36647_11_gram342 box36647_11_gram345
private theorem box36647_11_gram341_checked : box36647_11_gram341.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram333_right = true :=
  Tree.checkToFrom_split_eq box36647_11_gram341_run box36647_11_gram341_left_eq box36647_11_gram341_right_eq box36647_11_gram342_checked box36647_11_gram345_checked

def box36647_11_gram333 : Tree 11 := .split 1 0xa052 4 6 (-186899799350857) box36647_11_gram334 box36647_11_gram341
private theorem box36647_11_gram333_checked : box36647_11_gram333.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram325_right = true :=
  Tree.checkToFrom_split_eq box36647_11_gram333_run box36647_11_gram333_left_eq box36647_11_gram333_right_eq box36647_11_gram334_checked box36647_11_gram341_checked

def box36647_11_gram325 : Tree 11 := .split 3 0x82a686949864 4 5 (12231384150709) box36647_11_gram326 box36647_11_gram333
theorem box36647_11_gram325_checked : box36647_11_gram325.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram324_left = true :=
  Tree.checkToFrom_split_eq box36647_11_gram325_run box36647_11_gram325_left_eq box36647_11_gram325_right_eq box36647_11_gram326_checked box36647_11_gram333_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
