module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box13.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box13.Bounds

/-! # Gram checks for row 36647 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box36647_13_gram387_run : box36647_13_gram386_left.bind (run row36647Orientation.signs 0 0x0) = box36647_13_gram386_left :=
  run_from_zero row36647Orientation.signs 0 box36647_13_gram386_left

private def box36647_13_gram387_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram386_left 0 0 5 6 (138346814106349) false).map Grid.toRows)
private def box36647_13_gram387_left : Option (Grid 11) := box36647_13_gram387_leftRows.map Grid.ofRows
private theorem box36647_13_gram387_left_eq : splitChild? row36647Orientation.signs box36647_13_gram386_left 0 0 5 6 (138346814106349) false = box36647_13_gram387_left := by decide +kernel

private def box36647_13_gram387_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram386_left 0 0 5 6 (138346814106349) true).map Grid.toRows)
private def box36647_13_gram387_right : Option (Grid 11) := box36647_13_gram387_rightRows.map Grid.ofRows
private theorem box36647_13_gram387_right_eq : splitChild? row36647Orientation.signs box36647_13_gram386_left 0 0 5 6 (138346814106349) true = box36647_13_gram387_right := by decide +kernel

private def box36647_13_gram388_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram387_left.bind (run row36647Orientation.signs 8 0xa052615250612165615221a661949154a2659564))).map Grid.toRows)
private def box36647_13_gram388_run0 : Option (Grid 11) := box36647_13_gram388_run0Rows.map Grid.ofRows
private theorem box36647_13_gram388_run0_eq : (box36647_13_gram387_left.bind (run row36647Orientation.signs 8 0xa052615250612165615221a661949154a2659564)) = box36647_13_gram388_run0 := by decide +kernel

private def box36647_13_gram388_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram388_run0.bind (run row36647Orientation.signs 2 0xa0526152))).map Grid.toRows)
private def box36647_13_gram388_run8 : Option (Grid 11) := box36647_13_gram388_run8Rows.map Grid.ofRows
private theorem box36647_13_gram388_run8_eq : (box36647_13_gram388_run0.bind (run row36647Orientation.signs 2 0xa0526152)) = box36647_13_gram388_run8 := by decide +kernel

private theorem box36647_13_gram388_run : box36647_13_gram387_left.bind (run row36647Orientation.signs 10 0xa052615250612165615221a661949154a2659564) = box36647_13_gram388_run8 :=
  run_from_eq row36647Orientation.signs 8 2 0xa052615250612165615221a661949154a2659564 box36647_13_gram388_run0_eq (box36647_13_gram388_run8_eq)

private def box36647_13_gram388_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram388_run8 0 0 4 6 (-187858038704700) false).map Grid.toRows)
private def box36647_13_gram388_left : Option (Grid 11) := box36647_13_gram388_leftRows.map Grid.ofRows
private theorem box36647_13_gram388_left_eq : splitChild? row36647Orientation.signs box36647_13_gram388_run8 0 0 4 6 (-187858038704700) false = box36647_13_gram388_left := by decide +kernel

private def box36647_13_gram388_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram388_run8 0 0 4 6 (-187858038704700) true).map Grid.toRows)
private def box36647_13_gram388_right : Option (Grid 11) := box36647_13_gram388_rightRows.map Grid.ofRows
private theorem box36647_13_gram388_right_eq : splitChild? row36647Orientation.signs box36647_13_gram388_run8 0 0 4 6 (-187858038704700) true = box36647_13_gram388_right := by decide +kernel

private def box36647_13_gram389_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram388_left.bind (run row36647Orientation.signs 8 0x85a681a6865485a6a1658654615485a686a46194a9649154a46586949564))).map Grid.toRows)
private def box36647_13_gram389_run0 : Option (Grid 11) := box36647_13_gram389_run0Rows.map Grid.ofRows
private theorem box36647_13_gram389_run0_eq : (box36647_13_gram388_left.bind (run row36647Orientation.signs 8 0x85a681a6865485a6a1658654615485a686a46194a9649154a46586949564)) = box36647_13_gram389_run0 := by decide +kernel

private def box36647_13_gram389_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram389_run0.bind (run row36647Orientation.signs 7 0x85a681a6865485a6a16586546154))).map Grid.toRows)
private def box36647_13_gram389_run8 : Option (Grid 11) := box36647_13_gram389_run8Rows.map Grid.ofRows
private theorem box36647_13_gram389_run8_eq : (box36647_13_gram389_run0.bind (run row36647Orientation.signs 7 0x85a681a6865485a6a16586546154)) = box36647_13_gram389_run8 := by decide +kernel

private theorem box36647_13_gram389_run : box36647_13_gram388_left.bind (run row36647Orientation.signs 15 0x85a681a6865485a6a1658654615485a686a46194a9649154a46586949564) = box36647_13_gram389_run8 :=
  run_from_eq row36647Orientation.signs 8 7 0x85a681a6865485a6a1658654615485a686a46194a9649154a46586949564 box36647_13_gram389_run0_eq (box36647_13_gram389_run8_eq)

private def box36647_13_gram389_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram389_run8 0 0 4 5 (33135461834857) false).map Grid.toRows)
private def box36647_13_gram389_left : Option (Grid 11) := box36647_13_gram389_leftRows.map Grid.ofRows
private theorem box36647_13_gram389_left_eq : splitChild? row36647Orientation.signs box36647_13_gram389_run8 0 0 4 5 (33135461834857) false = box36647_13_gram389_left := by decide +kernel

private def box36647_13_gram389_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram389_run8 0 0 4 5 (33135461834857) true).map Grid.toRows)
private def box36647_13_gram389_right : Option (Grid 11) := box36647_13_gram389_rightRows.map Grid.ofRows
private theorem box36647_13_gram389_right_eq : splitChild? row36647Orientation.signs box36647_13_gram389_run8 0 0 4 5 (33135461834857) true = box36647_13_gram389_right := by decide +kernel

private def box36647_13_gram390_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram389_left.bind (run row36647Orientation.signs 8 0x21a0a120a210a0989085a084985490a14081a961a0619041804185a68654915481542154605250614051502185a6a4654265a16521659564865461544251))).map Grid.toRows)
private def box36647_13_gram390_run0 : Option (Grid 11) := box36647_13_gram390_run0Rows.map Grid.ofRows
private theorem box36647_13_gram390_run0_eq : (box36647_13_gram389_left.bind (run row36647Orientation.signs 8 0x21a0a120a210a0989085a084985490a14081a961a0619041804185a68654915481542154605250614051502185a6a4654265a16521659564865461544251)) = box36647_13_gram390_run0 := by decide +kernel

private def box36647_13_gram390_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram390_run0.bind (run row36647Orientation.signs 8 0x21a0a120a210a0989085a084985490a14081a961a0619041804185a68654915481542154605250614051502185a6))).map Grid.toRows)
private def box36647_13_gram390_run8 : Option (Grid 11) := box36647_13_gram390_run8Rows.map Grid.ofRows
private theorem box36647_13_gram390_run8_eq : (box36647_13_gram390_run0.bind (run row36647Orientation.signs 8 0x21a0a120a210a0989085a084985490a14081a961a0619041804185a68654915481542154605250614051502185a6)) = box36647_13_gram390_run8 := by decide +kernel

private def box36647_13_gram390_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram390_run8.bind (run row36647Orientation.signs 8 0x21a0a120a210a0989085a084985490a14081a961a0619041804185a68654))).map Grid.toRows)
private def box36647_13_gram390_run16 : Option (Grid 11) := box36647_13_gram390_run16Rows.map Grid.ofRows
private theorem box36647_13_gram390_run16_eq : (box36647_13_gram390_run8.bind (run row36647Orientation.signs 8 0x21a0a120a210a0989085a084985490a14081a961a0619041804185a68654)) = box36647_13_gram390_run16 := by decide +kernel

private def box36647_13_gram390_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram390_run16.bind (run row36647Orientation.signs 7 0x21a0a120a210a0989085a0849854))).map Grid.toRows)
private def box36647_13_gram390_run24 : Option (Grid 11) := box36647_13_gram390_run24Rows.map Grid.ofRows
private theorem box36647_13_gram390_run24_eq : (box36647_13_gram390_run16.bind (run row36647Orientation.signs 7 0x21a0a120a210a0989085a0849854)) = box36647_13_gram390_run24 := by decide +kernel

private theorem box36647_13_gram390_run : box36647_13_gram389_left.bind (run row36647Orientation.signs 31 0x21a0a120a210a0989085a084985490a14081a961a0619041804185a68654915481542154605250614051502185a6a4654265a16521659564865461544251) = box36647_13_gram390_run24 :=
  run_from_eq row36647Orientation.signs 8 23 0x21a0a120a210a0989085a084985490a14081a961a0619041804185a68654915481542154605250614051502185a6a4654265a16521659564865461544251 box36647_13_gram390_run0_eq (run_from_eq row36647Orientation.signs 8 15 0x21a0a120a210a0989085a084985490a14081a961a0619041804185a68654915481542154605250614051502185a6 box36647_13_gram390_run8_eq (run_from_eq row36647Orientation.signs 8 7 0x21a0a120a210a0989085a084985490a14081a961a0619041804185a68654 box36647_13_gram390_run16_eq (box36647_13_gram390_run24_eq)))

def box36647_13_gram390 : Tree 11 := .close 31 0x21a0a120a210a0989085a084985490a14081a961a0619041804185a68654915481542154605250614051502185a6a4654265a16521659564865461544251
private theorem box36647_13_gram390_checked : box36647_13_gram390.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram389_left = true :=
  Tree.checkToFrom_close_eq box36647_13_gram390_run (by decide +kernel)

private def box36647_13_gram391_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram389_right.bind (run row36647Orientation.signs 8 0xa4828230325443a8539793544382a34282105397938243828041821082a9a961405180415021927698549154815421544051502143a885a682a6a465426521659564865461544251))).map Grid.toRows)
private def box36647_13_gram391_run0 : Option (Grid 11) := box36647_13_gram391_run0Rows.map Grid.ofRows
private theorem box36647_13_gram391_run0_eq : (box36647_13_gram389_right.bind (run row36647Orientation.signs 8 0xa4828230325443a8539793544382a34282105397938243828041821082a9a961405180415021927698549154815421544051502143a885a682a6a465426521659564865461544251)) = box36647_13_gram391_run0 := by decide +kernel

private def box36647_13_gram391_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram391_run0.bind (run row36647Orientation.signs 8 0xa4828230325443a8539793544382a34282105397938243828041821082a9a961405180415021927698549154815421544051502143a885a6))).map Grid.toRows)
private def box36647_13_gram391_run8 : Option (Grid 11) := box36647_13_gram391_run8Rows.map Grid.ofRows
private theorem box36647_13_gram391_run8_eq : (box36647_13_gram391_run0.bind (run row36647Orientation.signs 8 0xa4828230325443a8539793544382a34282105397938243828041821082a9a961405180415021927698549154815421544051502143a885a6)) = box36647_13_gram391_run8 := by decide +kernel

private def box36647_13_gram391_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram391_run8.bind (run row36647Orientation.signs 8 0xa4828230325443a8539793544382a34282105397938243828041821082a9a9614051804150219276))).map Grid.toRows)
private def box36647_13_gram391_run16 : Option (Grid 11) := box36647_13_gram391_run16Rows.map Grid.ofRows
private theorem box36647_13_gram391_run16_eq : (box36647_13_gram391_run8.bind (run row36647Orientation.signs 8 0xa4828230325443a8539793544382a34282105397938243828041821082a9a9614051804150219276)) = box36647_13_gram391_run16 := by decide +kernel

private def box36647_13_gram391_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram391_run16.bind (run row36647Orientation.signs 8 0xa4828230325443a8539793544382a3428210539793824382))).map Grid.toRows)
private def box36647_13_gram391_run24 : Option (Grid 11) := box36647_13_gram391_run24Rows.map Grid.ofRows
private theorem box36647_13_gram391_run24_eq : (box36647_13_gram391_run16.bind (run row36647Orientation.signs 8 0xa4828230325443a8539793544382a3428210539793824382)) = box36647_13_gram391_run24 := by decide +kernel

private def box36647_13_gram391_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram391_run24.bind (run row36647Orientation.signs 4 0xa4828230325443a8))).map Grid.toRows)
private def box36647_13_gram391_run32 : Option (Grid 11) := box36647_13_gram391_run32Rows.map Grid.ofRows
private theorem box36647_13_gram391_run32_eq : (box36647_13_gram391_run24.bind (run row36647Orientation.signs 4 0xa4828230325443a8)) = box36647_13_gram391_run32 := by decide +kernel

private theorem box36647_13_gram391_run : box36647_13_gram389_right.bind (run row36647Orientation.signs 36 0xa4828230325443a8539793544382a34282105397938243828041821082a9a961405180415021927698549154815421544051502143a885a682a6a465426521659564865461544251) = box36647_13_gram391_run32 :=
  run_from_eq row36647Orientation.signs 8 28 0xa4828230325443a8539793544382a34282105397938243828041821082a9a961405180415021927698549154815421544051502143a885a682a6a465426521659564865461544251 box36647_13_gram391_run0_eq (run_from_eq row36647Orientation.signs 8 20 0xa4828230325443a8539793544382a34282105397938243828041821082a9a961405180415021927698549154815421544051502143a885a6 box36647_13_gram391_run8_eq (run_from_eq row36647Orientation.signs 8 12 0xa4828230325443a8539793544382a34282105397938243828041821082a9a9614051804150219276 box36647_13_gram391_run16_eq (run_from_eq row36647Orientation.signs 8 4 0xa4828230325443a8539793544382a3428210539793824382 box36647_13_gram391_run24_eq (box36647_13_gram391_run32_eq))))

def box36647_13_gram391 : Tree 11 := .close 36 0xa4828230325443a8539793544382a34282105397938243828041821082a9a961405180415021927698549154815421544051502143a885a682a6a465426521659564865461544251
private theorem box36647_13_gram391_checked : box36647_13_gram391.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram389_right = true :=
  Tree.checkToFrom_close_eq box36647_13_gram391_run (by decide +kernel)

def box36647_13_gram389 : Tree 11 := .split 15 0x85a681a6865485a6a1658654615485a686a46194a9649154a46586949564 4 5 (33135461834857) box36647_13_gram390 box36647_13_gram391
private theorem box36647_13_gram389_checked : box36647_13_gram389.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram388_left = true :=
  Tree.checkToFrom_split_eq box36647_13_gram389_run box36647_13_gram389_left_eq box36647_13_gram389_right_eq box36647_13_gram390_checked box36647_13_gram391_checked

private def box36647_13_gram392_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram388_right.bind (run row36647Orientation.signs 8 0x85a686546052506185a681a686546052506185a686546052502185a682a6a165216586a46154a46561949564))).map Grid.toRows)
private def box36647_13_gram392_run0 : Option (Grid 11) := box36647_13_gram392_run0Rows.map Grid.ofRows
private theorem box36647_13_gram392_run0_eq : (box36647_13_gram388_right.bind (run row36647Orientation.signs 8 0x85a686546052506185a681a686546052506185a686546052502185a682a6a165216586a46154a46561949564)) = box36647_13_gram392_run0 := by decide +kernel

private def box36647_13_gram392_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram392_run0.bind (run row36647Orientation.signs 8 0x85a686546052506185a681a686546052506185a686546052502185a6))).map Grid.toRows)
private def box36647_13_gram392_run8 : Option (Grid 11) := box36647_13_gram392_run8Rows.map Grid.ofRows
private theorem box36647_13_gram392_run8_eq : (box36647_13_gram392_run0.bind (run row36647Orientation.signs 8 0x85a686546052506185a681a686546052506185a686546052502185a6)) = box36647_13_gram392_run8 := by decide +kernel

private def box36647_13_gram392_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram392_run8.bind (run row36647Orientation.signs 6 0x85a686546052506185a681a6))).map Grid.toRows)
private def box36647_13_gram392_run16 : Option (Grid 11) := box36647_13_gram392_run16Rows.map Grid.ofRows
private theorem box36647_13_gram392_run16_eq : (box36647_13_gram392_run8.bind (run row36647Orientation.signs 6 0x85a686546052506185a681a6)) = box36647_13_gram392_run16 := by decide +kernel

private theorem box36647_13_gram392_run : box36647_13_gram388_right.bind (run row36647Orientation.signs 22 0x85a686546052506185a681a686546052506185a686546052502185a682a6a165216586a46154a46561949564) = box36647_13_gram392_run16 :=
  run_from_eq row36647Orientation.signs 8 14 0x85a686546052506185a681a686546052506185a686546052502185a682a6a165216586a46154a46561949564 box36647_13_gram392_run0_eq (run_from_eq row36647Orientation.signs 8 6 0x85a686546052506185a681a686546052506185a686546052502185a6 box36647_13_gram392_run8_eq (box36647_13_gram392_run16_eq))

private def box36647_13_gram392_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram392_run16 0 0 4 5 (33135461834857) false).map Grid.toRows)
private def box36647_13_gram392_left : Option (Grid 11) := box36647_13_gram392_leftRows.map Grid.ofRows
private theorem box36647_13_gram392_left_eq : splitChild? row36647Orientation.signs box36647_13_gram392_run16 0 0 4 5 (33135461834857) false = box36647_13_gram392_left := by decide +kernel

private def box36647_13_gram392_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram392_run16 0 0 4 5 (33135461834857) true).map Grid.toRows)
private def box36647_13_gram392_right : Option (Grid 11) := box36647_13_gram392_rightRows.map Grid.ofRows
private theorem box36647_13_gram392_right_eq : splitChild? row36647Orientation.signs box36647_13_gram392_run16 0 0 4 5 (33135461834857) true = box36647_13_gram392_right := by decide +kernel

private def box36647_13_gram393_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram392_left.bind (run row36647Orientation.signs 8 0x8073874270618041821040a87654725481547154a4526052a06150614051804185a681a674954265a1659564865481546154506142514051))).map Grid.toRows)
private def box36647_13_gram393_run0 : Option (Grid 11) := box36647_13_gram393_run0Rows.map Grid.ofRows
private theorem box36647_13_gram393_run0_eq : (box36647_13_gram392_left.bind (run row36647Orientation.signs 8 0x8073874270618041821040a87654725481547154a4526052a06150614051804185a681a674954265a1659564865481546154506142514051)) = box36647_13_gram393_run0 := by decide +kernel

private def box36647_13_gram393_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram393_run0.bind (run row36647Orientation.signs 8 0x8073874270618041821040a87654725481547154a4526052a06150614051804185a681a674954265))).map Grid.toRows)
private def box36647_13_gram393_run8 : Option (Grid 11) := box36647_13_gram393_run8Rows.map Grid.ofRows
private theorem box36647_13_gram393_run8_eq : (box36647_13_gram393_run0.bind (run row36647Orientation.signs 8 0x8073874270618041821040a87654725481547154a4526052a06150614051804185a681a674954265)) = box36647_13_gram393_run8 := by decide +kernel

private def box36647_13_gram393_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram393_run8.bind (run row36647Orientation.signs 8 0x8073874270618041821040a87654725481547154a4526052))).map Grid.toRows)
private def box36647_13_gram393_run16 : Option (Grid 11) := box36647_13_gram393_run16Rows.map Grid.ofRows
private theorem box36647_13_gram393_run16_eq : (box36647_13_gram393_run8.bind (run row36647Orientation.signs 8 0x8073874270618041821040a87654725481547154a4526052)) = box36647_13_gram393_run16 := by decide +kernel

private def box36647_13_gram393_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram393_run16.bind (run row36647Orientation.signs 4 0x8073874270618041))).map Grid.toRows)
private def box36647_13_gram393_run24 : Option (Grid 11) := box36647_13_gram393_run24Rows.map Grid.ofRows
private theorem box36647_13_gram393_run24_eq : (box36647_13_gram393_run16.bind (run row36647Orientation.signs 4 0x8073874270618041)) = box36647_13_gram393_run24 := by decide +kernel

private theorem box36647_13_gram393_run : box36647_13_gram392_left.bind (run row36647Orientation.signs 28 0x8073874270618041821040a87654725481547154a4526052a06150614051804185a681a674954265a1659564865481546154506142514051) = box36647_13_gram393_run24 :=
  run_from_eq row36647Orientation.signs 8 20 0x8073874270618041821040a87654725481547154a4526052a06150614051804185a681a674954265a1659564865481546154506142514051 box36647_13_gram393_run0_eq (run_from_eq row36647Orientation.signs 8 12 0x8073874270618041821040a87654725481547154a4526052a06150614051804185a681a674954265 box36647_13_gram393_run8_eq (run_from_eq row36647Orientation.signs 8 4 0x8073874270618041821040a87654725481547154a4526052 box36647_13_gram393_run16_eq (box36647_13_gram393_run24_eq)))

def box36647_13_gram393 : Tree 11 := .close 28 0x8073874270618041821040a87654725481547154a4526052a06150614051804185a681a674954265a1659564865481546154506142514051
private theorem box36647_13_gram393_checked : box36647_13_gram393.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram392_left = true :=
  Tree.checkToFrom_close_eq box36647_13_gram393_run (by decide +kernel)

private def box36647_13_gram394_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram392_right.bind (run row36647Orientation.signs 8 0x914090a840a89854a452a961a061904180414265a16595649154815461546052506142514051))).map Grid.toRows)
private def box36647_13_gram394_run0 : Option (Grid 11) := box36647_13_gram394_run0Rows.map Grid.ofRows
private theorem box36647_13_gram394_run0_eq : (box36647_13_gram392_right.bind (run row36647Orientation.signs 8 0x914090a840a89854a452a961a061904180414265a16595649154815461546052506142514051)) = box36647_13_gram394_run0 := by decide +kernel

private def box36647_13_gram394_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram394_run0.bind (run row36647Orientation.signs 8 0x914090a840a89854a452a961a061904180414265a165))).map Grid.toRows)
private def box36647_13_gram394_run8 : Option (Grid 11) := box36647_13_gram394_run8Rows.map Grid.ofRows
private theorem box36647_13_gram394_run8_eq : (box36647_13_gram394_run0.bind (run row36647Orientation.signs 8 0x914090a840a89854a452a961a061904180414265a165)) = box36647_13_gram394_run8 := by decide +kernel

private def box36647_13_gram394_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram394_run8.bind (run row36647Orientation.signs 3 0x914090a840a8))).map Grid.toRows)
private def box36647_13_gram394_run16 : Option (Grid 11) := box36647_13_gram394_run16Rows.map Grid.ofRows
private theorem box36647_13_gram394_run16_eq : (box36647_13_gram394_run8.bind (run row36647Orientation.signs 3 0x914090a840a8)) = box36647_13_gram394_run16 := by decide +kernel

private theorem box36647_13_gram394_run : box36647_13_gram392_right.bind (run row36647Orientation.signs 19 0x914090a840a89854a452a961a061904180414265a16595649154815461546052506142514051) = box36647_13_gram394_run16 :=
  run_from_eq row36647Orientation.signs 8 11 0x914090a840a89854a452a961a061904180414265a16595649154815461546052506142514051 box36647_13_gram394_run0_eq (run_from_eq row36647Orientation.signs 8 3 0x914090a840a89854a452a961a061904180414265a165 box36647_13_gram394_run8_eq (box36647_13_gram394_run16_eq))

def box36647_13_gram394 : Tree 11 := .close 19 0x914090a840a89854a452a961a061904180414265a16595649154815461546052506142514051
private theorem box36647_13_gram394_checked : box36647_13_gram394.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram392_right = true :=
  Tree.checkToFrom_close_eq box36647_13_gram394_run (by decide +kernel)

def box36647_13_gram392 : Tree 11 := .split 22 0x85a686546052506185a681a686546052506185a686546052502185a682a6a165216586a46154a46561949564 4 5 (33135461834857) box36647_13_gram393 box36647_13_gram394
private theorem box36647_13_gram392_checked : box36647_13_gram392.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram388_right = true :=
  Tree.checkToFrom_split_eq box36647_13_gram392_run box36647_13_gram392_left_eq box36647_13_gram392_right_eq box36647_13_gram393_checked box36647_13_gram394_checked

def box36647_13_gram388 : Tree 11 := .split 10 0xa052615250612165615221a661949154a2659564 4 6 (-187858038704700) box36647_13_gram389 box36647_13_gram392
private theorem box36647_13_gram388_checked : box36647_13_gram388.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram387_left = true :=
  Tree.checkToFrom_split_eq box36647_13_gram388_run box36647_13_gram388_left_eq box36647_13_gram388_right_eq box36647_13_gram389_checked box36647_13_gram392_checked

private def box36647_13_gram395_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram387_right.bind (run row36647Orientation.signs 6 0x9154405182a642a6a2659564))).map Grid.toRows)
private def box36647_13_gram395_run0 : Option (Grid 11) := box36647_13_gram395_run0Rows.map Grid.ofRows
private theorem box36647_13_gram395_run0_eq : (box36647_13_gram387_right.bind (run row36647Orientation.signs 6 0x9154405182a642a6a2659564)) = box36647_13_gram395_run0 := by decide +kernel

private theorem box36647_13_gram395_run : box36647_13_gram387_right.bind (run row36647Orientation.signs 6 0x9154405182a642a6a2659564) = box36647_13_gram395_run0 :=
  box36647_13_gram395_run0_eq

private def box36647_13_gram395_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram395_run0 0 0 4 6 (-187858038704700) false).map Grid.toRows)
private def box36647_13_gram395_left : Option (Grid 11) := box36647_13_gram395_leftRows.map Grid.ofRows
private theorem box36647_13_gram395_left_eq : splitChild? row36647Orientation.signs box36647_13_gram395_run0 0 0 4 6 (-187858038704700) false = box36647_13_gram395_left := by decide +kernel

private def box36647_13_gram395_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram395_run0 0 0 4 6 (-187858038704700) true).map Grid.toRows)
private def box36647_13_gram395_right : Option (Grid 11) := box36647_13_gram395_rightRows.map Grid.ofRows
private theorem box36647_13_gram395_right_eq : splitChild? row36647Orientation.signs box36647_13_gram395_run0 0 0 4 6 (-187858038704700) true = box36647_13_gram395_right := by decide +kernel

private def box36647_13_gram396_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram395_left.bind (run row36647Orientation.signs 8 0x21542165a05250614251904121a6619491544265869495646354))).map Grid.toRows)
private def box36647_13_gram396_run0 : Option (Grid 11) := box36647_13_gram396_run0Rows.map Grid.ofRows
private theorem box36647_13_gram396_run0_eq : (box36647_13_gram395_left.bind (run row36647Orientation.signs 8 0x21542165a05250614251904121a6619491544265869495646354)) = box36647_13_gram396_run0 := by decide +kernel

private def box36647_13_gram396_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram396_run0.bind (run row36647Orientation.signs 5 0x21542165a05250614251))).map Grid.toRows)
private def box36647_13_gram396_run8 : Option (Grid 11) := box36647_13_gram396_run8Rows.map Grid.ofRows
private theorem box36647_13_gram396_run8_eq : (box36647_13_gram396_run0.bind (run row36647Orientation.signs 5 0x21542165a05250614251)) = box36647_13_gram396_run8 := by decide +kernel

private theorem box36647_13_gram396_run : box36647_13_gram395_left.bind (run row36647Orientation.signs 13 0x21542165a05250614251904121a6619491544265869495646354) = box36647_13_gram396_run8 :=
  run_from_eq row36647Orientation.signs 8 5 0x21542165a05250614251904121a6619491544265869495646354 box36647_13_gram396_run0_eq (box36647_13_gram396_run8_eq)

private def box36647_13_gram396_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram396_run8 0 0 5 6 (144535717181143) false).map Grid.toRows)
private def box36647_13_gram396_left : Option (Grid 11) := box36647_13_gram396_leftRows.map Grid.ofRows
private theorem box36647_13_gram396_left_eq : splitChild? row36647Orientation.signs box36647_13_gram396_run8 0 0 5 6 (144535717181143) false = box36647_13_gram396_left := by decide +kernel

private def box36647_13_gram396_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram396_run8 0 0 5 6 (144535717181143) true).map Grid.toRows)
private def box36647_13_gram396_right : Option (Grid 11) := box36647_13_gram396_rightRows.map Grid.ofRows
private theorem box36647_13_gram396_right_eq : splitChild? row36647Orientation.signs box36647_13_gram396_run8 0 0 5 6 (144535717181143) true = box36647_13_gram396_right := by decide +kernel

private def box36647_13_gram397_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram396_left.bind (run row36647Orientation.signs 8 0x50415021402121a0a120a083a342a0614051804143a8a34243a86052a3615061405150213270312081a6a465a2654265a16521656154706261526052))).map Grid.toRows)
private def box36647_13_gram397_run0 : Option (Grid 11) := box36647_13_gram397_run0Rows.map Grid.ofRows
private theorem box36647_13_gram397_run0_eq : (box36647_13_gram396_left.bind (run row36647Orientation.signs 8 0x50415021402121a0a120a083a342a0614051804143a8a34243a86052a3615061405150213270312081a6a465a2654265a16521656154706261526052)) = box36647_13_gram397_run0 := by decide +kernel

private def box36647_13_gram397_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram397_run0.bind (run row36647Orientation.signs 8 0x50415021402121a0a120a083a342a0614051804143a8a34243a86052a3615061405150213270312081a6a465))).map Grid.toRows)
private def box36647_13_gram397_run8 : Option (Grid 11) := box36647_13_gram397_run8Rows.map Grid.ofRows
private theorem box36647_13_gram397_run8_eq : (box36647_13_gram397_run0.bind (run row36647Orientation.signs 8 0x50415021402121a0a120a083a342a0614051804143a8a34243a86052a3615061405150213270312081a6a465)) = box36647_13_gram397_run8 := by decide +kernel

private def box36647_13_gram397_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram397_run8.bind (run row36647Orientation.signs 8 0x50415021402121a0a120a083a342a0614051804143a8a34243a86052))).map Grid.toRows)
private def box36647_13_gram397_run16 : Option (Grid 11) := box36647_13_gram397_run16Rows.map Grid.ofRows
private theorem box36647_13_gram397_run16_eq : (box36647_13_gram397_run8.bind (run row36647Orientation.signs 8 0x50415021402121a0a120a083a342a0614051804143a8a34243a86052)) = box36647_13_gram397_run16 := by decide +kernel

private def box36647_13_gram397_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram397_run16.bind (run row36647Orientation.signs 6 0x50415021402121a0a120a083))).map Grid.toRows)
private def box36647_13_gram397_run24 : Option (Grid 11) := box36647_13_gram397_run24Rows.map Grid.ofRows
private theorem box36647_13_gram397_run24_eq : (box36647_13_gram397_run16.bind (run row36647Orientation.signs 6 0x50415021402121a0a120a083)) = box36647_13_gram397_run24 := by decide +kernel

private theorem box36647_13_gram397_run : box36647_13_gram396_left.bind (run row36647Orientation.signs 30 0x50415021402121a0a120a083a342a0614051804143a8a34243a86052a3615061405150213270312081a6a465a2654265a16521656154706261526052) = box36647_13_gram397_run24 :=
  run_from_eq row36647Orientation.signs 8 22 0x50415021402121a0a120a083a342a0614051804143a8a34243a86052a3615061405150213270312081a6a465a2654265a16521656154706261526052 box36647_13_gram397_run0_eq (run_from_eq row36647Orientation.signs 8 14 0x50415021402121a0a120a083a342a0614051804143a8a34243a86052a3615061405150213270312081a6a465 box36647_13_gram397_run8_eq (run_from_eq row36647Orientation.signs 8 6 0x50415021402121a0a120a083a342a0614051804143a8a34243a86052 box36647_13_gram397_run16_eq (box36647_13_gram397_run24_eq)))

def box36647_13_gram397 : Tree 11 := .close 30 0x50415021402121a0a120a083a342a0614051804143a8a34243a86052a3615061405150213270312081a6a465a2654265a16521656154706261526052
private theorem box36647_13_gram397_checked : box36647_13_gram397.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram396_left = true :=
  Tree.checkToFrom_close_eq box36647_13_gram397_run (by decide +kernel)

private def box36647_13_gram398_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram396_right.bind (run row36647Orientation.signs 8 0xa140a420a12040a8a083a3424081a0618041812082a980a943a890a898549054a0836052a34290a1a961a061506140518041327085a943a8a16598548154706261526052a961a361506185a681a6a1652165615486726152605240515021312082a9927676a5a9649854925491542154506185a6a465a2654265956463546152))).map Grid.toRows)
private def box36647_13_gram398_run0 : Option (Grid 11) := box36647_13_gram398_run0Rows.map Grid.ofRows
private theorem box36647_13_gram398_run0_eq : (box36647_13_gram396_right.bind (run row36647Orientation.signs 8 0xa140a420a12040a8a083a3424081a0618041812082a980a943a890a898549054a0836052a34290a1a961a061506140518041327085a943a8a16598548154706261526052a961a361506185a681a6a1652165615486726152605240515021312082a9927676a5a9649854925491542154506185a6a465a2654265956463546152)) = box36647_13_gram398_run0 := by decide +kernel

private def box36647_13_gram398_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram398_run0.bind (run row36647Orientation.signs 8 0xa140a420a12040a8a083a3424081a0618041812082a980a943a890a898549054a0836052a34290a1a961a061506140518041327085a943a8a16598548154706261526052a961a361506185a681a6a1652165615486726152605240515021312082a9927676a5a9649854925491542154))).map Grid.toRows)
private def box36647_13_gram398_run8 : Option (Grid 11) := box36647_13_gram398_run8Rows.map Grid.ofRows
private theorem box36647_13_gram398_run8_eq : (box36647_13_gram398_run0.bind (run row36647Orientation.signs 8 0xa140a420a12040a8a083a3424081a0618041812082a980a943a890a898549054a0836052a34290a1a961a061506140518041327085a943a8a16598548154706261526052a961a361506185a681a6a1652165615486726152605240515021312082a9927676a5a9649854925491542154)) = box36647_13_gram398_run8 := by decide +kernel

private def box36647_13_gram398_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram398_run8.bind (run row36647Orientation.signs 8 0xa140a420a12040a8a083a3424081a0618041812082a980a943a890a898549054a0836052a34290a1a961a061506140518041327085a943a8a16598548154706261526052a961a361506185a681a6a16521656154867261526052405150213120))).map Grid.toRows)
private def box36647_13_gram398_run16 : Option (Grid 11) := box36647_13_gram398_run16Rows.map Grid.ofRows
private theorem box36647_13_gram398_run16_eq : (box36647_13_gram398_run8.bind (run row36647Orientation.signs 8 0xa140a420a12040a8a083a3424081a0618041812082a980a943a890a898549054a0836052a34290a1a961a061506140518041327085a943a8a16598548154706261526052a961a361506185a681a6a16521656154867261526052405150213120)) = box36647_13_gram398_run16 := by decide +kernel

private def box36647_13_gram398_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram398_run16.bind (run row36647Orientation.signs 8 0xa140a420a12040a8a083a3424081a0618041812082a980a943a890a898549054a0836052a34290a1a961a061506140518041327085a943a8a16598548154706261526052a961a361506185a681a6a165))).map Grid.toRows)
private def box36647_13_gram398_run24 : Option (Grid 11) := box36647_13_gram398_run24Rows.map Grid.ofRows
private theorem box36647_13_gram398_run24_eq : (box36647_13_gram398_run16.bind (run row36647Orientation.signs 8 0xa140a420a12040a8a083a3424081a0618041812082a980a943a890a898549054a0836052a34290a1a961a061506140518041327085a943a8a16598548154706261526052a961a361506185a681a6a165)) = box36647_13_gram398_run24 := by decide +kernel

private def box36647_13_gram398_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram398_run24.bind (run row36647Orientation.signs 8 0xa140a420a12040a8a083a3424081a0618041812082a980a943a890a898549054a0836052a34290a1a961a061506140518041327085a943a8a165985481547062))).map Grid.toRows)
private def box36647_13_gram398_run32 : Option (Grid 11) := box36647_13_gram398_run32Rows.map Grid.ofRows
private theorem box36647_13_gram398_run32_eq : (box36647_13_gram398_run24.bind (run row36647Orientation.signs 8 0xa140a420a12040a8a083a3424081a0618041812082a980a943a890a898549054a0836052a34290a1a961a061506140518041327085a943a8a165985481547062)) = box36647_13_gram398_run32 := by decide +kernel

private def box36647_13_gram398_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram398_run32.bind (run row36647Orientation.signs 8 0xa140a420a12040a8a083a3424081a0618041812082a980a943a890a898549054a0836052a34290a1a961a06150614051))).map Grid.toRows)
private def box36647_13_gram398_run40 : Option (Grid 11) := box36647_13_gram398_run40Rows.map Grid.ofRows
private theorem box36647_13_gram398_run40_eq : (box36647_13_gram398_run32.bind (run row36647Orientation.signs 8 0xa140a420a12040a8a083a3424081a0618041812082a980a943a890a898549054a0836052a34290a1a961a06150614051)) = box36647_13_gram398_run40 := by decide +kernel

private def box36647_13_gram398_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram398_run40.bind (run row36647Orientation.signs 8 0xa140a420a12040a8a083a3424081a0618041812082a980a943a890a898549054))).map Grid.toRows)
private def box36647_13_gram398_run48 : Option (Grid 11) := box36647_13_gram398_run48Rows.map Grid.ofRows
private theorem box36647_13_gram398_run48_eq : (box36647_13_gram398_run40.bind (run row36647Orientation.signs 8 0xa140a420a12040a8a083a3424081a0618041812082a980a943a890a898549054)) = box36647_13_gram398_run48 := by decide +kernel

private def box36647_13_gram398_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram398_run48.bind (run row36647Orientation.signs 8 0xa140a420a12040a8a083a3424081a061))).map Grid.toRows)
private def box36647_13_gram398_run56 : Option (Grid 11) := box36647_13_gram398_run56Rows.map Grid.ofRows
private theorem box36647_13_gram398_run56_eq : (box36647_13_gram398_run48.bind (run row36647Orientation.signs 8 0xa140a420a12040a8a083a3424081a061)) = box36647_13_gram398_run56 := by decide +kernel

private theorem box36647_13_gram398_run : box36647_13_gram396_right.bind (run row36647Orientation.signs 64 0xa140a420a12040a8a083a3424081a0618041812082a980a943a890a898549054a0836052a34290a1a961a061506140518041327085a943a8a16598548154706261526052a961a361506185a681a6a1652165615486726152605240515021312082a9927676a5a9649854925491542154506185a6a465a2654265956463546152) = box36647_13_gram398_run56 :=
  run_from_eq row36647Orientation.signs 8 56 0xa140a420a12040a8a083a3424081a0618041812082a980a943a890a898549054a0836052a34290a1a961a061506140518041327085a943a8a16598548154706261526052a961a361506185a681a6a1652165615486726152605240515021312082a9927676a5a9649854925491542154506185a6a465a2654265956463546152 box36647_13_gram398_run0_eq (run_from_eq row36647Orientation.signs 8 48 0xa140a420a12040a8a083a3424081a0618041812082a980a943a890a898549054a0836052a34290a1a961a061506140518041327085a943a8a16598548154706261526052a961a361506185a681a6a1652165615486726152605240515021312082a9927676a5a9649854925491542154 box36647_13_gram398_run8_eq (run_from_eq row36647Orientation.signs 8 40 0xa140a420a12040a8a083a3424081a0618041812082a980a943a890a898549054a0836052a34290a1a961a061506140518041327085a943a8a16598548154706261526052a961a361506185a681a6a16521656154867261526052405150213120 box36647_13_gram398_run16_eq (run_from_eq row36647Orientation.signs 8 32 0xa140a420a12040a8a083a3424081a0618041812082a980a943a890a898549054a0836052a34290a1a961a061506140518041327085a943a8a16598548154706261526052a961a361506185a681a6a165 box36647_13_gram398_run24_eq (run_from_eq row36647Orientation.signs 8 24 0xa140a420a12040a8a083a3424081a0618041812082a980a943a890a898549054a0836052a34290a1a961a061506140518041327085a943a8a165985481547062 box36647_13_gram398_run32_eq (run_from_eq row36647Orientation.signs 8 16 0xa140a420a12040a8a083a3424081a0618041812082a980a943a890a898549054a0836052a34290a1a961a06150614051 box36647_13_gram398_run40_eq (run_from_eq row36647Orientation.signs 8 8 0xa140a420a12040a8a083a3424081a0618041812082a980a943a890a898549054 box36647_13_gram398_run48_eq (box36647_13_gram398_run56_eq)))))))

def box36647_13_gram398 : Tree 11 := .close 64 0xa140a420a12040a8a083a3424081a0618041812082a980a943a890a898549054a0836052a34290a1a961a061506140518041327085a943a8a16598548154706261526052a961a361506185a681a6a1652165615486726152605240515021312082a9927676a5a9649854925491542154506185a6a465a2654265956463546152
private theorem box36647_13_gram398_checked : box36647_13_gram398.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram396_right = true :=
  Tree.checkToFrom_close_eq box36647_13_gram398_run (by decide +kernel)

def box36647_13_gram396 : Tree 11 := .split 13 0x21542165a05250614251904121a6619491544265869495646354 5 6 (144535717181143) box36647_13_gram397 box36647_13_gram398
private theorem box36647_13_gram396_checked : box36647_13_gram396.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram395_left = true :=
  Tree.checkToFrom_split_eq box36647_13_gram396_run box36647_13_gram396_left_eq box36647_13_gram396_right_eq box36647_13_gram397_checked box36647_13_gram398_checked

private def box36647_13_gram399_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram395_right.bind (run row36647Orientation.signs 8 0x4051985486545061327085a970626052a96150616152216598546154904185a686a461949154a452a052425121a6a46542656194a9649564))).map Grid.toRows)
private def box36647_13_gram399_run0 : Option (Grid 11) := box36647_13_gram399_run0Rows.map Grid.ofRows
private theorem box36647_13_gram399_run0_eq : (box36647_13_gram395_right.bind (run row36647Orientation.signs 8 0x4051985486545061327085a970626052a96150616152216598546154904185a686a461949154a452a052425121a6a46542656194a9649564)) = box36647_13_gram399_run0 := by decide +kernel

private def box36647_13_gram399_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram399_run0.bind (run row36647Orientation.signs 8 0x4051985486545061327085a970626052a96150616152216598546154904185a686a461949154a452))).map Grid.toRows)
private def box36647_13_gram399_run8 : Option (Grid 11) := box36647_13_gram399_run8Rows.map Grid.ofRows
private theorem box36647_13_gram399_run8_eq : (box36647_13_gram399_run0.bind (run row36647Orientation.signs 8 0x4051985486545061327085a970626052a96150616152216598546154904185a686a461949154a452)) = box36647_13_gram399_run8 := by decide +kernel

private def box36647_13_gram399_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram399_run8.bind (run row36647Orientation.signs 8 0x4051985486545061327085a970626052a961506161522165))).map Grid.toRows)
private def box36647_13_gram399_run16 : Option (Grid 11) := box36647_13_gram399_run16Rows.map Grid.ofRows
private theorem box36647_13_gram399_run16_eq : (box36647_13_gram399_run8.bind (run row36647Orientation.signs 8 0x4051985486545061327085a970626052a961506161522165)) = box36647_13_gram399_run16 := by decide +kernel

private def box36647_13_gram399_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram399_run16.bind (run row36647Orientation.signs 4 0x4051985486545061))).map Grid.toRows)
private def box36647_13_gram399_run24 : Option (Grid 11) := box36647_13_gram399_run24Rows.map Grid.ofRows
private theorem box36647_13_gram399_run24_eq : (box36647_13_gram399_run16.bind (run row36647Orientation.signs 4 0x4051985486545061)) = box36647_13_gram399_run24 := by decide +kernel

private theorem box36647_13_gram399_run : box36647_13_gram395_right.bind (run row36647Orientation.signs 28 0x4051985486545061327085a970626052a96150616152216598546154904185a686a461949154a452a052425121a6a46542656194a9649564) = box36647_13_gram399_run24 :=
  run_from_eq row36647Orientation.signs 8 20 0x4051985486545061327085a970626052a96150616152216598546154904185a686a461949154a452a052425121a6a46542656194a9649564 box36647_13_gram399_run0_eq (run_from_eq row36647Orientation.signs 8 12 0x4051985486545061327085a970626052a96150616152216598546154904185a686a461949154a452 box36647_13_gram399_run8_eq (run_from_eq row36647Orientation.signs 8 4 0x4051985486545061327085a970626052a961506161522165 box36647_13_gram399_run16_eq (box36647_13_gram399_run24_eq)))

private def box36647_13_gram399_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram399_run24 0 0 5 6 (144535717181143) false).map Grid.toRows)
private def box36647_13_gram399_left : Option (Grid 11) := box36647_13_gram399_leftRows.map Grid.ofRows
private theorem box36647_13_gram399_left_eq : splitChild? row36647Orientation.signs box36647_13_gram399_run24 0 0 5 6 (144535717181143) false = box36647_13_gram399_left := by decide +kernel

private def box36647_13_gram399_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram399_run24 0 0 5 6 (144535717181143) true).map Grid.toRows)
private def box36647_13_gram399_right : Option (Grid 11) := box36647_13_gram399_rightRows.map Grid.ofRows
private theorem box36647_13_gram399_right_eq : splitChild? row36647Orientation.signs box36647_13_gram399_run24 0 0 5 6 (144535717181143) true = box36647_13_gram399_right := by decide +kernel

private def box36647_13_gram400_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram399_left.bind (run row36647Orientation.signs 8 0x8140812082a940a89276806586a498546052a961a0615061a02185a681a6a465a265a1652165956486546154615260525061))).map Grid.toRows)
private def box36647_13_gram400_run0 : Option (Grid 11) := box36647_13_gram400_run0Rows.map Grid.ofRows
private theorem box36647_13_gram400_run0_eq : (box36647_13_gram399_left.bind (run row36647Orientation.signs 8 0x8140812082a940a89276806586a498546052a961a0615061a02185a681a6a465a265a1652165956486546154615260525061)) = box36647_13_gram400_run0 := by decide +kernel

private def box36647_13_gram400_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram400_run0.bind (run row36647Orientation.signs 8 0x8140812082a940a89276806586a498546052a961a0615061a02185a681a6a465a265))).map Grid.toRows)
private def box36647_13_gram400_run8 : Option (Grid 11) := box36647_13_gram400_run8Rows.map Grid.ofRows
private theorem box36647_13_gram400_run8_eq : (box36647_13_gram400_run0.bind (run row36647Orientation.signs 8 0x8140812082a940a89276806586a498546052a961a0615061a02185a681a6a465a265)) = box36647_13_gram400_run8 := by decide +kernel

private def box36647_13_gram400_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram400_run8.bind (run row36647Orientation.signs 8 0x8140812082a940a89276806586a498546052))).map Grid.toRows)
private def box36647_13_gram400_run16 : Option (Grid 11) := box36647_13_gram400_run16Rows.map Grid.ofRows
private theorem box36647_13_gram400_run16_eq : (box36647_13_gram400_run8.bind (run row36647Orientation.signs 8 0x8140812082a940a89276806586a498546052)) = box36647_13_gram400_run16 := by decide +kernel

private def box36647_13_gram400_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram400_run16.bind (run row36647Orientation.signs 1 0x8140))).map Grid.toRows)
private def box36647_13_gram400_run24 : Option (Grid 11) := box36647_13_gram400_run24Rows.map Grid.ofRows
private theorem box36647_13_gram400_run24_eq : (box36647_13_gram400_run16.bind (run row36647Orientation.signs 1 0x8140)) = box36647_13_gram400_run24 := by decide +kernel

private theorem box36647_13_gram400_run : box36647_13_gram399_left.bind (run row36647Orientation.signs 25 0x8140812082a940a89276806586a498546052a961a0615061a02185a681a6a465a265a1652165956486546154615260525061) = box36647_13_gram400_run24 :=
  run_from_eq row36647Orientation.signs 8 17 0x8140812082a940a89276806586a498546052a961a0615061a02185a681a6a465a265a1652165956486546154615260525061 box36647_13_gram400_run0_eq (run_from_eq row36647Orientation.signs 8 9 0x8140812082a940a89276806586a498546052a961a0615061a02185a681a6a465a265 box36647_13_gram400_run8_eq (run_from_eq row36647Orientation.signs 8 1 0x8140812082a940a89276806586a498546052 box36647_13_gram400_run16_eq (box36647_13_gram400_run24_eq)))

def box36647_13_gram400 : Tree 11 := .close 25 0x8140812082a940a89276806586a498546052a961a0615061a02185a681a6a465a265a1652165956486546154615260525061
private theorem box36647_13_gram400_checked : box36647_13_gram400.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram399_left = true :=
  Tree.checkToFrom_close_eq box36647_13_gram400_run (by decide +kernel)

private def box36647_13_gram401_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram399_right.bind (run row36647Orientation.signs 8 0x941090a840a898549154a083a452a34290a1a961a361a0618041a021327081203120821085a982a981a943a892a69276a465a2654265a165216580659564635461547062765260525061))).map Grid.toRows)
private def box36647_13_gram401_run0 : Option (Grid 11) := box36647_13_gram401_run0Rows.map Grid.ofRows
private theorem box36647_13_gram401_run0_eq : (box36647_13_gram399_right.bind (run row36647Orientation.signs 8 0x941090a840a898549154a083a452a34290a1a961a361a0618041a021327081203120821085a982a981a943a892a69276a465a2654265a165216580659564635461547062765260525061)) = box36647_13_gram401_run0 := by decide +kernel

private def box36647_13_gram401_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram401_run0.bind (run row36647Orientation.signs 8 0x941090a840a898549154a083a452a34290a1a961a361a0618041a021327081203120821085a982a981a943a892a69276a465a2654265a1652165))).map Grid.toRows)
private def box36647_13_gram401_run8 : Option (Grid 11) := box36647_13_gram401_run8Rows.map Grid.ofRows
private theorem box36647_13_gram401_run8_eq : (box36647_13_gram401_run0.bind (run row36647Orientation.signs 8 0x941090a840a898549154a083a452a34290a1a961a361a0618041a021327081203120821085a982a981a943a892a69276a465a2654265a1652165)) = box36647_13_gram401_run8 := by decide +kernel

private def box36647_13_gram401_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram401_run8.bind (run row36647Orientation.signs 8 0x941090a840a898549154a083a452a34290a1a961a361a0618041a021327081203120821085a982a981a9))).map Grid.toRows)
private def box36647_13_gram401_run16 : Option (Grid 11) := box36647_13_gram401_run16Rows.map Grid.ofRows
private theorem box36647_13_gram401_run16_eq : (box36647_13_gram401_run8.bind (run row36647Orientation.signs 8 0x941090a840a898549154a083a452a34290a1a961a361a0618041a021327081203120821085a982a981a9)) = box36647_13_gram401_run16 := by decide +kernel

private def box36647_13_gram401_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram401_run16.bind (run row36647Orientation.signs 8 0x941090a840a898549154a083a452a34290a1a961a361a0618041))).map Grid.toRows)
private def box36647_13_gram401_run24 : Option (Grid 11) := box36647_13_gram401_run24Rows.map Grid.ofRows
private theorem box36647_13_gram401_run24_eq : (box36647_13_gram401_run16.bind (run row36647Orientation.signs 8 0x941090a840a898549154a083a452a34290a1a961a361a0618041)) = box36647_13_gram401_run24 := by decide +kernel

private def box36647_13_gram401_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram401_run24.bind (run row36647Orientation.signs 5 0x941090a840a898549154))).map Grid.toRows)
private def box36647_13_gram401_run32 : Option (Grid 11) := box36647_13_gram401_run32Rows.map Grid.ofRows
private theorem box36647_13_gram401_run32_eq : (box36647_13_gram401_run24.bind (run row36647Orientation.signs 5 0x941090a840a898549154)) = box36647_13_gram401_run32 := by decide +kernel

private theorem box36647_13_gram401_run : box36647_13_gram399_right.bind (run row36647Orientation.signs 37 0x941090a840a898549154a083a452a34290a1a961a361a0618041a021327081203120821085a982a981a943a892a69276a465a2654265a165216580659564635461547062765260525061) = box36647_13_gram401_run32 :=
  run_from_eq row36647Orientation.signs 8 29 0x941090a840a898549154a083a452a34290a1a961a361a0618041a021327081203120821085a982a981a943a892a69276a465a2654265a165216580659564635461547062765260525061 box36647_13_gram401_run0_eq (run_from_eq row36647Orientation.signs 8 21 0x941090a840a898549154a083a452a34290a1a961a361a0618041a021327081203120821085a982a981a943a892a69276a465a2654265a1652165 box36647_13_gram401_run8_eq (run_from_eq row36647Orientation.signs 8 13 0x941090a840a898549154a083a452a34290a1a961a361a0618041a021327081203120821085a982a981a9 box36647_13_gram401_run16_eq (run_from_eq row36647Orientation.signs 8 5 0x941090a840a898549154a083a452a34290a1a961a361a0618041 box36647_13_gram401_run24_eq (box36647_13_gram401_run32_eq))))

def box36647_13_gram401 : Tree 11 := .close 37 0x941090a840a898549154a083a452a34290a1a961a361a0618041a021327081203120821085a982a981a943a892a69276a465a2654265a165216580659564635461547062765260525061
private theorem box36647_13_gram401_checked : box36647_13_gram401.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram399_right = true :=
  Tree.checkToFrom_close_eq box36647_13_gram401_run (by decide +kernel)

def box36647_13_gram399 : Tree 11 := .split 28 0x4051985486545061327085a970626052a96150616152216598546154904185a686a461949154a452a052425121a6a46542656194a9649564 5 6 (144535717181143) box36647_13_gram400 box36647_13_gram401
private theorem box36647_13_gram399_checked : box36647_13_gram399.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram395_right = true :=
  Tree.checkToFrom_split_eq box36647_13_gram399_run box36647_13_gram399_left_eq box36647_13_gram399_right_eq box36647_13_gram400_checked box36647_13_gram401_checked

def box36647_13_gram395 : Tree 11 := .split 6 0x9154405182a642a6a2659564 4 6 (-187858038704700) box36647_13_gram396 box36647_13_gram399
private theorem box36647_13_gram395_checked : box36647_13_gram395.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram387_right = true :=
  Tree.checkToFrom_split_eq box36647_13_gram395_run box36647_13_gram395_left_eq box36647_13_gram395_right_eq box36647_13_gram396_checked box36647_13_gram399_checked

def box36647_13_gram387 : Tree 11 := .split 0 0x0 5 6 (138346814106349) box36647_13_gram388 box36647_13_gram395
theorem box36647_13_gram387_checked : box36647_13_gram387.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram386_left = true :=
  Tree.checkToFrom_split_eq box36647_13_gram387_run box36647_13_gram387_left_eq box36647_13_gram387_right_eq box36647_13_gram388_checked box36647_13_gram395_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
