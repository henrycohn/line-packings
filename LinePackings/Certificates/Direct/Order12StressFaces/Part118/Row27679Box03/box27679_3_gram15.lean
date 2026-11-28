module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box03.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box03.Bounds

/-! # Gram checks for row 27679 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27679_3_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_3_gram14_left.bind (run row27679Orientation.signs 1 0x2130))).map Grid.toRows)
private def box27679_3_gram15_run0 : Option (Grid 12) := box27679_3_gram15_run0Rows.map Grid.ofRows
private theorem box27679_3_gram15_run0_eq : (box27679_3_gram14_left.bind (run row27679Orientation.signs 1 0x2130)) = box27679_3_gram15_run0 := by decide +kernel

private theorem box27679_3_gram15_run : box27679_3_gram14_left.bind (run row27679Orientation.signs 1 0x2130) = box27679_3_gram15_run0 :=
  box27679_3_gram15_run0_eq

private def box27679_3_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_3_gram15_run0 0 0 3 4 (144416057547689) false).map Grid.toRows)
private def box27679_3_gram15_left : Option (Grid 12) := box27679_3_gram15_leftRows.map Grid.ofRows
private theorem box27679_3_gram15_left_eq : splitChild? row27679Orientation.signs box27679_3_gram15_run0 0 0 3 4 (144416057547689) false = box27679_3_gram15_left := by decide +kernel

private def box27679_3_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_3_gram15_run0 0 0 3 4 (144416057547689) true).map Grid.toRows)
private def box27679_3_gram15_right : Option (Grid 12) := box27679_3_gram15_rightRows.map Grid.ofRows
private theorem box27679_3_gram15_right_eq : splitChild? row27679Orientation.signs box27679_3_gram15_run0 0 0 3 4 (144416057547689) true = box27679_3_gram15_right := by decide +kernel

private def box27679_3_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_3_gram15_left.bind (run row27679Orientation.signs 21 0x5341a82121303210a3875471a82121303210a1757563a397974021303210327175417341704154314031))).map Grid.toRows)
private def box27679_3_gram16_run0 : Option (Grid 12) := box27679_3_gram16_run0Rows.map Grid.ofRows
private theorem box27679_3_gram16_run0_eq : (box27679_3_gram15_left.bind (run row27679Orientation.signs 21 0x5341a82121303210a3875471a82121303210a1757563a397974021303210327175417341704154314031)) = box27679_3_gram16_run0 := by decide +kernel

private theorem box27679_3_gram16_run : box27679_3_gram15_left.bind (run row27679Orientation.signs 21 0x5341a82121303210a3875471a82121303210a1757563a397974021303210327175417341704154314031) = box27679_3_gram16_run0 :=
  box27679_3_gram16_run0_eq

private def box27679_3_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_3_gram16_run0 0 0 1 7 (-132975836280784) false).map Grid.toRows)
private def box27679_3_gram16_left : Option (Grid 12) := box27679_3_gram16_leftRows.map Grid.ofRows
private theorem box27679_3_gram16_left_eq : splitChild? row27679Orientation.signs box27679_3_gram16_run0 0 0 1 7 (-132975836280784) false = box27679_3_gram16_left := by decide +kernel

private def box27679_3_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_3_gram16_run0 0 0 1 7 (-132975836280784) true).map Grid.toRows)
private def box27679_3_gram16_right : Option (Grid 12) := box27679_3_gram16_rightRows.map Grid.ofRows
private theorem box27679_3_gram16_right_eq : splitChild? row27679Orientation.signs box27679_3_gram16_run0 0 0 1 7 (-132975836280784) true = box27679_3_gram16_right := by decide +kernel

private def box27679_3_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_3_gram16_left.bind (run row27679Orientation.signs 8 0x75a3a3212130a387a175327175417341))).map Grid.toRows)
private def box27679_3_gram17_run0 : Option (Grid 12) := box27679_3_gram17_run0Rows.map Grid.ofRows
private theorem box27679_3_gram17_run0_eq : (box27679_3_gram16_left.bind (run row27679Orientation.signs 8 0x75a3a3212130a387a175327175417341)) = box27679_3_gram17_run0 := by decide +kernel

private theorem box27679_3_gram17_run : box27679_3_gram16_left.bind (run row27679Orientation.signs 8 0x75a3a3212130a387a175327175417341) = box27679_3_gram17_run0 :=
  box27679_3_gram17_run0_eq

def box27679_3_gram17 : Tree 12 := .close 8 0x75a3a3212130a387a175327175417341
private theorem box27679_3_gram17_checked : box27679_3_gram17.checkToFrom row27679Orientation.signs (fun _ => false) box27679_3_gram16_left = true :=
  Tree.checkToFrom_close_eq box27679_3_gram17_run (by decide +kernel)

private def box27679_3_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_3_gram16_right.bind (run row27679Orientation.signs 16 0xa175a17475a3a45354715341a3212130a397a387a1757563a132547132717341))).map Grid.toRows)
private def box27679_3_gram18_run0 : Option (Grid 12) := box27679_3_gram18_run0Rows.map Grid.ofRows
private theorem box27679_3_gram18_run0_eq : (box27679_3_gram16_right.bind (run row27679Orientation.signs 16 0xa175a17475a3a45354715341a3212130a397a387a1757563a132547132717341)) = box27679_3_gram18_run0 := by decide +kernel

private theorem box27679_3_gram18_run : box27679_3_gram16_right.bind (run row27679Orientation.signs 16 0xa175a17475a3a45354715341a3212130a397a387a1757563a132547132717341) = box27679_3_gram18_run0 :=
  box27679_3_gram18_run0_eq

def box27679_3_gram18 : Tree 12 := .close 16 0xa175a17475a3a45354715341a3212130a397a387a1757563a132547132717341
private theorem box27679_3_gram18_checked : box27679_3_gram18.checkToFrom row27679Orientation.signs (fun _ => false) box27679_3_gram16_right = true :=
  Tree.checkToFrom_close_eq box27679_3_gram18_run (by decide +kernel)

def box27679_3_gram16 : Tree 12 := .split 21 0x5341a82121303210a3875471a82121303210a1757563a397974021303210327175417341704154314031 1 7 (-132975836280784) box27679_3_gram17 box27679_3_gram18
private theorem box27679_3_gram16_checked : box27679_3_gram16.checkToFrom row27679Orientation.signs (fun _ => false) box27679_3_gram15_left = true :=
  Tree.checkToFrom_split_eq box27679_3_gram16_run box27679_3_gram16_left_eq box27679_3_gram16_right_eq box27679_3_gram17_checked box27679_3_gram18_checked

private def box27679_3_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_3_gram15_right.bind (run row27679Orientation.signs 19 0x75bab543547175bab543547175bab5435471b7939740b384b084b08390438043734170414031))).map Grid.toRows)
private def box27679_3_gram19_run0 : Option (Grid 12) := box27679_3_gram19_run0Rows.map Grid.ofRows
private theorem box27679_3_gram19_run0_eq : (box27679_3_gram15_right.bind (run row27679Orientation.signs 19 0x75bab543547175bab543547175bab5435471b7939740b384b084b08390438043734170414031)) = box27679_3_gram19_run0 := by decide +kernel

private theorem box27679_3_gram19_run : box27679_3_gram15_right.bind (run row27679Orientation.signs 19 0x75bab543547175bab543547175bab5435471b7939740b384b084b08390438043734170414031) = box27679_3_gram19_run0 :=
  box27679_3_gram19_run0_eq

private def box27679_3_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_3_gram19_run0 0 0 1 7 (-132975836280784) false).map Grid.toRows)
private def box27679_3_gram19_left : Option (Grid 12) := box27679_3_gram19_leftRows.map Grid.ofRows
private theorem box27679_3_gram19_left_eq : splitChild? row27679Orientation.signs box27679_3_gram19_run0 0 0 1 7 (-132975836280784) false = box27679_3_gram19_left := by decide +kernel

private def box27679_3_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_3_gram19_run0 0 0 1 7 (-132975836280784) true).map Grid.toRows)
private def box27679_3_gram19_right : Option (Grid 12) := box27679_3_gram19_rightRows.map Grid.ofRows
private theorem box27679_3_gram19_right_eq : splitChild? row27679Orientation.signs box27679_3_gram19_run0 0 0 1 7 (-132975836280784) true = box27679_3_gram19_right := by decide +kernel

private def box27679_3_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_3_gram19_left.bind (run row27679Orientation.signs 32 0xa185a175a8b485b4b5a4a1745471a4b0b490a47075bab5a785a7b054a054b7939073a4715471a05170519740b54075baa175b084b79390738073b543a172a07254717341704150417531))).map Grid.toRows)
private def box27679_3_gram20_run0 : Option (Grid 12) := box27679_3_gram20_run0Rows.map Grid.ofRows
private theorem box27679_3_gram20_run0_eq : (box27679_3_gram19_left.bind (run row27679Orientation.signs 32 0xa185a175a8b485b4b5a4a1745471a4b0b490a47075bab5a785a7b054a054b7939073a4715471a05170519740b54075baa175b084b79390738073b543a172a07254717341704150417531)) = box27679_3_gram20_run0 := by decide +kernel

private def box27679_3_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_3_gram20_run0.bind (run row27679Orientation.signs 5 0xa185a175a8b485b4b5a4))).map Grid.toRows)
private def box27679_3_gram20_run32 : Option (Grid 12) := box27679_3_gram20_run32Rows.map Grid.ofRows
private theorem box27679_3_gram20_run32_eq : (box27679_3_gram20_run0.bind (run row27679Orientation.signs 5 0xa185a175a8b485b4b5a4)) = box27679_3_gram20_run32 := by decide +kernel

private theorem box27679_3_gram20_run : box27679_3_gram19_left.bind (run row27679Orientation.signs 37 0xa185a175a8b485b4b5a4a1745471a4b0b490a47075bab5a785a7b054a054b7939073a4715471a05170519740b54075baa175b084b79390738073b543a172a07254717341704150417531) = box27679_3_gram20_run32 :=
  run_from_eq row27679Orientation.signs 32 5 0xa185a175a8b485b4b5a4a1745471a4b0b490a47075bab5a785a7b054a054b7939073a4715471a05170519740b54075baa175b084b79390738073b543a172a07254717341704150417531 box27679_3_gram20_run0_eq (box27679_3_gram20_run32_eq)

def box27679_3_gram20 : Tree 12 := .close 37 0xa185a175a8b485b4b5a4a1745471a4b0b490a47075bab5a785a7b054a054b7939073a4715471a05170519740b54075baa175b084b79390738073b543a172a07254717341704150417531
private theorem box27679_3_gram20_checked : box27679_3_gram20.checkToFrom row27679Orientation.signs (fun _ => false) box27679_3_gram19_left = true :=
  Tree.checkToFrom_close_eq box27679_3_gram20_run (by decide +kernel)

private def box27679_3_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_3_gram19_right.bind (run row27679Orientation.signs 32 0x75baa3b885a7b3a7a375a175b584a854a354b054a0549073a4715471537170515431b790974075baa3b885a7a175b584a854b0549073a4715471705153415431b79075ba85a7a397a175b584a854b054907354715341b79075ba85a7a854b054a47154715431b790b54075ba85a7a175b0545471534150415431a821b5402130321075baa175b054547153415041b5402130321075bab05454715041b5402130321075ba54715041b540213075baa097b054547150419740b54075bab5435471504175bab7939073b54354717531974075bab7939073b543a0725471327173417041))).map Grid.toRows)
private def box27679_3_gram21_run0 : Option (Grid 12) := box27679_3_gram21_run0Rows.map Grid.ofRows
private theorem box27679_3_gram21_run0_eq : (box27679_3_gram19_right.bind (run row27679Orientation.signs 32 0x75baa3b885a7b3a7a375a175b584a854a354b054a0549073a4715471537170515431b790974075baa3b885a7a175b584a854b0549073a4715471705153415431b79075ba85a7a397a175b584a854b054907354715341b79075ba85a7a854b054a47154715431b790b54075ba85a7a175b0545471534150415431a821b5402130321075baa175b054547153415041b5402130321075bab05454715041b5402130321075ba54715041b540213075baa097b054547150419740b54075bab5435471504175bab7939073b54354717531974075bab7939073b543a0725471327173417041)) = box27679_3_gram21_run0 := by decide +kernel

private def box27679_3_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_3_gram21_run0.bind (run row27679Orientation.signs 32 0x75baa3b885a7b3a7a375a175b584a854a354b054a0549073a4715471537170515431b790974075baa3b885a7a175b584a854b0549073a4715471705153415431b79075ba85a7a397a175b584a854b054907354715341b79075ba85a7a854b054a47154715431b790b54075ba85a7a175b0545471534150415431a821b5402130321075baa175b054547153415041b5402130321075bab05454715041b54021303210))).map Grid.toRows)
private def box27679_3_gram21_run32 : Option (Grid 12) := box27679_3_gram21_run32Rows.map Grid.ofRows
private theorem box27679_3_gram21_run32_eq : (box27679_3_gram21_run0.bind (run row27679Orientation.signs 32 0x75baa3b885a7b3a7a375a175b584a854a354b054a0549073a4715471537170515431b790974075baa3b885a7a175b584a854b0549073a4715471705153415431b79075ba85a7a397a175b584a854b054907354715341b79075ba85a7a854b054a47154715431b790b54075ba85a7a175b0545471534150415431a821b5402130321075baa175b054547153415041b5402130321075bab05454715041b54021303210)) = box27679_3_gram21_run32 := by decide +kernel

private def box27679_3_gram21_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_3_gram21_run32.bind (run row27679Orientation.signs 32 0x75baa3b885a7b3a7a375a175b584a854a354b054a0549073a4715471537170515431b790974075baa3b885a7a175b584a854b0549073a4715471705153415431b79075ba85a7a397a175b584a854b054907354715341b79075ba85a7a854b054a471))).map Grid.toRows)
private def box27679_3_gram21_run64 : Option (Grid 12) := box27679_3_gram21_run64Rows.map Grid.ofRows
private theorem box27679_3_gram21_run64_eq : (box27679_3_gram21_run32.bind (run row27679Orientation.signs 32 0x75baa3b885a7b3a7a375a175b584a854a354b054a0549073a4715471537170515431b790974075baa3b885a7a175b584a854b0549073a4715471705153415431b79075ba85a7a397a175b584a854b054907354715341b79075ba85a7a854b054a471)) = box27679_3_gram21_run64 := by decide +kernel

private def box27679_3_gram21_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_3_gram21_run64.bind (run row27679Orientation.signs 17 0x75baa3b885a7b3a7a375a175b584a854a354b054a0549073a4715471537170515431))).map Grid.toRows)
private def box27679_3_gram21_run96 : Option (Grid 12) := box27679_3_gram21_run96Rows.map Grid.ofRows
private theorem box27679_3_gram21_run96_eq : (box27679_3_gram21_run64.bind (run row27679Orientation.signs 17 0x75baa3b885a7b3a7a375a175b584a854a354b054a0549073a4715471537170515431)) = box27679_3_gram21_run96 := by decide +kernel

private theorem box27679_3_gram21_run : box27679_3_gram19_right.bind (run row27679Orientation.signs 113 0x75baa3b885a7b3a7a375a175b584a854a354b054a0549073a4715471537170515431b790974075baa3b885a7a175b584a854b0549073a4715471705153415431b79075ba85a7a397a175b584a854b054907354715341b79075ba85a7a854b054a47154715431b790b54075ba85a7a175b0545471534150415431a821b5402130321075baa175b054547153415041b5402130321075bab05454715041b5402130321075ba54715041b540213075baa097b054547150419740b54075bab5435471504175bab7939073b54354717531974075bab7939073b543a0725471327173417041) = box27679_3_gram21_run96 :=
  run_from_eq row27679Orientation.signs 32 81 0x75baa3b885a7b3a7a375a175b584a854a354b054a0549073a4715471537170515431b790974075baa3b885a7a175b584a854b0549073a4715471705153415431b79075ba85a7a397a175b584a854b054907354715341b79075ba85a7a854b054a47154715431b790b54075ba85a7a175b0545471534150415431a821b5402130321075baa175b054547153415041b5402130321075bab05454715041b5402130321075ba54715041b540213075baa097b054547150419740b54075bab5435471504175bab7939073b54354717531974075bab7939073b543a0725471327173417041 box27679_3_gram21_run0_eq (run_from_eq row27679Orientation.signs 32 49 0x75baa3b885a7b3a7a375a175b584a854a354b054a0549073a4715471537170515431b790974075baa3b885a7a175b584a854b0549073a4715471705153415431b79075ba85a7a397a175b584a854b054907354715341b79075ba85a7a854b054a47154715431b790b54075ba85a7a175b0545471534150415431a821b5402130321075baa175b054547153415041b5402130321075bab05454715041b54021303210 box27679_3_gram21_run32_eq (run_from_eq row27679Orientation.signs 32 17 0x75baa3b885a7b3a7a375a175b584a854a354b054a0549073a4715471537170515431b790974075baa3b885a7a175b584a854b0549073a4715471705153415431b79075ba85a7a397a175b584a854b054907354715341b79075ba85a7a854b054a471 box27679_3_gram21_run64_eq (box27679_3_gram21_run96_eq)))

private def box27679_3_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_3_gram21_run96 0 0 3 4 (154557652417448) false).map Grid.toRows)
private def box27679_3_gram21_left : Option (Grid 12) := box27679_3_gram21_leftRows.map Grid.ofRows
private theorem box27679_3_gram21_left_eq : splitChild? row27679Orientation.signs box27679_3_gram21_run96 0 0 3 4 (154557652417448) false = box27679_3_gram21_left := by decide +kernel

private def box27679_3_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_3_gram21_run96 0 0 3 4 (154557652417448) true).map Grid.toRows)
private def box27679_3_gram21_right : Option (Grid 12) := box27679_3_gram21_rightRows.map Grid.ofRows
private theorem box27679_3_gram21_right_eq : splitChild? row27679Orientation.signs box27679_3_gram21_run96 0 0 3 4 (154557652417448) true = box27679_3_gram21_right := by decide +kernel

private def box27679_3_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_3_gram21_left.bind (run row27679Orientation.signs 6 0x53a7a387a375754173415431))).map Grid.toRows)
private def box27679_3_gram22_run0 : Option (Grid 12) := box27679_3_gram22_run0Rows.map Grid.ofRows
private theorem box27679_3_gram22_run0_eq : (box27679_3_gram21_left.bind (run row27679Orientation.signs 6 0x53a7a387a375754173415431)) = box27679_3_gram22_run0 := by decide +kernel

private theorem box27679_3_gram22_run : box27679_3_gram21_left.bind (run row27679Orientation.signs 6 0x53a7a387a375754173415431) = box27679_3_gram22_run0 :=
  box27679_3_gram22_run0_eq

def box27679_3_gram22 : Tree 12 := .close 6 0x53a7a387a375754173415431
private theorem box27679_3_gram22_checked : box27679_3_gram22.checkToFrom row27679Orientation.signs (fun _ => false) box27679_3_gram21_left = true :=
  Tree.checkToFrom_close_eq box27679_3_gram22_run (by decide +kernel)

private def box27679_3_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_3_gram21_right.bind (run row27679Orientation.signs 32 0xb097b7a5b0a4b584b054a0545073547153715431a4b0b490a470974075bab5a785a7b7a5b584b084a854b054a054b793a07380739043a4715471537173417041504154314031a4b0b4909740))).map Grid.toRows)
private def box27679_3_gram23_run0 : Option (Grid 12) := box27679_3_gram23_run0Rows.map Grid.ofRows
private theorem box27679_3_gram23_run0_eq : (box27679_3_gram21_right.bind (run row27679Orientation.signs 32 0xb097b7a5b0a4b584b054a0545073547153715431a4b0b490a470974075bab5a785a7b7a5b584b084a854b054a054b793a07380739043a4715471537173417041504154314031a4b0b4909740)) = box27679_3_gram23_run0 := by decide +kernel

private def box27679_3_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_3_gram23_run0.bind (run row27679Orientation.signs 6 0xb097b7a5b0a4b584b054a054))).map Grid.toRows)
private def box27679_3_gram23_run32 : Option (Grid 12) := box27679_3_gram23_run32Rows.map Grid.ofRows
private theorem box27679_3_gram23_run32_eq : (box27679_3_gram23_run0.bind (run row27679Orientation.signs 6 0xb097b7a5b0a4b584b054a054)) = box27679_3_gram23_run32 := by decide +kernel

private theorem box27679_3_gram23_run : box27679_3_gram21_right.bind (run row27679Orientation.signs 38 0xb097b7a5b0a4b584b054a0545073547153715431a4b0b490a470974075bab5a785a7b7a5b584b084a854b054a054b793a07380739043a4715471537173417041504154314031a4b0b4909740) = box27679_3_gram23_run32 :=
  run_from_eq row27679Orientation.signs 32 6 0xb097b7a5b0a4b584b054a0545073547153715431a4b0b490a470974075bab5a785a7b7a5b584b084a854b054a054b793a07380739043a4715471537173417041504154314031a4b0b4909740 box27679_3_gram23_run0_eq (box27679_3_gram23_run32_eq)

def box27679_3_gram23 : Tree 12 := .close 38 0xb097b7a5b0a4b584b054a0545073547153715431a4b0b490a470974075bab5a785a7b7a5b584b084a854b054a054b793a07380739043a4715471537173417041504154314031a4b0b4909740
private theorem box27679_3_gram23_checked : box27679_3_gram23.checkToFrom row27679Orientation.signs (fun _ => false) box27679_3_gram21_right = true :=
  Tree.checkToFrom_close_eq box27679_3_gram23_run (by decide +kernel)

def box27679_3_gram21 : Tree 12 := .split 113 0x75baa3b885a7b3a7a375a175b584a854a354b054a0549073a4715471537170515431b790974075baa3b885a7a175b584a854b0549073a4715471705153415431b79075ba85a7a397a175b584a854b054907354715341b79075ba85a7a854b054a47154715431b790b54075ba85a7a175b0545471534150415431a821b5402130321075baa175b054547153415041b5402130321075bab05454715041b5402130321075ba54715041b540213075baa097b054547150419740b54075bab5435471504175bab7939073b54354717531974075bab7939073b543a0725471327173417041 3 4 (154557652417448) box27679_3_gram22 box27679_3_gram23
private theorem box27679_3_gram21_checked : box27679_3_gram21.checkToFrom row27679Orientation.signs (fun _ => false) box27679_3_gram19_right = true :=
  Tree.checkToFrom_split_eq box27679_3_gram21_run box27679_3_gram21_left_eq box27679_3_gram21_right_eq box27679_3_gram22_checked box27679_3_gram23_checked

def box27679_3_gram19 : Tree 12 := .split 19 0x75bab543547175bab543547175bab5435471b7939740b384b084b08390438043734170414031 1 7 (-132975836280784) box27679_3_gram20 box27679_3_gram21
private theorem box27679_3_gram19_checked : box27679_3_gram19.checkToFrom row27679Orientation.signs (fun _ => false) box27679_3_gram15_right = true :=
  Tree.checkToFrom_split_eq box27679_3_gram19_run box27679_3_gram19_left_eq box27679_3_gram19_right_eq box27679_3_gram20_checked box27679_3_gram21_checked

def box27679_3_gram15 : Tree 12 := .split 1 0x2130 3 4 (144416057547689) box27679_3_gram16 box27679_3_gram19
theorem box27679_3_gram15_checked : box27679_3_gram15.checkToFrom row27679Orientation.signs (fun _ => false) box27679_3_gram14_left = true :=
  Tree.checkToFrom_split_eq box27679_3_gram15_run box27679_3_gram15_left_eq box27679_3_gram15_right_eq box27679_3_gram16_checked box27679_3_gram19_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
