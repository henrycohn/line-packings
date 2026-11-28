module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box11.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box11.Bounds

/-! # Gram checks for row 17503 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_11_gram738_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram710_right.bind (run row17503Orientation.signs 4 0x84a1a341a041a031))).map Grid.toRows)
private def box17503_11_gram738_run0 : Option (Grid 11) := box17503_11_gram738_run0Rows.map Grid.ofRows
private theorem box17503_11_gram738_run0_eq : (box17503_11_gram710_right.bind (run row17503Orientation.signs 4 0x84a1a341a041a031)) = box17503_11_gram738_run0 := by decide +kernel

private theorem box17503_11_gram738_run : box17503_11_gram710_right.bind (run row17503Orientation.signs 4 0x84a1a341a041a031) = box17503_11_gram738_run0 :=
  box17503_11_gram738_run0_eq

private def box17503_11_gram738_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram738_run0 0 0 8 10 (-124518222493662) false).map Grid.toRows)
private def box17503_11_gram738_left : Option (Grid 11) := box17503_11_gram738_leftRows.map Grid.ofRows
private theorem box17503_11_gram738_left_eq : splitChild? row17503Orientation.signs box17503_11_gram738_run0 0 0 8 10 (-124518222493662) false = box17503_11_gram738_left := by decide +kernel

private def box17503_11_gram738_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram738_run0 0 0 8 10 (-124518222493662) true).map Grid.toRows)
private def box17503_11_gram738_right : Option (Grid 11) := box17503_11_gram738_rightRows.map Grid.ofRows
private theorem box17503_11_gram738_right_eq : splitChild? row17503Orientation.signs box17503_11_gram738_run0 0 0 8 10 (-124518222493662) true = box17503_11_gram738_right := by decide +kernel

private def box17503_11_gram739_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram738_left.bind (run row17503Orientation.signs 8 0x91a4a980908191a4a9809081904191a4a981408153a891a882a5a28591a484a1a981))).map Grid.toRows)
private def box17503_11_gram739_run0 : Option (Grid 11) := box17503_11_gram739_run0Rows.map Grid.ofRows
private theorem box17503_11_gram739_run0_eq : (box17503_11_gram738_left.bind (run row17503Orientation.signs 8 0x91a4a980908191a4a9809081904191a4a981408153a891a882a5a28591a484a1a981)) = box17503_11_gram739_run0 := by decide +kernel

private def box17503_11_gram739_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram739_run0.bind (run row17503Orientation.signs 8 0x91a4a980908191a4a9809081904191a4a981))).map Grid.toRows)
private def box17503_11_gram739_run8 : Option (Grid 11) := box17503_11_gram739_run8Rows.map Grid.ofRows
private theorem box17503_11_gram739_run8_eq : (box17503_11_gram739_run0.bind (run row17503Orientation.signs 8 0x91a4a980908191a4a9809081904191a4a981)) = box17503_11_gram739_run8 := by decide +kernel

private def box17503_11_gram739_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram739_run8.bind (run row17503Orientation.signs 1 0x91a4))).map Grid.toRows)
private def box17503_11_gram739_run16 : Option (Grid 11) := box17503_11_gram739_run16Rows.map Grid.ofRows
private theorem box17503_11_gram739_run16_eq : (box17503_11_gram739_run8.bind (run row17503Orientation.signs 1 0x91a4)) = box17503_11_gram739_run16 := by decide +kernel

private theorem box17503_11_gram739_run : box17503_11_gram738_left.bind (run row17503Orientation.signs 17 0x91a4a980908191a4a9809081904191a4a981408153a891a882a5a28591a484a1a981) = box17503_11_gram739_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x91a4a980908191a4a9809081904191a4a981408153a891a882a5a28591a484a1a981 box17503_11_gram739_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x91a4a980908191a4a9809081904191a4a981 box17503_11_gram739_run8_eq (box17503_11_gram739_run16_eq))

private def box17503_11_gram739_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram739_run16 0 0 1 8 (78286765506018) false).map Grid.toRows)
private def box17503_11_gram739_left : Option (Grid 11) := box17503_11_gram739_leftRows.map Grid.ofRows
private theorem box17503_11_gram739_left_eq : splitChild? row17503Orientation.signs box17503_11_gram739_run16 0 0 1 8 (78286765506018) false = box17503_11_gram739_left := by decide +kernel

private def box17503_11_gram739_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram739_run16 0 0 1 8 (78286765506018) true).map Grid.toRows)
private def box17503_11_gram739_right : Option (Grid 11) := box17503_11_gram739_rightRows.map Grid.ofRows
private theorem box17503_11_gram739_right_eq : splitChild? row17503Orientation.signs box17503_11_gram739_run16 0 0 1 8 (78286765506018) true = box17503_11_gram739_right := by decide +kernel

private def box17503_11_gram740_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram739_left.bind (run row17503Orientation.signs 8 0x53a891a442a14081a3218490a253421032105073a980218075a853a887a184a1a3819081708140818031))).map Grid.toRows)
private def box17503_11_gram740_run0 : Option (Grid 11) := box17503_11_gram740_run0Rows.map Grid.ofRows
private theorem box17503_11_gram740_run0_eq : (box17503_11_gram739_left.bind (run row17503Orientation.signs 8 0x53a891a442a14081a3218490a253421032105073a980218075a853a887a184a1a3819081708140818031)) = box17503_11_gram740_run0 := by decide +kernel

private def box17503_11_gram740_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram740_run0.bind (run row17503Orientation.signs 8 0x53a891a442a14081a3218490a253421032105073a980218075a8))).map Grid.toRows)
private def box17503_11_gram740_run8 : Option (Grid 11) := box17503_11_gram740_run8Rows.map Grid.ofRows
private theorem box17503_11_gram740_run8_eq : (box17503_11_gram740_run0.bind (run row17503Orientation.signs 8 0x53a891a442a14081a3218490a253421032105073a980218075a8)) = box17503_11_gram740_run8 := by decide +kernel

private def box17503_11_gram740_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram740_run8.bind (run row17503Orientation.signs 5 0x53a891a442a14081a321))).map Grid.toRows)
private def box17503_11_gram740_run16 : Option (Grid 11) := box17503_11_gram740_run16Rows.map Grid.ofRows
private theorem box17503_11_gram740_run16_eq : (box17503_11_gram740_run8.bind (run row17503Orientation.signs 5 0x53a891a442a14081a321)) = box17503_11_gram740_run16 := by decide +kernel

private theorem box17503_11_gram740_run : box17503_11_gram739_left.bind (run row17503Orientation.signs 21 0x53a891a442a14081a3218490a253421032105073a980218075a853a887a184a1a3819081708140818031) = box17503_11_gram740_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x53a891a442a14081a3218490a253421032105073a980218075a853a887a184a1a3819081708140818031 box17503_11_gram740_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x53a891a442a14081a3218490a253421032105073a980218075a8 box17503_11_gram740_run8_eq (box17503_11_gram740_run16_eq))

private def box17503_11_gram740_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram740_run16 0 0 1 10 (186899799350856) false).map Grid.toRows)
private def box17503_11_gram740_left : Option (Grid 11) := box17503_11_gram740_leftRows.map Grid.ofRows
private theorem box17503_11_gram740_left_eq : splitChild? row17503Orientation.signs box17503_11_gram740_run16 0 0 1 10 (186899799350856) false = box17503_11_gram740_left := by decide +kernel

private def box17503_11_gram740_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram740_run16 0 0 1 10 (186899799350856) true).map Grid.toRows)
private def box17503_11_gram740_right : Option (Grid 11) := box17503_11_gram740_rightRows.map Grid.ofRows
private theorem box17503_11_gram740_right_eq : splitChild? row17503Orientation.signs box17503_11_gram740_run16 0 0 1 10 (186899799350856) true = box17503_11_gram740_right := by decide +kernel

private def box17503_11_gram741_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram740_left.bind (run row17503Orientation.signs 7 0x60524081867150a8619484a1a071))).map Grid.toRows)
private def box17503_11_gram741_run0 : Option (Grid 11) := box17503_11_gram741_run0Rows.map Grid.ofRows
private theorem box17503_11_gram741_run0_eq : (box17503_11_gram740_left.bind (run row17503Orientation.signs 7 0x60524081867150a8619484a1a071)) = box17503_11_gram741_run0 := by decide +kernel

private theorem box17503_11_gram741_run : box17503_11_gram740_left.bind (run row17503Orientation.signs 7 0x60524081867150a8619484a1a071) = box17503_11_gram741_run0 :=
  box17503_11_gram741_run0_eq

private def box17503_11_gram741_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram741_run0 0 0 8 10 (-136994537865101) false).map Grid.toRows)
private def box17503_11_gram741_left : Option (Grid 11) := box17503_11_gram741_leftRows.map Grid.ofRows
private theorem box17503_11_gram741_left_eq : splitChild? row17503Orientation.signs box17503_11_gram741_run0 0 0 8 10 (-136994537865101) false = box17503_11_gram741_left := by decide +kernel

private def box17503_11_gram741_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram741_run0 0 0 8 10 (-136994537865101) true).map Grid.toRows)
private def box17503_11_gram741_right : Option (Grid 11) := box17503_11_gram741_rightRows.map Grid.ofRows
private theorem box17503_11_gram741_right_eq : splitChild? row17503Orientation.signs box17503_11_gram741_run0 0 0 8 10 (-136994537865101) true = box17503_11_gram741_right := by decide +kernel

private def box17503_11_gram742_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram741_left.bind (run row17503Orientation.signs 8 0x8420429692a1648086a782a587a184a1))).map Grid.toRows)
private def box17503_11_gram742_run0 : Option (Grid 11) := box17503_11_gram742_run0Rows.map Grid.ofRows
private theorem box17503_11_gram742_run0_eq : (box17503_11_gram741_left.bind (run row17503Orientation.signs 8 0x8420429692a1648086a782a587a184a1)) = box17503_11_gram742_run0 := by decide +kernel

private theorem box17503_11_gram742_run : box17503_11_gram741_left.bind (run row17503Orientation.signs 8 0x8420429692a1648086a782a587a184a1) = box17503_11_gram742_run0 :=
  box17503_11_gram742_run0_eq

def box17503_11_gram742 : Tree 11 := .close 8 0x8420429692a1648086a782a587a184a1
private theorem box17503_11_gram742_checked : box17503_11_gram742.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram741_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram742_run (by decide +kernel)

private def box17503_11_gram743_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram741_right.bind (run row17503Orientation.signs 8 0x84104096609490a2905292a16480a28595a36052938182a050a8a081))).map Grid.toRows)
private def box17503_11_gram743_run0 : Option (Grid 11) := box17503_11_gram743_run0Rows.map Grid.ofRows
private theorem box17503_11_gram743_run0_eq : (box17503_11_gram741_right.bind (run row17503Orientation.signs 8 0x84104096609490a2905292a16480a28595a36052938182a050a8a081)) = box17503_11_gram743_run0 := by decide +kernel

private def box17503_11_gram743_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram743_run0.bind (run row17503Orientation.signs 6 0x84104096609490a2905292a1))).map Grid.toRows)
private def box17503_11_gram743_run8 : Option (Grid 11) := box17503_11_gram743_run8Rows.map Grid.ofRows
private theorem box17503_11_gram743_run8_eq : (box17503_11_gram743_run0.bind (run row17503Orientation.signs 6 0x84104096609490a2905292a1)) = box17503_11_gram743_run8 := by decide +kernel

private theorem box17503_11_gram743_run : box17503_11_gram741_right.bind (run row17503Orientation.signs 14 0x84104096609490a2905292a16480a28595a36052938182a050a8a081) = box17503_11_gram743_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x84104096609490a2905292a16480a28595a36052938182a050a8a081 box17503_11_gram743_run0_eq (box17503_11_gram743_run8_eq)

def box17503_11_gram743 : Tree 11 := .close 14 0x84104096609490a2905292a16480a28595a36052938182a050a8a081
private theorem box17503_11_gram743_checked : box17503_11_gram743.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram741_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram743_run (by decide +kernel)

def box17503_11_gram741 : Tree 11 := .split 7 0x60524081867150a8619484a1a071 8 10 (-136994537865101) box17503_11_gram742 box17503_11_gram743
private theorem box17503_11_gram741_checked : box17503_11_gram741.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram740_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram741_run box17503_11_gram741_left_eq box17503_11_gram741_right_eq box17503_11_gram742_checked box17503_11_gram743_checked

private def box17503_11_gram744_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram740_right.bind (run row17503Orientation.signs 8 0x9761972161802180726082408420429691a470a46194609482a3a2539062605274a192a1908140818490a98064804280218053a891a850a886a791a4608482a3978371838673a25387a184a19081a041a031a321))).map Grid.toRows)
private def box17503_11_gram744_run0 : Option (Grid 11) := box17503_11_gram744_run0Rows.map Grid.ofRows
private theorem box17503_11_gram744_run0_eq : (box17503_11_gram740_right.bind (run row17503Orientation.signs 8 0x9761972161802180726082408420429691a470a46194609482a3a2539062605274a192a1908140818490a98064804280218053a891a850a886a791a4608482a3978371838673a25387a184a19081a041a031a321)) = box17503_11_gram744_run0 := by decide +kernel

private def box17503_11_gram744_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram744_run0.bind (run row17503Orientation.signs 8 0x9761972161802180726082408420429691a470a46194609482a3a2539062605274a192a1908140818490a98064804280218053a891a850a886a791a4608482a397837183))).map Grid.toRows)
private def box17503_11_gram744_run8 : Option (Grid 11) := box17503_11_gram744_run8Rows.map Grid.ofRows
private theorem box17503_11_gram744_run8_eq : (box17503_11_gram744_run0.bind (run row17503Orientation.signs 8 0x9761972161802180726082408420429691a470a46194609482a3a2539062605274a192a1908140818490a98064804280218053a891a850a886a791a4608482a397837183)) = box17503_11_gram744_run8 := by decide +kernel

private def box17503_11_gram744_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram744_run8.bind (run row17503Orientation.signs 8 0x9761972161802180726082408420429691a470a46194609482a3a2539062605274a192a1908140818490a98064804280218053a8))).map Grid.toRows)
private def box17503_11_gram744_run16 : Option (Grid 11) := box17503_11_gram744_run16Rows.map Grid.ofRows
private theorem box17503_11_gram744_run16_eq : (box17503_11_gram744_run8.bind (run row17503Orientation.signs 8 0x9761972161802180726082408420429691a470a46194609482a3a2539062605274a192a1908140818490a98064804280218053a8)) = box17503_11_gram744_run16 := by decide +kernel

private def box17503_11_gram744_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram744_run16.bind (run row17503Orientation.signs 8 0x9761972161802180726082408420429691a470a46194609482a3a2539062605274a192a1))).map Grid.toRows)
private def box17503_11_gram744_run24 : Option (Grid 11) := box17503_11_gram744_run24Rows.map Grid.ofRows
private theorem box17503_11_gram744_run24_eq : (box17503_11_gram744_run16.bind (run row17503Orientation.signs 8 0x9761972161802180726082408420429691a470a46194609482a3a2539062605274a192a1)) = box17503_11_gram744_run24 := by decide +kernel

private def box17503_11_gram744_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram744_run24.bind (run row17503Orientation.signs 8 0x9761972161802180726082408420429691a470a4))).map Grid.toRows)
private def box17503_11_gram744_run32 : Option (Grid 11) := box17503_11_gram744_run32Rows.map Grid.ofRows
private theorem box17503_11_gram744_run32_eq : (box17503_11_gram744_run24.bind (run row17503Orientation.signs 8 0x9761972161802180726082408420429691a470a4)) = box17503_11_gram744_run32 := by decide +kernel

private def box17503_11_gram744_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram744_run32.bind (run row17503Orientation.signs 2 0x97619721))).map Grid.toRows)
private def box17503_11_gram744_run40 : Option (Grid 11) := box17503_11_gram744_run40Rows.map Grid.ofRows
private theorem box17503_11_gram744_run40_eq : (box17503_11_gram744_run32.bind (run row17503Orientation.signs 2 0x97619721)) = box17503_11_gram744_run40 := by decide +kernel

private theorem box17503_11_gram744_run : box17503_11_gram740_right.bind (run row17503Orientation.signs 42 0x9761972161802180726082408420429691a470a46194609482a3a2539062605274a192a1908140818490a98064804280218053a891a850a886a791a4608482a3978371838673a25387a184a19081a041a031a321) = box17503_11_gram744_run40 :=
  run_from_eq row17503Orientation.signs 8 34 0x9761972161802180726082408420429691a470a46194609482a3a2539062605274a192a1908140818490a98064804280218053a891a850a886a791a4608482a3978371838673a25387a184a19081a041a031a321 box17503_11_gram744_run0_eq (run_from_eq row17503Orientation.signs 8 26 0x9761972161802180726082408420429691a470a46194609482a3a2539062605274a192a1908140818490a98064804280218053a891a850a886a791a4608482a397837183 box17503_11_gram744_run8_eq (run_from_eq row17503Orientation.signs 8 18 0x9761972161802180726082408420429691a470a46194609482a3a2539062605274a192a1908140818490a98064804280218053a8 box17503_11_gram744_run16_eq (run_from_eq row17503Orientation.signs 8 10 0x9761972161802180726082408420429691a470a46194609482a3a2539062605274a192a1 box17503_11_gram744_run24_eq (run_from_eq row17503Orientation.signs 8 2 0x9761972161802180726082408420429691a470a4 box17503_11_gram744_run32_eq (box17503_11_gram744_run40_eq)))))

def box17503_11_gram744 : Tree 11 := .close 42 0x9761972161802180726082408420429691a470a46194609482a3a2539062605274a192a1908140818490a98064804280218053a891a850a886a791a4608482a3978371838673a25387a184a19081a041a031a321
private theorem box17503_11_gram744_checked : box17503_11_gram744.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram740_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram744_run (by decide +kernel)

def box17503_11_gram740 : Tree 11 := .split 21 0x53a891a442a14081a3218490a253421032105073a980218075a853a887a184a1a3819081708140818031 1 10 (186899799350856) box17503_11_gram741 box17503_11_gram744
private theorem box17503_11_gram740_checked : box17503_11_gram740.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram739_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram740_run box17503_11_gram740_left_eq box17503_11_gram740_right_eq box17503_11_gram741_checked box17503_11_gram744_checked

private def box17503_11_gram745_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram739_right.bind (run row17503Orientation.signs 8 0xa2412180824021304296a28592a3a25364808240324042968671927142516480519891a4619495a354a3605254a19781938143814081a3718490a980648053a891a851a850a8519886a791a495a37183508387a184a1a981a3819381a08190818031))).map Grid.toRows)
private def box17503_11_gram745_run0 : Option (Grid 11) := box17503_11_gram745_run0Rows.map Grid.ofRows
private theorem box17503_11_gram745_run0_eq : (box17503_11_gram739_right.bind (run row17503Orientation.signs 8 0xa2412180824021304296a28592a3a25364808240324042968671927142516480519891a4619495a354a3605254a19781938143814081a3718490a980648053a891a851a850a8519886a791a495a37183508387a184a1a981a3819381a08190818031)) = box17503_11_gram745_run0 := by decide +kernel

private def box17503_11_gram745_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram745_run0.bind (run row17503Orientation.signs 8 0xa2412180824021304296a28592a3a25364808240324042968671927142516480519891a4619495a354a3605254a19781938143814081a3718490a980648053a891a851a850a8519886a791a495a371835083))).map Grid.toRows)
private def box17503_11_gram745_run8 : Option (Grid 11) := box17503_11_gram745_run8Rows.map Grid.ofRows
private theorem box17503_11_gram745_run8_eq : (box17503_11_gram745_run0.bind (run row17503Orientation.signs 8 0xa2412180824021304296a28592a3a25364808240324042968671927142516480519891a4619495a354a3605254a19781938143814081a3718490a980648053a891a851a850a8519886a791a495a371835083)) = box17503_11_gram745_run8 := by decide +kernel

private def box17503_11_gram745_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram745_run8.bind (run row17503Orientation.signs 8 0xa2412180824021304296a28592a3a25364808240324042968671927142516480519891a4619495a354a3605254a19781938143814081a3718490a980648053a891a8))).map Grid.toRows)
private def box17503_11_gram745_run16 : Option (Grid 11) := box17503_11_gram745_run16Rows.map Grid.ofRows
private theorem box17503_11_gram745_run16_eq : (box17503_11_gram745_run8.bind (run row17503Orientation.signs 8 0xa2412180824021304296a28592a3a25364808240324042968671927142516480519891a4619495a354a3605254a19781938143814081a3718490a980648053a891a8)) = box17503_11_gram745_run16 := by decide +kernel

private def box17503_11_gram745_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram745_run16.bind (run row17503Orientation.signs 8 0xa2412180824021304296a28592a3a25364808240324042968671927142516480519891a4619495a354a3605254a197819381))).map Grid.toRows)
private def box17503_11_gram745_run24 : Option (Grid 11) := box17503_11_gram745_run24Rows.map Grid.ofRows
private theorem box17503_11_gram745_run24_eq : (box17503_11_gram745_run16.bind (run row17503Orientation.signs 8 0xa2412180824021304296a28592a3a25364808240324042968671927142516480519891a4619495a354a3605254a197819381)) = box17503_11_gram745_run24 := by decide +kernel

private def box17503_11_gram745_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram745_run24.bind (run row17503Orientation.signs 8 0xa2412180824021304296a28592a3a253648082403240429686719271425164805198))).map Grid.toRows)
private def box17503_11_gram745_run32 : Option (Grid 11) := box17503_11_gram745_run32Rows.map Grid.ofRows
private theorem box17503_11_gram745_run32_eq : (box17503_11_gram745_run24.bind (run row17503Orientation.signs 8 0xa2412180824021304296a28592a3a253648082403240429686719271425164805198)) = box17503_11_gram745_run32 := by decide +kernel

private def box17503_11_gram745_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram745_run32.bind (run row17503Orientation.signs 8 0xa2412180824021304296a28592a3a2536480))).map Grid.toRows)
private def box17503_11_gram745_run40 : Option (Grid 11) := box17503_11_gram745_run40Rows.map Grid.ofRows
private theorem box17503_11_gram745_run40_eq : (box17503_11_gram745_run32.bind (run row17503Orientation.signs 8 0xa2412180824021304296a28592a3a2536480)) = box17503_11_gram745_run40 := by decide +kernel

private def box17503_11_gram745_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram745_run40.bind (run row17503Orientation.signs 1 0xa241))).map Grid.toRows)
private def box17503_11_gram745_run48 : Option (Grid 11) := box17503_11_gram745_run48Rows.map Grid.ofRows
private theorem box17503_11_gram745_run48_eq : (box17503_11_gram745_run40.bind (run row17503Orientation.signs 1 0xa241)) = box17503_11_gram745_run48 := by decide +kernel

private theorem box17503_11_gram745_run : box17503_11_gram739_right.bind (run row17503Orientation.signs 49 0xa2412180824021304296a28592a3a25364808240324042968671927142516480519891a4619495a354a3605254a19781938143814081a3718490a980648053a891a851a850a8519886a791a495a37183508387a184a1a981a3819381a08190818031) = box17503_11_gram745_run48 :=
  run_from_eq row17503Orientation.signs 8 41 0xa2412180824021304296a28592a3a25364808240324042968671927142516480519891a4619495a354a3605254a19781938143814081a3718490a980648053a891a851a850a8519886a791a495a37183508387a184a1a981a3819381a08190818031 box17503_11_gram745_run0_eq (run_from_eq row17503Orientation.signs 8 33 0xa2412180824021304296a28592a3a25364808240324042968671927142516480519891a4619495a354a3605254a19781938143814081a3718490a980648053a891a851a850a8519886a791a495a371835083 box17503_11_gram745_run8_eq (run_from_eq row17503Orientation.signs 8 25 0xa2412180824021304296a28592a3a25364808240324042968671927142516480519891a4619495a354a3605254a19781938143814081a3718490a980648053a891a8 box17503_11_gram745_run16_eq (run_from_eq row17503Orientation.signs 8 17 0xa2412180824021304296a28592a3a25364808240324042968671927142516480519891a4619495a354a3605254a197819381 box17503_11_gram745_run24_eq (run_from_eq row17503Orientation.signs 8 9 0xa2412180824021304296a28592a3a253648082403240429686719271425164805198 box17503_11_gram745_run32_eq (run_from_eq row17503Orientation.signs 8 1 0xa2412180824021304296a28592a3a2536480 box17503_11_gram745_run40_eq (box17503_11_gram745_run48_eq))))))

def box17503_11_gram745 : Tree 11 := .close 49 0xa2412180824021304296a28592a3a25364808240324042968671927142516480519891a4619495a354a3605254a19781938143814081a3718490a980648053a891a851a850a8519886a791a495a37183508387a184a1a981a3819381a08190818031
private theorem box17503_11_gram745_checked : box17503_11_gram745.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram739_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram745_run (by decide +kernel)

def box17503_11_gram739 : Tree 11 := .split 17 0x91a4a980908191a4a9809081904191a4a981408153a891a882a5a28591a484a1a981 1 8 (78286765506018) box17503_11_gram740 box17503_11_gram745
private theorem box17503_11_gram739_checked : box17503_11_gram739.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram738_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram739_run box17503_11_gram739_left_eq box17503_11_gram739_right_eq box17503_11_gram740_checked box17503_11_gram745_checked

private def box17503_11_gram746_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram738_right.bind (run row17503Orientation.signs 5 0x91a4a98191a4a98191a4))).map Grid.toRows)
private def box17503_11_gram746_run0 : Option (Grid 11) := box17503_11_gram746_run0Rows.map Grid.ofRows
private theorem box17503_11_gram746_run0_eq : (box17503_11_gram738_right.bind (run row17503Orientation.signs 5 0x91a4a98191a4a98191a4)) = box17503_11_gram746_run0 := by decide +kernel

private theorem box17503_11_gram746_run : box17503_11_gram738_right.bind (run row17503Orientation.signs 5 0x91a4a98191a4a98191a4) = box17503_11_gram746_run0 :=
  box17503_11_gram746_run0_eq

private def box17503_11_gram746_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram746_run0 0 0 1 8 (78286765506018) false).map Grid.toRows)
private def box17503_11_gram746_left : Option (Grid 11) := box17503_11_gram746_leftRows.map Grid.ofRows
private theorem box17503_11_gram746_left_eq : splitChild? row17503Orientation.signs box17503_11_gram746_run0 0 0 1 8 (78286765506018) false = box17503_11_gram746_left := by decide +kernel

private def box17503_11_gram746_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram746_run0 0 0 1 8 (78286765506018) true).map Grid.toRows)
private def box17503_11_gram746_right : Option (Grid 11) := box17503_11_gram746_rightRows.map Grid.ofRows
private theorem box17503_11_gram746_right_eq : splitChild? row17503Orientation.signs box17503_11_gram746_run0 0 0 1 8 (78286765506018) true = box17503_11_gram746_right := by decide +kernel

private def box17503_11_gram747_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram746_left.bind (run row17503Orientation.signs 8 0x908191a4a9819781904191a4a9817081408187318031))).map Grid.toRows)
private def box17503_11_gram747_run0 : Option (Grid 11) := box17503_11_gram747_run0Rows.map Grid.ofRows
private theorem box17503_11_gram747_run0_eq : (box17503_11_gram746_left.bind (run row17503Orientation.signs 8 0x908191a4a9819781904191a4a9817081408187318031)) = box17503_11_gram747_run0 := by decide +kernel

private def box17503_11_gram747_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram747_run0.bind (run row17503Orientation.signs 3 0x908191a4a981))).map Grid.toRows)
private def box17503_11_gram747_run8 : Option (Grid 11) := box17503_11_gram747_run8Rows.map Grid.ofRows
private theorem box17503_11_gram747_run8_eq : (box17503_11_gram747_run0.bind (run row17503Orientation.signs 3 0x908191a4a981)) = box17503_11_gram747_run8 := by decide +kernel

private theorem box17503_11_gram747_run : box17503_11_gram746_left.bind (run row17503Orientation.signs 11 0x908191a4a9819781904191a4a9817081408187318031) = box17503_11_gram747_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x908191a4a9819781904191a4a9817081408187318031 box17503_11_gram747_run0_eq (box17503_11_gram747_run8_eq)

private def box17503_11_gram747_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram747_run8 0 0 1 10 (186899799350856) false).map Grid.toRows)
private def box17503_11_gram747_left : Option (Grid 11) := box17503_11_gram747_leftRows.map Grid.ofRows
private theorem box17503_11_gram747_left_eq : splitChild? row17503Orientation.signs box17503_11_gram747_run8 0 0 1 10 (186899799350856) false = box17503_11_gram747_left := by decide +kernel

private def box17503_11_gram747_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram747_run8 0 0 1 10 (186899799350856) true).map Grid.toRows)
private def box17503_11_gram747_right : Option (Grid 11) := box17503_11_gram747_rightRows.map Grid.ofRows
private theorem box17503_11_gram747_right_eq : splitChild? row17503Orientation.signs box17503_11_gram747_run8 0 0 1 10 (186899799350856) true = box17503_11_gram747_right := by decide +kernel

private def box17503_11_gram748_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram747_left.bind (run row17503Orientation.signs 8 0x809490a2905292a121a09580a940a28591a49081408184a082a0a9409076a28591a470a46052408184a082a0a98050a8a081))).map Grid.toRows)
private def box17503_11_gram748_run0 : Option (Grid 11) := box17503_11_gram748_run0Rows.map Grid.ofRows
private theorem box17503_11_gram748_run0_eq : (box17503_11_gram747_left.bind (run row17503Orientation.signs 8 0x809490a2905292a121a09580a940a28591a49081408184a082a0a9409076a28591a470a46052408184a082a0a98050a8a081)) = box17503_11_gram748_run0 := by decide +kernel

private def box17503_11_gram748_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram748_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a121a09580a940a28591a49081408184a082a0a9409076a28591a4))).map Grid.toRows)
private def box17503_11_gram748_run8 : Option (Grid 11) := box17503_11_gram748_run8Rows.map Grid.ofRows
private theorem box17503_11_gram748_run8_eq : (box17503_11_gram748_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a121a09580a940a28591a49081408184a082a0a9409076a28591a4)) = box17503_11_gram748_run8 := by decide +kernel

private def box17503_11_gram748_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram748_run8.bind (run row17503Orientation.signs 8 0x809490a2905292a121a09580a940a28591a4))).map Grid.toRows)
private def box17503_11_gram748_run16 : Option (Grid 11) := box17503_11_gram748_run16Rows.map Grid.ofRows
private theorem box17503_11_gram748_run16_eq : (box17503_11_gram748_run8.bind (run row17503Orientation.signs 8 0x809490a2905292a121a09580a940a28591a4)) = box17503_11_gram748_run16 := by decide +kernel

private def box17503_11_gram748_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram748_run16.bind (run row17503Orientation.signs 1 0x8094))).map Grid.toRows)
private def box17503_11_gram748_run24 : Option (Grid 11) := box17503_11_gram748_run24Rows.map Grid.ofRows
private theorem box17503_11_gram748_run24_eq : (box17503_11_gram748_run16.bind (run row17503Orientation.signs 1 0x8094)) = box17503_11_gram748_run24 := by decide +kernel

private theorem box17503_11_gram748_run : box17503_11_gram747_left.bind (run row17503Orientation.signs 25 0x809490a2905292a121a09580a940a28591a49081408184a082a0a9409076a28591a470a46052408184a082a0a98050a8a081) = box17503_11_gram748_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x809490a2905292a121a09580a940a28591a49081408184a082a0a9409076a28591a470a46052408184a082a0a98050a8a081 box17503_11_gram748_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x809490a2905292a121a09580a940a28591a49081408184a082a0a9409076a28591a4 box17503_11_gram748_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x809490a2905292a121a09580a940a28591a4 box17503_11_gram748_run16_eq (box17503_11_gram748_run24_eq)))

def box17503_11_gram748 : Tree 11 := .close 25 0x809490a2905292a121a09580a940a28591a49081408184a082a0a9409076a28591a470a46052408184a082a0a98050a8a081
private theorem box17503_11_gram748_checked : box17503_11_gram748.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram747_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram748_run (by decide +kernel)

private def box17503_11_gram749_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram747_right.bind (run row17503Orientation.signs 8 0xa0855042408184a042a0429654a392a121a0a98064804310a28591a49081408184a082a0a98053a89076a28591a460529081408154a082a0a980a31050a886a791a487a184a1a081a041a980))).map Grid.toRows)
private def box17503_11_gram749_run0 : Option (Grid 11) := box17503_11_gram749_run0Rows.map Grid.ofRows
private theorem box17503_11_gram749_run0_eq : (box17503_11_gram747_right.bind (run row17503Orientation.signs 8 0xa0855042408184a042a0429654a392a121a0a98064804310a28591a49081408184a082a0a98053a89076a28591a460529081408154a082a0a980a31050a886a791a487a184a1a081a041a980)) = box17503_11_gram749_run0 := by decide +kernel

private def box17503_11_gram749_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram749_run0.bind (run row17503Orientation.signs 8 0xa0855042408184a042a0429654a392a121a0a98064804310a28591a49081408184a082a0a98053a89076a28591a460529081408154a082a0a980a310))).map Grid.toRows)
private def box17503_11_gram749_run8 : Option (Grid 11) := box17503_11_gram749_run8Rows.map Grid.ofRows
private theorem box17503_11_gram749_run8_eq : (box17503_11_gram749_run0.bind (run row17503Orientation.signs 8 0xa0855042408184a042a0429654a392a121a0a98064804310a28591a49081408184a082a0a98053a89076a28591a460529081408154a082a0a980a310)) = box17503_11_gram749_run8 := by decide +kernel

private def box17503_11_gram749_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram749_run8.bind (run row17503Orientation.signs 8 0xa0855042408184a042a0429654a392a121a0a98064804310a28591a49081408184a082a0a98053a89076a285))).map Grid.toRows)
private def box17503_11_gram749_run16 : Option (Grid 11) := box17503_11_gram749_run16Rows.map Grid.ofRows
private theorem box17503_11_gram749_run16_eq : (box17503_11_gram749_run8.bind (run row17503Orientation.signs 8 0xa0855042408184a042a0429654a392a121a0a98064804310a28591a49081408184a082a0a98053a89076a285)) = box17503_11_gram749_run16 := by decide +kernel

private def box17503_11_gram749_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram749_run16.bind (run row17503Orientation.signs 8 0xa0855042408184a042a0429654a392a121a0a98064804310a28591a4))).map Grid.toRows)
private def box17503_11_gram749_run24 : Option (Grid 11) := box17503_11_gram749_run24Rows.map Grid.ofRows
private theorem box17503_11_gram749_run24_eq : (box17503_11_gram749_run16.bind (run row17503Orientation.signs 8 0xa0855042408184a042a0429654a392a121a0a98064804310a28591a4)) = box17503_11_gram749_run24 := by decide +kernel

private def box17503_11_gram749_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram749_run24.bind (run row17503Orientation.signs 6 0xa0855042408184a042a04296))).map Grid.toRows)
private def box17503_11_gram749_run32 : Option (Grid 11) := box17503_11_gram749_run32Rows.map Grid.ofRows
private theorem box17503_11_gram749_run32_eq : (box17503_11_gram749_run24.bind (run row17503Orientation.signs 6 0xa0855042408184a042a04296)) = box17503_11_gram749_run32 := by decide +kernel

private theorem box17503_11_gram749_run : box17503_11_gram747_right.bind (run row17503Orientation.signs 38 0xa0855042408184a042a0429654a392a121a0a98064804310a28591a49081408184a082a0a98053a89076a28591a460529081408154a082a0a980a31050a886a791a487a184a1a081a041a980) = box17503_11_gram749_run32 :=
  run_from_eq row17503Orientation.signs 8 30 0xa0855042408184a042a0429654a392a121a0a98064804310a28591a49081408184a082a0a98053a89076a28591a460529081408154a082a0a980a31050a886a791a487a184a1a081a041a980 box17503_11_gram749_run0_eq (run_from_eq row17503Orientation.signs 8 22 0xa0855042408184a042a0429654a392a121a0a98064804310a28591a49081408184a082a0a98053a89076a28591a460529081408154a082a0a980a310 box17503_11_gram749_run8_eq (run_from_eq row17503Orientation.signs 8 14 0xa0855042408184a042a0429654a392a121a0a98064804310a28591a49081408184a082a0a98053a89076a285 box17503_11_gram749_run16_eq (run_from_eq row17503Orientation.signs 8 6 0xa0855042408184a042a0429654a392a121a0a98064804310a28591a4 box17503_11_gram749_run24_eq (box17503_11_gram749_run32_eq))))

def box17503_11_gram749 : Tree 11 := .close 38 0xa0855042408184a042a0429654a392a121a0a98064804310a28591a49081408184a082a0a98053a89076a28591a460529081408154a082a0a980a31050a886a791a487a184a1a081a041a980
private theorem box17503_11_gram749_checked : box17503_11_gram749.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram747_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram749_run (by decide +kernel)

def box17503_11_gram747 : Tree 11 := .split 11 0x908191a4a9819781904191a4a9817081408187318031 1 10 (186899799350856) box17503_11_gram748 box17503_11_gram749
private theorem box17503_11_gram747_checked : box17503_11_gram747.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram746_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram747_run box17503_11_gram747_left_eq box17503_11_gram747_right_eq box17503_11_gram748_checked box17503_11_gram749_checked

private def box17503_11_gram750_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram746_right.bind (run row17503Orientation.signs 8 0x91a4a980908191a490a4408184a1a9818031))).map Grid.toRows)
private def box17503_11_gram750_run0 : Option (Grid 11) := box17503_11_gram750_run0Rows.map Grid.ofRows
private theorem box17503_11_gram750_run0_eq : (box17503_11_gram746_right.bind (run row17503Orientation.signs 8 0x91a4a980908191a490a4408184a1a9818031)) = box17503_11_gram750_run0 := by decide +kernel

private def box17503_11_gram750_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram750_run0.bind (run row17503Orientation.signs 1 0x91a4))).map Grid.toRows)
private def box17503_11_gram750_run8 : Option (Grid 11) := box17503_11_gram750_run8Rows.map Grid.ofRows
private theorem box17503_11_gram750_run8_eq : (box17503_11_gram750_run0.bind (run row17503Orientation.signs 1 0x91a4)) = box17503_11_gram750_run8 := by decide +kernel

private theorem box17503_11_gram750_run : box17503_11_gram746_right.bind (run row17503Orientation.signs 9 0x91a4a980908191a490a4408184a1a9818031) = box17503_11_gram750_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x91a4a980908191a490a4408184a1a9818031 box17503_11_gram750_run0_eq (box17503_11_gram750_run8_eq)

private def box17503_11_gram750_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram750_run8 0 0 1 10 (186899799350856) false).map Grid.toRows)
private def box17503_11_gram750_left : Option (Grid 11) := box17503_11_gram750_leftRows.map Grid.ofRows
private theorem box17503_11_gram750_left_eq : splitChild? row17503Orientation.signs box17503_11_gram750_run8 0 0 1 10 (186899799350856) false = box17503_11_gram750_left := by decide +kernel

private def box17503_11_gram750_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram750_run8 0 0 1 10 (186899799350856) true).map Grid.toRows)
private def box17503_11_gram750_right : Option (Grid 11) := box17503_11_gram750_rightRows.map Grid.ofRows
private theorem box17503_11_gram750_right_eq : splitChild? row17503Orientation.signs box17503_11_gram750_run8 0 0 1 10 (186899799350856) true = box17503_11_gram750_right := by decide +kernel

private def box17503_11_gram751_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram750_left.bind (run row17503Orientation.signs 2 0x87a19081))).map Grid.toRows)
private def box17503_11_gram751_run0 : Option (Grid 11) := box17503_11_gram751_run0Rows.map Grid.ofRows
private theorem box17503_11_gram751_run0_eq : (box17503_11_gram750_left.bind (run row17503Orientation.signs 2 0x87a19081)) = box17503_11_gram751_run0 := by decide +kernel

private theorem box17503_11_gram751_run : box17503_11_gram750_left.bind (run row17503Orientation.signs 2 0x87a19081) = box17503_11_gram751_run0 :=
  box17503_11_gram751_run0_eq

private def box17503_11_gram751_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram751_run0 0 0 8 10 (-112041907122223) false).map Grid.toRows)
private def box17503_11_gram751_left : Option (Grid 11) := box17503_11_gram751_leftRows.map Grid.ofRows
private theorem box17503_11_gram751_left_eq : splitChild? row17503Orientation.signs box17503_11_gram751_run0 0 0 8 10 (-112041907122223) false = box17503_11_gram751_left := by decide +kernel

private def box17503_11_gram751_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram751_run0 0 0 8 10 (-112041907122223) true).map Grid.toRows)
private def box17503_11_gram751_right : Option (Grid 11) := box17503_11_gram751_rightRows.map Grid.ofRows
private theorem box17503_11_gram751_right_eq : splitChild? row17503Orientation.signs box17503_11_gram751_run0 0 0 8 10 (-112041907122223) true = box17503_11_gram751_right := by decide +kernel

private def box17503_11_gram752_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram751_left.bind (run row17503Orientation.signs 8 0x6194648053a891a886a782a591a4718387a184a1a980))).map Grid.toRows)
private def box17503_11_gram752_run0 : Option (Grid 11) := box17503_11_gram752_run0Rows.map Grid.ofRows
private theorem box17503_11_gram752_run0_eq : (box17503_11_gram751_left.bind (run row17503Orientation.signs 8 0x6194648053a891a886a782a591a4718387a184a1a980)) = box17503_11_gram752_run0 := by decide +kernel

private def box17503_11_gram752_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram752_run0.bind (run row17503Orientation.signs 3 0x6194648053a8))).map Grid.toRows)
private def box17503_11_gram752_run8 : Option (Grid 11) := box17503_11_gram752_run8Rows.map Grid.ofRows
private theorem box17503_11_gram752_run8_eq : (box17503_11_gram752_run0.bind (run row17503Orientation.signs 3 0x6194648053a8)) = box17503_11_gram752_run8 := by decide +kernel

private theorem box17503_11_gram752_run : box17503_11_gram751_left.bind (run row17503Orientation.signs 11 0x6194648053a891a886a782a591a4718387a184a1a980) = box17503_11_gram752_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x6194648053a891a886a782a591a4718387a184a1a980 box17503_11_gram752_run0_eq (box17503_11_gram752_run8_eq)

private def box17503_11_gram752_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram752_run8 0 0 1 8 (90395700427646) false).map Grid.toRows)
private def box17503_11_gram752_left : Option (Grid 11) := box17503_11_gram752_leftRows.map Grid.ofRows
private theorem box17503_11_gram752_left_eq : splitChild? row17503Orientation.signs box17503_11_gram752_run8 0 0 1 8 (90395700427646) false = box17503_11_gram752_left := by decide +kernel

private def box17503_11_gram752_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram752_run8 0 0 1 8 (90395700427646) true).map Grid.toRows)
private def box17503_11_gram752_right : Option (Grid 11) := box17503_11_gram752_rightRows.map Grid.ofRows
private theorem box17503_11_gram752_right_eq : splitChild? row17503Orientation.signs box17503_11_gram752_run8 0 0 1 8 (90395700427646) true = box17503_11_gram752_right := by decide +kernel

private def box17503_11_gram753_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram752_left.bind (run row17503Orientation.signs 8 0x90626052927121802150652050a85198608495a384a19781a3819381a0819081408186718031))).map Grid.toRows)
private def box17503_11_gram753_run0 : Option (Grid 11) := box17503_11_gram753_run0Rows.map Grid.ofRows
private theorem box17503_11_gram753_run0_eq : (box17503_11_gram752_left.bind (run row17503Orientation.signs 8 0x90626052927121802150652050a85198608495a384a19781a3819381a0819081408186718031)) = box17503_11_gram753_run0 := by decide +kernel

private def box17503_11_gram753_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram753_run0.bind (run row17503Orientation.signs 8 0x90626052927121802150652050a85198608495a384a1))).map Grid.toRows)
private def box17503_11_gram753_run8 : Option (Grid 11) := box17503_11_gram753_run8Rows.map Grid.ofRows
private theorem box17503_11_gram753_run8_eq : (box17503_11_gram753_run0.bind (run row17503Orientation.signs 8 0x90626052927121802150652050a85198608495a384a1)) = box17503_11_gram753_run8 := by decide +kernel

private def box17503_11_gram753_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram753_run8.bind (run row17503Orientation.signs 3 0x906260529271))).map Grid.toRows)
private def box17503_11_gram753_run16 : Option (Grid 11) := box17503_11_gram753_run16Rows.map Grid.ofRows
private theorem box17503_11_gram753_run16_eq : (box17503_11_gram753_run8.bind (run row17503Orientation.signs 3 0x906260529271)) = box17503_11_gram753_run16 := by decide +kernel

private theorem box17503_11_gram753_run : box17503_11_gram752_left.bind (run row17503Orientation.signs 19 0x90626052927121802150652050a85198608495a384a19781a3819381a0819081408186718031) = box17503_11_gram753_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x90626052927121802150652050a85198608495a384a19781a3819381a0819081408186718031 box17503_11_gram753_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x90626052927121802150652050a85198608495a384a1 box17503_11_gram753_run8_eq (box17503_11_gram753_run16_eq))

def box17503_11_gram753 : Tree 11 := .close 19 0x90626052927121802150652050a85198608495a384a19781a3819381a0819081408186718031
private theorem box17503_11_gram753_checked : box17503_11_gram753.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram752_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram753_run (by decide +kernel)

private def box17503_11_gram754_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram752_right.bind (run row17503Orientation.signs 8 0x906260529081927121802150652050a8519891a4608495a3718387a184a1a9819781a3819381a0814081867180318490))).map Grid.toRows)
private def box17503_11_gram754_run0 : Option (Grid 11) := box17503_11_gram754_run0Rows.map Grid.ofRows
private theorem box17503_11_gram754_run0_eq : (box17503_11_gram752_right.bind (run row17503Orientation.signs 8 0x906260529081927121802150652050a8519891a4608495a3718387a184a1a9819781a3819381a0814081867180318490)) = box17503_11_gram754_run0 := by decide +kernel

private def box17503_11_gram754_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram754_run0.bind (run row17503Orientation.signs 8 0x906260529081927121802150652050a8519891a4608495a3718387a184a1a981))).map Grid.toRows)
private def box17503_11_gram754_run8 : Option (Grid 11) := box17503_11_gram754_run8Rows.map Grid.ofRows
private theorem box17503_11_gram754_run8_eq : (box17503_11_gram754_run0.bind (run row17503Orientation.signs 8 0x906260529081927121802150652050a8519891a4608495a3718387a184a1a981)) = box17503_11_gram754_run8 := by decide +kernel

private def box17503_11_gram754_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram754_run8.bind (run row17503Orientation.signs 8 0x906260529081927121802150652050a8))).map Grid.toRows)
private def box17503_11_gram754_run16 : Option (Grid 11) := box17503_11_gram754_run16Rows.map Grid.ofRows
private theorem box17503_11_gram754_run16_eq : (box17503_11_gram754_run8.bind (run row17503Orientation.signs 8 0x906260529081927121802150652050a8)) = box17503_11_gram754_run16 := by decide +kernel

private theorem box17503_11_gram754_run : box17503_11_gram752_right.bind (run row17503Orientation.signs 24 0x906260529081927121802150652050a8519891a4608495a3718387a184a1a9819781a3819381a0814081867180318490) = box17503_11_gram754_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x906260529081927121802150652050a8519891a4608495a3718387a184a1a9819781a3819381a0814081867180318490 box17503_11_gram754_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x906260529081927121802150652050a8519891a4608495a3718387a184a1a981 box17503_11_gram754_run8_eq (box17503_11_gram754_run16_eq))

def box17503_11_gram754 : Tree 11 := .close 24 0x906260529081927121802150652050a8519891a4608495a3718387a184a1a9819781a3819381a0814081867180318490
private theorem box17503_11_gram754_checked : box17503_11_gram754.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram752_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram754_run (by decide +kernel)

def box17503_11_gram752 : Tree 11 := .split 11 0x6194648053a891a886a782a591a4718387a184a1a980 1 8 (90395700427646) box17503_11_gram753 box17503_11_gram754
private theorem box17503_11_gram752_checked : box17503_11_gram752.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram751_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram752_run box17503_11_gram752_left_eq box17503_11_gram752_right_eq box17503_11_gram753_checked box17503_11_gram754_checked

private def box17503_11_gram755_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram751_right.bind (run row17503Orientation.signs 8 0xa14221a0a2404296a28592a121a082404296a285928582a042a095806480a28560529081408182a0a25091a850a886a791a484a1a081a980))).map Grid.toRows)
private def box17503_11_gram755_run0 : Option (Grid 11) := box17503_11_gram755_run0Rows.map Grid.ofRows
private theorem box17503_11_gram755_run0_eq : (box17503_11_gram751_right.bind (run row17503Orientation.signs 8 0xa14221a0a2404296a28592a121a082404296a285928582a042a095806480a28560529081408182a0a25091a850a886a791a484a1a081a980)) = box17503_11_gram755_run0 := by decide +kernel

private def box17503_11_gram755_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram755_run0.bind (run row17503Orientation.signs 8 0xa14221a0a2404296a28592a121a082404296a285928582a042a095806480a28560529081408182a0))).map Grid.toRows)
private def box17503_11_gram755_run8 : Option (Grid 11) := box17503_11_gram755_run8Rows.map Grid.ofRows
private theorem box17503_11_gram755_run8_eq : (box17503_11_gram755_run0.bind (run row17503Orientation.signs 8 0xa14221a0a2404296a28592a121a082404296a285928582a042a095806480a28560529081408182a0)) = box17503_11_gram755_run8 := by decide +kernel

private def box17503_11_gram755_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram755_run8.bind (run row17503Orientation.signs 8 0xa14221a0a2404296a28592a121a082404296a285928582a0))).map Grid.toRows)
private def box17503_11_gram755_run16 : Option (Grid 11) := box17503_11_gram755_run16Rows.map Grid.ofRows
private theorem box17503_11_gram755_run16_eq : (box17503_11_gram755_run8.bind (run row17503Orientation.signs 8 0xa14221a0a2404296a28592a121a082404296a285928582a0)) = box17503_11_gram755_run16 := by decide +kernel

private def box17503_11_gram755_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram755_run16.bind (run row17503Orientation.signs 4 0xa14221a0a2404296))).map Grid.toRows)
private def box17503_11_gram755_run24 : Option (Grid 11) := box17503_11_gram755_run24Rows.map Grid.ofRows
private theorem box17503_11_gram755_run24_eq : (box17503_11_gram755_run16.bind (run row17503Orientation.signs 4 0xa14221a0a2404296)) = box17503_11_gram755_run24 := by decide +kernel

private theorem box17503_11_gram755_run : box17503_11_gram751_right.bind (run row17503Orientation.signs 28 0xa14221a0a2404296a28592a121a082404296a285928582a042a095806480a28560529081408182a0a25091a850a886a791a484a1a081a980) = box17503_11_gram755_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0xa14221a0a2404296a28592a121a082404296a285928582a042a095806480a28560529081408182a0a25091a850a886a791a484a1a081a980 box17503_11_gram755_run0_eq (run_from_eq row17503Orientation.signs 8 12 0xa14221a0a2404296a28592a121a082404296a285928582a042a095806480a28560529081408182a0 box17503_11_gram755_run8_eq (run_from_eq row17503Orientation.signs 8 4 0xa14221a0a2404296a28592a121a082404296a285928582a0 box17503_11_gram755_run16_eq (box17503_11_gram755_run24_eq)))

def box17503_11_gram755 : Tree 11 := .close 28 0xa14221a0a2404296a28592a121a082404296a285928582a042a095806480a28560529081408182a0a25091a850a886a791a484a1a081a980
private theorem box17503_11_gram755_checked : box17503_11_gram755.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram751_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram755_run (by decide +kernel)

def box17503_11_gram751 : Tree 11 := .split 2 0x87a19081 8 10 (-112041907122223) box17503_11_gram752 box17503_11_gram755
private theorem box17503_11_gram751_checked : box17503_11_gram751.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram750_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram751_run box17503_11_gram751_left_eq box17503_11_gram751_right_eq box17503_11_gram752_checked box17503_11_gram755_checked

private def box17503_11_gram756_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram750_right.bind (run row17503Orientation.signs 8 0xa0855042408142a084904296a28554a3906290819271648053a891a46084605254a1978143814081a37182a0a98050a886a751a4718387a184a19081a041a0318490))).map Grid.toRows)
private def box17503_11_gram756_run0 : Option (Grid 11) := box17503_11_gram756_run0Rows.map Grid.ofRows
private theorem box17503_11_gram756_run0_eq : (box17503_11_gram750_right.bind (run row17503Orientation.signs 8 0xa0855042408142a084904296a28554a3906290819271648053a891a46084605254a1978143814081a37182a0a98050a886a751a4718387a184a19081a041a0318490)) = box17503_11_gram756_run0 := by decide +kernel

private def box17503_11_gram756_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram756_run0.bind (run row17503Orientation.signs 8 0xa0855042408142a084904296a28554a3906290819271648053a891a46084605254a1978143814081a37182a0a98050a886a7))).map Grid.toRows)
private def box17503_11_gram756_run8 : Option (Grid 11) := box17503_11_gram756_run8Rows.map Grid.ofRows
private theorem box17503_11_gram756_run8_eq : (box17503_11_gram756_run0.bind (run row17503Orientation.signs 8 0xa0855042408142a084904296a28554a3906290819271648053a891a46084605254a1978143814081a37182a0a98050a886a7)) = box17503_11_gram756_run8 := by decide +kernel

private def box17503_11_gram756_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram756_run8.bind (run row17503Orientation.signs 8 0xa0855042408142a084904296a28554a3906290819271648053a891a46084605254a1))).map Grid.toRows)
private def box17503_11_gram756_run16 : Option (Grid 11) := box17503_11_gram756_run16Rows.map Grid.ofRows
private theorem box17503_11_gram756_run16_eq : (box17503_11_gram756_run8.bind (run row17503Orientation.signs 8 0xa0855042408142a084904296a28554a3906290819271648053a891a46084605254a1)) = box17503_11_gram756_run16 := by decide +kernel

private def box17503_11_gram756_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram756_run16.bind (run row17503Orientation.signs 8 0xa0855042408142a084904296a28554a39062))).map Grid.toRows)
private def box17503_11_gram756_run24 : Option (Grid 11) := box17503_11_gram756_run24Rows.map Grid.ofRows
private theorem box17503_11_gram756_run24_eq : (box17503_11_gram756_run16.bind (run row17503Orientation.signs 8 0xa0855042408142a084904296a28554a39062)) = box17503_11_gram756_run24 := by decide +kernel

private def box17503_11_gram756_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram756_run24.bind (run row17503Orientation.signs 1 0xa085))).map Grid.toRows)
private def box17503_11_gram756_run32 : Option (Grid 11) := box17503_11_gram756_run32Rows.map Grid.ofRows
private theorem box17503_11_gram756_run32_eq : (box17503_11_gram756_run24.bind (run row17503Orientation.signs 1 0xa085)) = box17503_11_gram756_run32 := by decide +kernel

private theorem box17503_11_gram756_run : box17503_11_gram750_right.bind (run row17503Orientation.signs 33 0xa0855042408142a084904296a28554a3906290819271648053a891a46084605254a1978143814081a37182a0a98050a886a751a4718387a184a19081a041a0318490) = box17503_11_gram756_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0xa0855042408142a084904296a28554a3906290819271648053a891a46084605254a1978143814081a37182a0a98050a886a751a4718387a184a19081a041a0318490 box17503_11_gram756_run0_eq (run_from_eq row17503Orientation.signs 8 17 0xa0855042408142a084904296a28554a3906290819271648053a891a46084605254a1978143814081a37182a0a98050a886a7 box17503_11_gram756_run8_eq (run_from_eq row17503Orientation.signs 8 9 0xa0855042408142a084904296a28554a3906290819271648053a891a46084605254a1 box17503_11_gram756_run16_eq (run_from_eq row17503Orientation.signs 8 1 0xa0855042408142a084904296a28554a39062 box17503_11_gram756_run24_eq (box17503_11_gram756_run32_eq))))

def box17503_11_gram756 : Tree 11 := .close 33 0xa0855042408142a084904296a28554a3906290819271648053a891a46084605254a1978143814081a37182a0a98050a886a751a4718387a184a19081a041a0318490
private theorem box17503_11_gram756_checked : box17503_11_gram756.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram750_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram756_run (by decide +kernel)

def box17503_11_gram750 : Tree 11 := .split 9 0x91a4a980908191a490a4408184a1a9818031 1 10 (186899799350856) box17503_11_gram751 box17503_11_gram756
private theorem box17503_11_gram750_checked : box17503_11_gram750.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram746_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram750_run box17503_11_gram750_left_eq box17503_11_gram750_right_eq box17503_11_gram751_checked box17503_11_gram756_checked

def box17503_11_gram746 : Tree 11 := .split 5 0x91a4a98191a4a98191a4 1 8 (78286765506018) box17503_11_gram747 box17503_11_gram750
private theorem box17503_11_gram746_checked : box17503_11_gram746.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram738_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram746_run box17503_11_gram746_left_eq box17503_11_gram746_right_eq box17503_11_gram747_checked box17503_11_gram750_checked

def box17503_11_gram738 : Tree 11 := .split 4 0x84a1a341a041a031 8 10 (-124518222493662) box17503_11_gram739 box17503_11_gram746
theorem box17503_11_gram738_checked : box17503_11_gram738.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram710_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram738_run box17503_11_gram738_left_eq box17503_11_gram738_right_eq box17503_11_gram739_checked box17503_11_gram746_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
