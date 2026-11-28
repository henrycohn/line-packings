module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box02.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box02.Bounds

/-! # Gram checks for row 17503 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_2_gram858_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram824_right.bind (run row17503Orientation.signs 1 0xa041))).map Grid.toRows)
private def box17503_2_gram858_run0 : Option (Grid 11) := box17503_2_gram858_run0Rows.map Grid.ofRows
private theorem box17503_2_gram858_run0_eq : (box17503_2_gram824_right.bind (run row17503Orientation.signs 1 0xa041)) = box17503_2_gram858_run0 := by decide +kernel

private theorem box17503_2_gram858_run : box17503_2_gram824_right.bind (run row17503Orientation.signs 1 0xa041) = box17503_2_gram858_run0 :=
  box17503_2_gram858_run0_eq

private def box17503_2_gram858_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram858_run0 0 0 8 10 (-66392500394355) false).map Grid.toRows)
private def box17503_2_gram858_left : Option (Grid 11) := box17503_2_gram858_leftRows.map Grid.ofRows
private theorem box17503_2_gram858_left_eq : splitChild? row17503Orientation.signs box17503_2_gram858_run0 0 0 8 10 (-66392500394355) false = box17503_2_gram858_left := by decide +kernel

private def box17503_2_gram858_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram858_run0 0 0 8 10 (-66392500394355) true).map Grid.toRows)
private def box17503_2_gram858_right : Option (Grid 11) := box17503_2_gram858_rightRows.map Grid.ofRows
private theorem box17503_2_gram858_right_eq : splitChild? row17503Orientation.signs box17503_2_gram858_run0 0 0 8 10 (-66392500394355) true = box17503_2_gram858_right := by decide +kernel

private theorem box17503_2_gram859_run : box17503_2_gram858_left.bind (run row17503Orientation.signs 0 0x0) = box17503_2_gram858_left :=
  run_from_zero row17503Orientation.signs 0 box17503_2_gram858_left

private def box17503_2_gram859_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram858_left 0 0 1 8 (120579426961502) false).map Grid.toRows)
private def box17503_2_gram859_left : Option (Grid 11) := box17503_2_gram859_leftRows.map Grid.ofRows
private theorem box17503_2_gram859_left_eq : splitChild? row17503Orientation.signs box17503_2_gram858_left 0 0 1 8 (120579426961502) false = box17503_2_gram859_left := by decide +kernel

private def box17503_2_gram859_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram858_left 0 0 1 8 (120579426961502) true).map Grid.toRows)
private def box17503_2_gram859_right : Option (Grid 11) := box17503_2_gram859_rightRows.map Grid.ofRows
private theorem box17503_2_gram859_right_eq : splitChild? row17503Orientation.signs box17503_2_gram858_left 0 0 1 8 (120579426961502) true = box17503_2_gram859_right := by decide +kernel

private def box17503_2_gram860_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram859_left.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_2_gram860_run0 : Option (Grid 11) := box17503_2_gram860_run0Rows.map Grid.ofRows
private theorem box17503_2_gram860_run0_eq : (box17503_2_gram859_left.bind (run row17503Orientation.signs 1 0x8031)) = box17503_2_gram860_run0 := by decide +kernel

private theorem box17503_2_gram860_run : box17503_2_gram859_left.bind (run row17503Orientation.signs 1 0x8031) = box17503_2_gram860_run0 :=
  box17503_2_gram860_run0_eq

private def box17503_2_gram860_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram860_run0 0 0 1 10 (182595846254938) false).map Grid.toRows)
private def box17503_2_gram860_left : Option (Grid 11) := box17503_2_gram860_leftRows.map Grid.ofRows
private theorem box17503_2_gram860_left_eq : splitChild? row17503Orientation.signs box17503_2_gram860_run0 0 0 1 10 (182595846254938) false = box17503_2_gram860_left := by decide +kernel

private def box17503_2_gram860_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram860_run0 0 0 1 10 (182595846254938) true).map Grid.toRows)
private def box17503_2_gram860_right : Option (Grid 11) := box17503_2_gram860_rightRows.map Grid.ofRows
private theorem box17503_2_gram860_right_eq : splitChild? row17503Orientation.signs box17503_2_gram860_run0 0 0 1 10 (182595846254938) true = box17503_2_gram860_right := by decide +kernel

private def box17503_2_gram861_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram860_left.bind (run row17503Orientation.signs 8 0x82a0a28551a4605254a182a0a25050a851a4a081))).map Grid.toRows)
private def box17503_2_gram861_run0 : Option (Grid 11) := box17503_2_gram861_run0Rows.map Grid.ofRows
private theorem box17503_2_gram861_run0_eq : (box17503_2_gram860_left.bind (run row17503Orientation.signs 8 0x82a0a28551a4605254a182a0a25050a851a4a081)) = box17503_2_gram861_run0 := by decide +kernel

private def box17503_2_gram861_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram861_run0.bind (run row17503Orientation.signs 2 0x82a0a285))).map Grid.toRows)
private def box17503_2_gram861_run8 : Option (Grid 11) := box17503_2_gram861_run8Rows.map Grid.ofRows
private theorem box17503_2_gram861_run8_eq : (box17503_2_gram861_run0.bind (run row17503Orientation.signs 2 0x82a0a285)) = box17503_2_gram861_run8 := by decide +kernel

private theorem box17503_2_gram861_run : box17503_2_gram860_left.bind (run row17503Orientation.signs 10 0x82a0a28551a4605254a182a0a25050a851a4a081) = box17503_2_gram861_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x82a0a28551a4605254a182a0a25050a851a4a081 box17503_2_gram861_run0_eq (box17503_2_gram861_run8_eq)

private def box17503_2_gram861_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram861_run8 0 0 8 10 (-79303983267753) false).map Grid.toRows)
private def box17503_2_gram861_left : Option (Grid 11) := box17503_2_gram861_leftRows.map Grid.ofRows
private theorem box17503_2_gram861_left_eq : splitChild? row17503Orientation.signs box17503_2_gram861_run8 0 0 8 10 (-79303983267753) false = box17503_2_gram861_left := by decide +kernel

private def box17503_2_gram861_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram861_run8 0 0 8 10 (-79303983267753) true).map Grid.toRows)
private def box17503_2_gram861_right : Option (Grid 11) := box17503_2_gram861_rightRows.map Grid.ofRows
private theorem box17503_2_gram861_right_eq : splitChild? row17503Orientation.signs box17503_2_gram861_run8 0 0 8 10 (-79303983267753) true = box17503_2_gram861_right := by decide +kernel

private def box17503_2_gram862_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram861_left.bind (run row17503Orientation.signs 8 0x928591a49543a981938154a1438121a053a851a8a28591a484a1a381))).map Grid.toRows)
private def box17503_2_gram862_run0 : Option (Grid 11) := box17503_2_gram862_run0Rows.map Grid.ofRows
private theorem box17503_2_gram862_run0_eq : (box17503_2_gram861_left.bind (run row17503Orientation.signs 8 0x928591a49543a981938154a1438121a053a851a8a28591a484a1a381)) = box17503_2_gram862_run0 := by decide +kernel

private def box17503_2_gram862_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram862_run0.bind (run row17503Orientation.signs 6 0x928591a49543a981938154a1))).map Grid.toRows)
private def box17503_2_gram862_run8 : Option (Grid 11) := box17503_2_gram862_run8Rows.map Grid.ofRows
private theorem box17503_2_gram862_run8_eq : (box17503_2_gram862_run0.bind (run row17503Orientation.signs 6 0x928591a49543a981938154a1)) = box17503_2_gram862_run8 := by decide +kernel

private theorem box17503_2_gram862_run : box17503_2_gram861_left.bind (run row17503Orientation.signs 14 0x928591a49543a981938154a1438121a053a851a8a28591a484a1a381) = box17503_2_gram862_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x928591a49543a981938154a1438121a053a851a8a28591a484a1a381 box17503_2_gram862_run0_eq (box17503_2_gram862_run8_eq)

private def box17503_2_gram862_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram862_run8 0 0 1 8 (108091443267029) false).map Grid.toRows)
private def box17503_2_gram862_left : Option (Grid 11) := box17503_2_gram862_leftRows.map Grid.ofRows
private theorem box17503_2_gram862_left_eq : splitChild? row17503Orientation.signs box17503_2_gram862_run8 0 0 1 8 (108091443267029) false = box17503_2_gram862_left := by decide +kernel

private def box17503_2_gram862_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram862_run8 0 0 1 8 (108091443267029) true).map Grid.toRows)
private def box17503_2_gram862_right : Option (Grid 11) := box17503_2_gram862_rightRows.map Grid.ofRows
private theorem box17503_2_gram862_right_eq : splitChild? row17503Orientation.signs box17503_2_gram862_run8 0 0 1 8 (108091443267029) true = box17503_2_gram862_right := by decide +kernel

private def box17503_2_gram863_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram862_left.bind (run row17503Orientation.signs 8 0x905292a19081a94121a09180a9209184908492a39083a9439543906284a140a1a981a38193814381a0818031))).map Grid.toRows)
private def box17503_2_gram863_run0 : Option (Grid 11) := box17503_2_gram863_run0Rows.map Grid.ofRows
private theorem box17503_2_gram863_run0_eq : (box17503_2_gram862_left.bind (run row17503Orientation.signs 8 0x905292a19081a94121a09180a9209184908492a39083a9439543906284a140a1a981a38193814381a0818031)) = box17503_2_gram863_run0 := by decide +kernel

private def box17503_2_gram863_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram863_run0.bind (run row17503Orientation.signs 8 0x905292a19081a94121a09180a9209184908492a39083a94395439062))).map Grid.toRows)
private def box17503_2_gram863_run8 : Option (Grid 11) := box17503_2_gram863_run8Rows.map Grid.ofRows
private theorem box17503_2_gram863_run8_eq : (box17503_2_gram863_run0.bind (run row17503Orientation.signs 8 0x905292a19081a94121a09180a9209184908492a39083a94395439062)) = box17503_2_gram863_run8 := by decide +kernel

private def box17503_2_gram863_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram863_run8.bind (run row17503Orientation.signs 6 0x905292a19081a94121a09180))).map Grid.toRows)
private def box17503_2_gram863_run16 : Option (Grid 11) := box17503_2_gram863_run16Rows.map Grid.ofRows
private theorem box17503_2_gram863_run16_eq : (box17503_2_gram863_run8.bind (run row17503Orientation.signs 6 0x905292a19081a94121a09180)) = box17503_2_gram863_run16 := by decide +kernel

private theorem box17503_2_gram863_run : box17503_2_gram862_left.bind (run row17503Orientation.signs 22 0x905292a19081a94121a09180a9209184908492a39083a9439543906284a140a1a981a38193814381a0818031) = box17503_2_gram863_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x905292a19081a94121a09180a9209184908492a39083a9439543906284a140a1a981a38193814381a0818031 box17503_2_gram863_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x905292a19081a94121a09180a9209184908492a39083a94395439062 box17503_2_gram863_run8_eq (box17503_2_gram863_run16_eq))

def box17503_2_gram863 : Tree 11 := .close 22 0x905292a19081a94121a09180a9209184908492a39083a9439543906284a140a1a981a38193814381a0818031
private theorem box17503_2_gram863_checked : box17503_2_gram863.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram862_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram863_run (by decide +kernel)

private def box17503_2_gram864_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram862_right.bind (run row17503Orientation.signs 8 0x905292a1908191802130321032a921a993a891a8a98591a490849083a9439543906284a1a981a3819381438140818031))).map Grid.toRows)
private def box17503_2_gram864_run0 : Option (Grid 11) := box17503_2_gram864_run0Rows.map Grid.ofRows
private theorem box17503_2_gram864_run0_eq : (box17503_2_gram862_right.bind (run row17503Orientation.signs 8 0x905292a1908191802130321032a921a993a891a8a98591a490849083a9439543906284a1a981a3819381438140818031)) = box17503_2_gram864_run0 := by decide +kernel

private def box17503_2_gram864_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram864_run0.bind (run row17503Orientation.signs 8 0x905292a1908191802130321032a921a993a891a8a98591a490849083a9439543))).map Grid.toRows)
private def box17503_2_gram864_run8 : Option (Grid 11) := box17503_2_gram864_run8Rows.map Grid.ofRows
private theorem box17503_2_gram864_run8_eq : (box17503_2_gram864_run0.bind (run row17503Orientation.signs 8 0x905292a1908191802130321032a921a993a891a8a98591a490849083a9439543)) = box17503_2_gram864_run8 := by decide +kernel

private def box17503_2_gram864_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram864_run8.bind (run row17503Orientation.signs 8 0x905292a1908191802130321032a921a9))).map Grid.toRows)
private def box17503_2_gram864_run16 : Option (Grid 11) := box17503_2_gram864_run16Rows.map Grid.ofRows
private theorem box17503_2_gram864_run16_eq : (box17503_2_gram864_run8.bind (run row17503Orientation.signs 8 0x905292a1908191802130321032a921a9)) = box17503_2_gram864_run16 := by decide +kernel

private theorem box17503_2_gram864_run : box17503_2_gram862_right.bind (run row17503Orientation.signs 24 0x905292a1908191802130321032a921a993a891a8a98591a490849083a9439543906284a1a981a3819381438140818031) = box17503_2_gram864_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x905292a1908191802130321032a921a993a891a8a98591a490849083a9439543906284a1a981a3819381438140818031 box17503_2_gram864_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x905292a1908191802130321032a921a993a891a8a98591a490849083a9439543 box17503_2_gram864_run8_eq (box17503_2_gram864_run16_eq))

def box17503_2_gram864 : Tree 11 := .close 24 0x905292a1908191802130321032a921a993a891a8a98591a490849083a9439543906284a1a981a3819381438140818031
private theorem box17503_2_gram864_checked : box17503_2_gram864.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram862_right = true :=
  Tree.checkToFrom_close_eq box17503_2_gram864_run (by decide +kernel)

def box17503_2_gram862 : Tree 11 := .split 14 0x928591a49543a981938154a1438121a053a851a8a28591a484a1a381 1 8 (108091443267029) box17503_2_gram863 box17503_2_gram864
private theorem box17503_2_gram862_checked : box17503_2_gram862.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram861_left = true :=
  Tree.checkToFrom_split_eq box17503_2_gram862_run box17503_2_gram862_left_eq box17503_2_gram862_right_eq box17503_2_gram863_checked box17503_2_gram864_checked

private def box17503_2_gram865_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram861_right.bind (run row17503Orientation.signs 8 0x8410409890529285954354a193814381904182a0431053a851a8918484a140a1a381a081))).map Grid.toRows)
private def box17503_2_gram865_run0 : Option (Grid 11) := box17503_2_gram865_run0Rows.map Grid.ofRows
private theorem box17503_2_gram865_run0_eq : (box17503_2_gram861_right.bind (run row17503Orientation.signs 8 0x8410409890529285954354a193814381904182a0431053a851a8918484a140a1a381a081)) = box17503_2_gram865_run0 := by decide +kernel

private def box17503_2_gram865_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram865_run0.bind (run row17503Orientation.signs 8 0x8410409890529285954354a193814381904182a0))).map Grid.toRows)
private def box17503_2_gram865_run8 : Option (Grid 11) := box17503_2_gram865_run8Rows.map Grid.ofRows
private theorem box17503_2_gram865_run8_eq : (box17503_2_gram865_run0.bind (run row17503Orientation.signs 8 0x8410409890529285954354a193814381904182a0)) = box17503_2_gram865_run8 := by decide +kernel

private def box17503_2_gram865_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram865_run8.bind (run row17503Orientation.signs 2 0x84104098))).map Grid.toRows)
private def box17503_2_gram865_run16 : Option (Grid 11) := box17503_2_gram865_run16Rows.map Grid.ofRows
private theorem box17503_2_gram865_run16_eq : (box17503_2_gram865_run8.bind (run row17503Orientation.signs 2 0x84104098)) = box17503_2_gram865_run16 := by decide +kernel

private theorem box17503_2_gram865_run : box17503_2_gram861_right.bind (run row17503Orientation.signs 18 0x8410409890529285954354a193814381904182a0431053a851a8918484a140a1a381a081) = box17503_2_gram865_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x8410409890529285954354a193814381904182a0431053a851a8918484a140a1a381a081 box17503_2_gram865_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x8410409890529285954354a193814381904182a0 box17503_2_gram865_run8_eq (box17503_2_gram865_run16_eq))

def box17503_2_gram865 : Tree 11 := .close 18 0x8410409890529285954354a193814381904182a0431053a851a8918484a140a1a381a081
private theorem box17503_2_gram865_checked : box17503_2_gram865.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram861_right = true :=
  Tree.checkToFrom_close_eq box17503_2_gram865_run (by decide +kernel)

def box17503_2_gram861 : Tree 11 := .split 10 0x82a0a28551a4605254a182a0a25050a851a4a081 8 10 (-79303983267753) box17503_2_gram862 box17503_2_gram865
private theorem box17503_2_gram861_checked : box17503_2_gram861.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram860_left = true :=
  Tree.checkToFrom_split_eq box17503_2_gram861_run box17503_2_gram861_left_eq box17503_2_gram861_right_eq box17503_2_gram862_checked box17503_2_gram865_checked

private def box17503_2_gram866_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram860_right.bind (run row17503Orientation.signs 8 0x91a451a454a151a454a151a851a4a041))).map Grid.toRows)
private def box17503_2_gram866_run0 : Option (Grid 11) := box17503_2_gram866_run0Rows.map Grid.ofRows
private theorem box17503_2_gram866_run0_eq : (box17503_2_gram860_right.bind (run row17503Orientation.signs 8 0x91a451a454a151a454a151a851a4a041)) = box17503_2_gram866_run0 := by decide +kernel

private theorem box17503_2_gram866_run : box17503_2_gram860_right.bind (run row17503Orientation.signs 8 0x91a451a454a151a454a151a851a4a041) = box17503_2_gram866_run0 :=
  box17503_2_gram866_run0_eq

private def box17503_2_gram866_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram866_run0 0 0 8 10 (-79303983267753) false).map Grid.toRows)
private def box17503_2_gram866_left : Option (Grid 11) := box17503_2_gram866_leftRows.map Grid.ofRows
private theorem box17503_2_gram866_left_eq : splitChild? row17503Orientation.signs box17503_2_gram866_run0 0 0 8 10 (-79303983267753) false = box17503_2_gram866_left := by decide +kernel

private def box17503_2_gram866_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram866_run0 0 0 8 10 (-79303983267753) true).map Grid.toRows)
private def box17503_2_gram866_right : Option (Grid 11) := box17503_2_gram866_rightRows.map Grid.ofRows
private theorem box17503_2_gram866_right_eq : splitChild? row17503Orientation.signs box17503_2_gram866_run0 0 0 8 10 (-79303983267753) true = box17503_2_gram866_right := by decide +kernel

private def box17503_2_gram867_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram866_left.bind (run row17503Orientation.signs 8 0x903191a4a98153a891a484a150a1a981a3819381))).map Grid.toRows)
private def box17503_2_gram867_run0 : Option (Grid 11) := box17503_2_gram867_run0Rows.map Grid.ofRows
private theorem box17503_2_gram867_run0_eq : (box17503_2_gram866_left.bind (run row17503Orientation.signs 8 0x903191a4a98153a891a484a150a1a981a3819381)) = box17503_2_gram867_run0 := by decide +kernel

private def box17503_2_gram867_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram867_run0.bind (run row17503Orientation.signs 2 0x903191a4))).map Grid.toRows)
private def box17503_2_gram867_run8 : Option (Grid 11) := box17503_2_gram867_run8Rows.map Grid.ofRows
private theorem box17503_2_gram867_run8_eq : (box17503_2_gram867_run0.bind (run row17503Orientation.signs 2 0x903191a4)) = box17503_2_gram867_run8 := by decide +kernel

private theorem box17503_2_gram867_run : box17503_2_gram866_left.bind (run row17503Orientation.signs 10 0x903191a4a98153a891a484a150a1a981a3819381) = box17503_2_gram867_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x903191a4a98153a891a484a150a1a981a3819381 box17503_2_gram867_run0_eq (box17503_2_gram867_run8_eq)

private def box17503_2_gram867_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram867_run8 0 0 1 8 (108091443267029) false).map Grid.toRows)
private def box17503_2_gram867_left : Option (Grid 11) := box17503_2_gram867_leftRows.map Grid.ofRows
private theorem box17503_2_gram867_left_eq : splitChild? row17503Orientation.signs box17503_2_gram867_run8 0 0 1 8 (108091443267029) false = box17503_2_gram867_left := by decide +kernel

private def box17503_2_gram867_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram867_run8 0 0 1 8 (108091443267029) true).map Grid.toRows)
private def box17503_2_gram867_right : Option (Grid 11) := box17503_2_gram867_rightRows.map Grid.ofRows
private theorem box17503_2_gram867_right_eq : splitChild? row17503Orientation.signs box17503_2_gram867_run8 0 0 1 8 (108091443267029) true = box17503_2_gram867_right := by decide +kernel

private def box17503_2_gram868_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram867_left.bind (run row17503Orientation.signs 8 0x321032a921a993a8a285928591a482a0a250215050a85198a98595a3a943a38193814381a0818031))).map Grid.toRows)
private def box17503_2_gram868_run0 : Option (Grid 11) := box17503_2_gram868_run0Rows.map Grid.ofRows
private theorem box17503_2_gram868_run0_eq : (box17503_2_gram867_left.bind (run row17503Orientation.signs 8 0x321032a921a993a8a285928591a482a0a250215050a85198a98595a3a943a38193814381a0818031)) = box17503_2_gram868_run0 := by decide +kernel

private def box17503_2_gram868_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram868_run0.bind (run row17503Orientation.signs 8 0x321032a921a993a8a285928591a482a0a250215050a85198))).map Grid.toRows)
private def box17503_2_gram868_run8 : Option (Grid 11) := box17503_2_gram868_run8Rows.map Grid.ofRows
private theorem box17503_2_gram868_run8_eq : (box17503_2_gram868_run0.bind (run row17503Orientation.signs 8 0x321032a921a993a8a285928591a482a0a250215050a85198)) = box17503_2_gram868_run8 := by decide +kernel

private def box17503_2_gram868_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram868_run8.bind (run row17503Orientation.signs 4 0x321032a921a993a8))).map Grid.toRows)
private def box17503_2_gram868_run16 : Option (Grid 11) := box17503_2_gram868_run16Rows.map Grid.ofRows
private theorem box17503_2_gram868_run16_eq : (box17503_2_gram868_run8.bind (run row17503Orientation.signs 4 0x321032a921a993a8)) = box17503_2_gram868_run16 := by decide +kernel

private theorem box17503_2_gram868_run : box17503_2_gram867_left.bind (run row17503Orientation.signs 20 0x321032a921a993a8a285928591a482a0a250215050a85198a98595a3a943a38193814381a0818031) = box17503_2_gram868_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x321032a921a993a8a285928591a482a0a250215050a85198a98595a3a943a38193814381a0818031 box17503_2_gram868_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x321032a921a993a8a285928591a482a0a250215050a85198 box17503_2_gram868_run8_eq (box17503_2_gram868_run16_eq))

def box17503_2_gram868 : Tree 11 := .close 20 0x321032a921a993a8a285928591a482a0a250215050a85198a98595a3a943a38193814381a0818031
private theorem box17503_2_gram868_checked : box17503_2_gram868.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram867_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram868_run (by decide +kernel)

private def box17503_2_gram869_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram867_right.bind (run row17503Orientation.signs 8 0x109891a4a9439052938190819231215095a893a891a851a850a8a98591a451a495a354a3a943a38193814381a0818031))).map Grid.toRows)
private def box17503_2_gram869_run0 : Option (Grid 11) := box17503_2_gram869_run0Rows.map Grid.ofRows
private theorem box17503_2_gram869_run0_eq : (box17503_2_gram867_right.bind (run row17503Orientation.signs 8 0x109891a4a9439052938190819231215095a893a891a851a850a8a98591a451a495a354a3a943a38193814381a0818031)) = box17503_2_gram869_run0 := by decide +kernel

private def box17503_2_gram869_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram869_run0.bind (run row17503Orientation.signs 8 0x109891a4a9439052938190819231215095a893a891a851a850a8a98591a451a4))).map Grid.toRows)
private def box17503_2_gram869_run8 : Option (Grid 11) := box17503_2_gram869_run8Rows.map Grid.ofRows
private theorem box17503_2_gram869_run8_eq : (box17503_2_gram869_run0.bind (run row17503Orientation.signs 8 0x109891a4a9439052938190819231215095a893a891a851a850a8a98591a451a4)) = box17503_2_gram869_run8 := by decide +kernel

private def box17503_2_gram869_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram869_run8.bind (run row17503Orientation.signs 8 0x109891a4a94390529381908192312150))).map Grid.toRows)
private def box17503_2_gram869_run16 : Option (Grid 11) := box17503_2_gram869_run16Rows.map Grid.ofRows
private theorem box17503_2_gram869_run16_eq : (box17503_2_gram869_run8.bind (run row17503Orientation.signs 8 0x109891a4a94390529381908192312150)) = box17503_2_gram869_run16 := by decide +kernel

private theorem box17503_2_gram869_run : box17503_2_gram867_right.bind (run row17503Orientation.signs 24 0x109891a4a9439052938190819231215095a893a891a851a850a8a98591a451a495a354a3a943a38193814381a0818031) = box17503_2_gram869_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x109891a4a9439052938190819231215095a893a891a851a850a8a98591a451a495a354a3a943a38193814381a0818031 box17503_2_gram869_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x109891a4a9439052938190819231215095a893a891a851a850a8a98591a451a4 box17503_2_gram869_run8_eq (box17503_2_gram869_run16_eq))

def box17503_2_gram869 : Tree 11 := .close 24 0x109891a4a9439052938190819231215095a893a891a851a850a8a98591a451a495a354a3a943a38193814381a0818031
private theorem box17503_2_gram869_checked : box17503_2_gram869.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram867_right = true :=
  Tree.checkToFrom_close_eq box17503_2_gram869_run (by decide +kernel)

def box17503_2_gram867 : Tree 11 := .split 10 0x903191a4a98153a891a484a150a1a981a3819381 1 8 (108091443267029) box17503_2_gram868 box17503_2_gram869
private theorem box17503_2_gram867_checked : box17503_2_gram867.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram866_left = true :=
  Tree.checkToFrom_split_eq box17503_2_gram867_run box17503_2_gram867_left_eq box17503_2_gram867_right_eq box17503_2_gram868_checked box17503_2_gram869_checked

private def box17503_2_gram870_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram866_right.bind (run row17503Orientation.signs 8 0x906292859543938153a8a28591a4605254a1a981438182a0a250a310431051a850a891a484a140a1a981a081))).map Grid.toRows)
private def box17503_2_gram870_run0 : Option (Grid 11) := box17503_2_gram870_run0Rows.map Grid.ofRows
private theorem box17503_2_gram870_run0_eq : (box17503_2_gram866_right.bind (run row17503Orientation.signs 8 0x906292859543938153a8a28591a4605254a1a981438182a0a250a310431051a850a891a484a140a1a981a081)) = box17503_2_gram870_run0 := by decide +kernel

private def box17503_2_gram870_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram870_run0.bind (run row17503Orientation.signs 8 0x906292859543938153a8a28591a4605254a1a981438182a0a250a310))).map Grid.toRows)
private def box17503_2_gram870_run8 : Option (Grid 11) := box17503_2_gram870_run8Rows.map Grid.ofRows
private theorem box17503_2_gram870_run8_eq : (box17503_2_gram870_run0.bind (run row17503Orientation.signs 8 0x906292859543938153a8a28591a4605254a1a981438182a0a250a310)) = box17503_2_gram870_run8 := by decide +kernel

private def box17503_2_gram870_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram870_run8.bind (run row17503Orientation.signs 6 0x906292859543938153a8a285))).map Grid.toRows)
private def box17503_2_gram870_run16 : Option (Grid 11) := box17503_2_gram870_run16Rows.map Grid.ofRows
private theorem box17503_2_gram870_run16_eq : (box17503_2_gram870_run8.bind (run row17503Orientation.signs 6 0x906292859543938153a8a285)) = box17503_2_gram870_run16 := by decide +kernel

private theorem box17503_2_gram870_run : box17503_2_gram866_right.bind (run row17503Orientation.signs 22 0x906292859543938153a8a28591a4605254a1a981438182a0a250a310431051a850a891a484a140a1a981a081) = box17503_2_gram870_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x906292859543938153a8a28591a4605254a1a981438182a0a250a310431051a850a891a484a140a1a981a081 box17503_2_gram870_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x906292859543938153a8a28591a4605254a1a981438182a0a250a310 box17503_2_gram870_run8_eq (box17503_2_gram870_run16_eq))

private def box17503_2_gram870_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram870_run16 0 0 1 8 (108091443267029) false).map Grid.toRows)
private def box17503_2_gram870_left : Option (Grid 11) := box17503_2_gram870_leftRows.map Grid.ofRows
private theorem box17503_2_gram870_left_eq : splitChild? row17503Orientation.signs box17503_2_gram870_run16 0 0 1 8 (108091443267029) false = box17503_2_gram870_left := by decide +kernel

private def box17503_2_gram870_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram870_run16 0 0 1 8 (108091443267029) true).map Grid.toRows)
private def box17503_2_gram870_right : Option (Grid 11) := box17503_2_gram870_rightRows.map Grid.ofRows
private theorem box17503_2_gram870_right_eq : splitChild? row17503Orientation.signs box17503_2_gram870_run16 0 0 1 8 (108091443267029) true = box17503_2_gram870_right := by decide +kernel

private def box17503_2_gram871_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram870_left.bind (run row17503Orientation.signs 8 0xa194918393a2a9329381a94132a0918091849084908384a140a1a3819381a0818031))).map Grid.toRows)
private def box17503_2_gram871_run0 : Option (Grid 11) := box17503_2_gram871_run0Rows.map Grid.ofRows
private theorem box17503_2_gram871_run0_eq : (box17503_2_gram870_left.bind (run row17503Orientation.signs 8 0xa194918393a2a9329381a94132a0918091849084908384a140a1a3819381a0818031)) = box17503_2_gram871_run0 := by decide +kernel

private def box17503_2_gram871_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram871_run0.bind (run row17503Orientation.signs 8 0xa194918393a2a9329381a94132a091809184))).map Grid.toRows)
private def box17503_2_gram871_run8 : Option (Grid 11) := box17503_2_gram871_run8Rows.map Grid.ofRows
private theorem box17503_2_gram871_run8_eq : (box17503_2_gram871_run0.bind (run row17503Orientation.signs 8 0xa194918393a2a9329381a94132a091809184)) = box17503_2_gram871_run8 := by decide +kernel

private def box17503_2_gram871_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram871_run8.bind (run row17503Orientation.signs 1 0xa194))).map Grid.toRows)
private def box17503_2_gram871_run16 : Option (Grid 11) := box17503_2_gram871_run16Rows.map Grid.ofRows
private theorem box17503_2_gram871_run16_eq : (box17503_2_gram871_run8.bind (run row17503Orientation.signs 1 0xa194)) = box17503_2_gram871_run16 := by decide +kernel

private theorem box17503_2_gram871_run : box17503_2_gram870_left.bind (run row17503Orientation.signs 17 0xa194918393a2a9329381a94132a0918091849084908384a140a1a3819381a0818031) = box17503_2_gram871_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0xa194918393a2a9329381a94132a0918091849084908384a140a1a3819381a0818031 box17503_2_gram871_run0_eq (run_from_eq row17503Orientation.signs 8 1 0xa194918393a2a9329381a94132a091809184 box17503_2_gram871_run8_eq (box17503_2_gram871_run16_eq))

def box17503_2_gram871 : Tree 11 := .close 17 0xa194918393a2a9329381a94132a0918091849084908384a140a1a3819381a0818031
private theorem box17503_2_gram871_checked : box17503_2_gram871.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram870_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram871_run (by decide +kernel)

private def box17503_2_gram872_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram870_right.bind (run row17503Orientation.signs 8 0x8094905292a140819031213032a993a891a8a98591a495a3a94384a1a981a38193814381))).map Grid.toRows)
private def box17503_2_gram872_run0 : Option (Grid 11) := box17503_2_gram872_run0Rows.map Grid.ofRows
private theorem box17503_2_gram872_run0_eq : (box17503_2_gram870_right.bind (run row17503Orientation.signs 8 0x8094905292a140819031213032a993a891a8a98591a495a3a94384a1a981a38193814381)) = box17503_2_gram872_run0 := by decide +kernel

private def box17503_2_gram872_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram872_run0.bind (run row17503Orientation.signs 8 0x8094905292a140819031213032a993a891a8a985))).map Grid.toRows)
private def box17503_2_gram872_run8 : Option (Grid 11) := box17503_2_gram872_run8Rows.map Grid.ofRows
private theorem box17503_2_gram872_run8_eq : (box17503_2_gram872_run0.bind (run row17503Orientation.signs 8 0x8094905292a140819031213032a993a891a8a985)) = box17503_2_gram872_run8 := by decide +kernel

private def box17503_2_gram872_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram872_run8.bind (run row17503Orientation.signs 2 0x80949052))).map Grid.toRows)
private def box17503_2_gram872_run16 : Option (Grid 11) := box17503_2_gram872_run16Rows.map Grid.ofRows
private theorem box17503_2_gram872_run16_eq : (box17503_2_gram872_run8.bind (run row17503Orientation.signs 2 0x80949052)) = box17503_2_gram872_run16 := by decide +kernel

private theorem box17503_2_gram872_run : box17503_2_gram870_right.bind (run row17503Orientation.signs 18 0x8094905292a140819031213032a993a891a8a98591a495a3a94384a1a981a38193814381) = box17503_2_gram872_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x8094905292a140819031213032a993a891a8a98591a495a3a94384a1a981a38193814381 box17503_2_gram872_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x8094905292a140819031213032a993a891a8a985 box17503_2_gram872_run8_eq (box17503_2_gram872_run16_eq))

def box17503_2_gram872 : Tree 11 := .close 18 0x8094905292a140819031213032a993a891a8a98591a495a3a94384a1a981a38193814381
private theorem box17503_2_gram872_checked : box17503_2_gram872.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram870_right = true :=
  Tree.checkToFrom_close_eq box17503_2_gram872_run (by decide +kernel)

def box17503_2_gram870 : Tree 11 := .split 22 0x906292859543938153a8a28591a4605254a1a981438182a0a250a310431051a850a891a484a140a1a981a081 1 8 (108091443267029) box17503_2_gram871 box17503_2_gram872
private theorem box17503_2_gram870_checked : box17503_2_gram870.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram866_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram870_run box17503_2_gram870_left_eq box17503_2_gram870_right_eq box17503_2_gram871_checked box17503_2_gram872_checked

def box17503_2_gram866 : Tree 11 := .split 8 0x91a451a454a151a454a151a851a4a041 8 10 (-79303983267753) box17503_2_gram867 box17503_2_gram870
private theorem box17503_2_gram866_checked : box17503_2_gram866.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram860_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram866_run box17503_2_gram866_left_eq box17503_2_gram866_right_eq box17503_2_gram867_checked box17503_2_gram870_checked

def box17503_2_gram860 : Tree 11 := .split 1 0x8031 1 10 (182595846254938) box17503_2_gram861 box17503_2_gram866
private theorem box17503_2_gram860_checked : box17503_2_gram860.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram859_left = true :=
  Tree.checkToFrom_split_eq box17503_2_gram860_run box17503_2_gram860_left_eq box17503_2_gram860_right_eq box17503_2_gram861_checked box17503_2_gram866_checked

private def box17503_2_gram873_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram859_right.bind (run row17503Orientation.signs 2 0x91a48031))).map Grid.toRows)
private def box17503_2_gram873_run0 : Option (Grid 11) := box17503_2_gram873_run0Rows.map Grid.ofRows
private theorem box17503_2_gram873_run0_eq : (box17503_2_gram859_right.bind (run row17503Orientation.signs 2 0x91a48031)) = box17503_2_gram873_run0 := by decide +kernel

private theorem box17503_2_gram873_run : box17503_2_gram859_right.bind (run row17503Orientation.signs 2 0x91a48031) = box17503_2_gram873_run0 :=
  box17503_2_gram873_run0_eq

private def box17503_2_gram873_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram873_run0 0 0 1 10 (182595846254938) false).map Grid.toRows)
private def box17503_2_gram873_left : Option (Grid 11) := box17503_2_gram873_leftRows.map Grid.ofRows
private theorem box17503_2_gram873_left_eq : splitChild? row17503Orientation.signs box17503_2_gram873_run0 0 0 1 10 (182595846254938) false = box17503_2_gram873_left := by decide +kernel

private def box17503_2_gram873_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram873_run0 0 0 1 10 (182595846254938) true).map Grid.toRows)
private def box17503_2_gram873_right : Option (Grid 11) := box17503_2_gram873_rightRows.map Grid.ofRows
private theorem box17503_2_gram873_right_eq : splitChild? row17503Orientation.signs box17503_2_gram873_run0 0 0 1 10 (182595846254938) true = box17503_2_gram873_right := by decide +kernel

private def box17503_2_gram874_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram873_left.bind (run row17503Orientation.signs 8 0x504391a451a454a1a98153a851a454a14381a37151a851a484a140a1))).map Grid.toRows)
private def box17503_2_gram874_run0 : Option (Grid 11) := box17503_2_gram874_run0Rows.map Grid.ofRows
private theorem box17503_2_gram874_run0_eq : (box17503_2_gram873_left.bind (run row17503Orientation.signs 8 0x504391a451a454a1a98153a851a454a14381a37151a851a484a140a1)) = box17503_2_gram874_run0 := by decide +kernel

private def box17503_2_gram874_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram874_run0.bind (run row17503Orientation.signs 6 0x504391a451a454a1a98153a8))).map Grid.toRows)
private def box17503_2_gram874_run8 : Option (Grid 11) := box17503_2_gram874_run8Rows.map Grid.ofRows
private theorem box17503_2_gram874_run8_eq : (box17503_2_gram874_run0.bind (run row17503Orientation.signs 6 0x504391a451a454a1a98153a8)) = box17503_2_gram874_run8 := by decide +kernel

private theorem box17503_2_gram874_run : box17503_2_gram873_left.bind (run row17503Orientation.signs 14 0x504391a451a454a1a98153a851a454a14381a37151a851a484a140a1) = box17503_2_gram874_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x504391a451a454a1a98153a851a454a14381a37151a851a484a140a1 box17503_2_gram874_run0_eq (box17503_2_gram874_run8_eq)

private def box17503_2_gram874_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram874_run8 0 0 8 10 (-79303983267753) false).map Grid.toRows)
private def box17503_2_gram874_left : Option (Grid 11) := box17503_2_gram874_leftRows.map Grid.ofRows
private theorem box17503_2_gram874_left_eq : splitChild? row17503Orientation.signs box17503_2_gram874_run8 0 0 8 10 (-79303983267753) false = box17503_2_gram874_left := by decide +kernel

private def box17503_2_gram874_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram874_run8 0 0 8 10 (-79303983267753) true).map Grid.toRows)
private def box17503_2_gram874_right : Option (Grid 11) := box17503_2_gram874_rightRows.map Grid.ofRows
private theorem box17503_2_gram874_right_eq : splitChild? row17503Orientation.signs box17503_2_gram874_run8 0 0 8 10 (-79303983267753) true = box17503_2_gram874_right := by decide +kernel

private def box17503_2_gram875_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram874_left.bind (run row17503Orientation.signs 8 0x90529231903195a891a8a98591a495a39381a941215091a8a98591a4954354a19381438153a891a8a98591a451a484a3a943954354a193814381a37153a891a851a850a891a4718387a184a1a981a381a081))).map Grid.toRows)
private def box17503_2_gram875_run0 : Option (Grid 11) := box17503_2_gram875_run0Rows.map Grid.ofRows
private theorem box17503_2_gram875_run0_eq : (box17503_2_gram874_left.bind (run row17503Orientation.signs 8 0x90529231903195a891a8a98591a495a39381a941215091a8a98591a4954354a19381438153a891a8a98591a451a484a3a943954354a193814381a37153a891a851a850a891a4718387a184a1a981a381a081)) = box17503_2_gram875_run0 := by decide +kernel

private def box17503_2_gram875_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram875_run0.bind (run row17503Orientation.signs 8 0x90529231903195a891a8a98591a495a39381a941215091a8a98591a4954354a19381438153a891a8a98591a451a484a3a943954354a193814381a37153a891a851a8))).map Grid.toRows)
private def box17503_2_gram875_run8 : Option (Grid 11) := box17503_2_gram875_run8Rows.map Grid.ofRows
private theorem box17503_2_gram875_run8_eq : (box17503_2_gram875_run0.bind (run row17503Orientation.signs 8 0x90529231903195a891a8a98591a495a39381a941215091a8a98591a4954354a19381438153a891a8a98591a451a484a3a943954354a193814381a37153a891a851a8)) = box17503_2_gram875_run8 := by decide +kernel

private def box17503_2_gram875_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram875_run8.bind (run row17503Orientation.signs 8 0x90529231903195a891a8a98591a495a39381a941215091a8a98591a4954354a19381438153a891a8a98591a451a484a3a943))).map Grid.toRows)
private def box17503_2_gram875_run16 : Option (Grid 11) := box17503_2_gram875_run16Rows.map Grid.ofRows
private theorem box17503_2_gram875_run16_eq : (box17503_2_gram875_run8.bind (run row17503Orientation.signs 8 0x90529231903195a891a8a98591a495a39381a941215091a8a98591a4954354a19381438153a891a8a98591a451a484a3a943)) = box17503_2_gram875_run16 := by decide +kernel

private def box17503_2_gram875_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram875_run16.bind (run row17503Orientation.signs 8 0x90529231903195a891a8a98591a495a39381a941215091a8a98591a4954354a19381))).map Grid.toRows)
private def box17503_2_gram875_run24 : Option (Grid 11) := box17503_2_gram875_run24Rows.map Grid.ofRows
private theorem box17503_2_gram875_run24_eq : (box17503_2_gram875_run16.bind (run row17503Orientation.signs 8 0x90529231903195a891a8a98591a495a39381a941215091a8a98591a4954354a19381)) = box17503_2_gram875_run24 := by decide +kernel

private def box17503_2_gram875_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram875_run24.bind (run row17503Orientation.signs 8 0x90529231903195a891a8a98591a495a39381))).map Grid.toRows)
private def box17503_2_gram875_run32 : Option (Grid 11) := box17503_2_gram875_run32Rows.map Grid.ofRows
private theorem box17503_2_gram875_run32_eq : (box17503_2_gram875_run24.bind (run row17503Orientation.signs 8 0x90529231903195a891a8a98591a495a39381)) = box17503_2_gram875_run32 := by decide +kernel

private def box17503_2_gram875_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram875_run32.bind (run row17503Orientation.signs 1 0x9052))).map Grid.toRows)
private def box17503_2_gram875_run40 : Option (Grid 11) := box17503_2_gram875_run40Rows.map Grid.ofRows
private theorem box17503_2_gram875_run40_eq : (box17503_2_gram875_run32.bind (run row17503Orientation.signs 1 0x9052)) = box17503_2_gram875_run40 := by decide +kernel

private theorem box17503_2_gram875_run : box17503_2_gram874_left.bind (run row17503Orientation.signs 41 0x90529231903195a891a8a98591a495a39381a941215091a8a98591a4954354a19381438153a891a8a98591a451a484a3a943954354a193814381a37153a891a851a850a891a4718387a184a1a981a381a081) = box17503_2_gram875_run40 :=
  run_from_eq row17503Orientation.signs 8 33 0x90529231903195a891a8a98591a495a39381a941215091a8a98591a4954354a19381438153a891a8a98591a451a484a3a943954354a193814381a37153a891a851a850a891a4718387a184a1a981a381a081 box17503_2_gram875_run0_eq (run_from_eq row17503Orientation.signs 8 25 0x90529231903195a891a8a98591a495a39381a941215091a8a98591a4954354a19381438153a891a8a98591a451a484a3a943954354a193814381a37153a891a851a8 box17503_2_gram875_run8_eq (run_from_eq row17503Orientation.signs 8 17 0x90529231903195a891a8a98591a495a39381a941215091a8a98591a4954354a19381438153a891a8a98591a451a484a3a943 box17503_2_gram875_run16_eq (run_from_eq row17503Orientation.signs 8 9 0x90529231903195a891a8a98591a495a39381a941215091a8a98591a4954354a19381 box17503_2_gram875_run24_eq (run_from_eq row17503Orientation.signs 8 1 0x90529231903195a891a8a98591a495a39381 box17503_2_gram875_run32_eq (box17503_2_gram875_run40_eq)))))

def box17503_2_gram875 : Tree 11 := .close 41 0x90529231903195a891a8a98591a495a39381a941215091a8a98591a4954354a19381438153a891a8a98591a451a484a3a943954354a193814381a37153a891a851a850a891a4718387a184a1a981a381a081
private theorem box17503_2_gram875_checked : box17503_2_gram875.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram874_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram875_run (by decide +kernel)

private def box17503_2_gram876_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram874_right.bind (run row17503Orientation.signs 7 0x84a554a153a891a851a891a4a981))).map Grid.toRows)
private def box17503_2_gram876_run0 : Option (Grid 11) := box17503_2_gram876_run0Rows.map Grid.ofRows
private theorem box17503_2_gram876_run0_eq : (box17503_2_gram874_right.bind (run row17503Orientation.signs 7 0x84a554a153a891a851a891a4a981)) = box17503_2_gram876_run0 := by decide +kernel

private theorem box17503_2_gram876_run : box17503_2_gram874_right.bind (run row17503Orientation.signs 7 0x84a554a153a891a851a891a4a981) = box17503_2_gram876_run0 :=
  box17503_2_gram876_run0_eq

private def box17503_2_gram876_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram876_run0 0 0 1 8 (133067410655974) false).map Grid.toRows)
private def box17503_2_gram876_left : Option (Grid 11) := box17503_2_gram876_leftRows.map Grid.ofRows
private theorem box17503_2_gram876_left_eq : splitChild? row17503Orientation.signs box17503_2_gram876_run0 0 0 1 8 (133067410655974) false = box17503_2_gram876_left := by decide +kernel

private def box17503_2_gram876_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram876_run0 0 0 1 8 (133067410655974) true).map Grid.toRows)
private def box17503_2_gram876_right : Option (Grid 11) := box17503_2_gram876_rightRows.map Grid.ofRows
private theorem box17503_2_gram876_right_eq : splitChild? row17503Orientation.signs box17503_2_gram876_run0 0 0 1 8 (133067410655974) true = box17503_2_gram876_right := by decide +kernel

private def box17503_2_gram877_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram876_left.bind (run row17503Orientation.signs 8 0x321032a921a9a28591a4a943438182a0a25050a8a985954384a1a38193814381a0818031))).map Grid.toRows)
private def box17503_2_gram877_run0 : Option (Grid 11) := box17503_2_gram877_run0Rows.map Grid.ofRows
private theorem box17503_2_gram877_run0_eq : (box17503_2_gram876_left.bind (run row17503Orientation.signs 8 0x321032a921a9a28591a4a943438182a0a25050a8a985954384a1a38193814381a0818031)) = box17503_2_gram877_run0 := by decide +kernel

private def box17503_2_gram877_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram877_run0.bind (run row17503Orientation.signs 8 0x321032a921a9a28591a4a943438182a0a25050a8))).map Grid.toRows)
private def box17503_2_gram877_run8 : Option (Grid 11) := box17503_2_gram877_run8Rows.map Grid.ofRows
private theorem box17503_2_gram877_run8_eq : (box17503_2_gram877_run0.bind (run row17503Orientation.signs 8 0x321032a921a9a28591a4a943438182a0a25050a8)) = box17503_2_gram877_run8 := by decide +kernel

private def box17503_2_gram877_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram877_run8.bind (run row17503Orientation.signs 2 0x321032a9))).map Grid.toRows)
private def box17503_2_gram877_run16 : Option (Grid 11) := box17503_2_gram877_run16Rows.map Grid.ofRows
private theorem box17503_2_gram877_run16_eq : (box17503_2_gram877_run8.bind (run row17503Orientation.signs 2 0x321032a9)) = box17503_2_gram877_run16 := by decide +kernel

private theorem box17503_2_gram877_run : box17503_2_gram876_left.bind (run row17503Orientation.signs 18 0x321032a921a9a28591a4a943438182a0a25050a8a985954384a1a38193814381a0818031) = box17503_2_gram877_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x321032a921a9a28591a4a943438182a0a25050a8a985954384a1a38193814381a0818031 box17503_2_gram877_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x321032a921a9a28591a4a943438182a0a25050a8 box17503_2_gram877_run8_eq (box17503_2_gram877_run16_eq))

def box17503_2_gram877 : Tree 11 := .close 18 0x321032a921a9a28591a4a943438182a0a25050a8a985954384a1a38193814381a0818031
private theorem box17503_2_gram877_checked : box17503_2_gram877.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram876_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram877_run (by decide +kernel)

private def box17503_2_gram878_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram876_right.bind (run row17503Orientation.signs 8 0x931093a891a4a94390524381908192319031215095a893a891a851a850a8a98591a495a3a94384a1a38193814381a0818031))).map Grid.toRows)
private def box17503_2_gram878_run0 : Option (Grid 11) := box17503_2_gram878_run0Rows.map Grid.ofRows
private theorem box17503_2_gram878_run0_eq : (box17503_2_gram876_right.bind (run row17503Orientation.signs 8 0x931093a891a4a94390524381908192319031215095a893a891a851a850a8a98591a495a3a94384a1a38193814381a0818031)) = box17503_2_gram878_run0 := by decide +kernel

private def box17503_2_gram878_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram878_run0.bind (run row17503Orientation.signs 8 0x931093a891a4a94390524381908192319031215095a893a891a851a850a8a98591a4))).map Grid.toRows)
private def box17503_2_gram878_run8 : Option (Grid 11) := box17503_2_gram878_run8Rows.map Grid.ofRows
private theorem box17503_2_gram878_run8_eq : (box17503_2_gram878_run0.bind (run row17503Orientation.signs 8 0x931093a891a4a94390524381908192319031215095a893a891a851a850a8a98591a4)) = box17503_2_gram878_run8 := by decide +kernel

private def box17503_2_gram878_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram878_run8.bind (run row17503Orientation.signs 8 0x931093a891a4a94390524381908192319031))).map Grid.toRows)
private def box17503_2_gram878_run16 : Option (Grid 11) := box17503_2_gram878_run16Rows.map Grid.ofRows
private theorem box17503_2_gram878_run16_eq : (box17503_2_gram878_run8.bind (run row17503Orientation.signs 8 0x931093a891a4a94390524381908192319031)) = box17503_2_gram878_run16 := by decide +kernel

private def box17503_2_gram878_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram878_run16.bind (run row17503Orientation.signs 1 0x9310))).map Grid.toRows)
private def box17503_2_gram878_run24 : Option (Grid 11) := box17503_2_gram878_run24Rows.map Grid.ofRows
private theorem box17503_2_gram878_run24_eq : (box17503_2_gram878_run16.bind (run row17503Orientation.signs 1 0x9310)) = box17503_2_gram878_run24 := by decide +kernel

private theorem box17503_2_gram878_run : box17503_2_gram876_right.bind (run row17503Orientation.signs 25 0x931093a891a4a94390524381908192319031215095a893a891a851a850a8a98591a495a3a94384a1a38193814381a0818031) = box17503_2_gram878_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x931093a891a4a94390524381908192319031215095a893a891a851a850a8a98591a495a3a94384a1a38193814381a0818031 box17503_2_gram878_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x931093a891a4a94390524381908192319031215095a893a891a851a850a8a98591a4 box17503_2_gram878_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x931093a891a4a94390524381908192319031 box17503_2_gram878_run16_eq (box17503_2_gram878_run24_eq)))

def box17503_2_gram878 : Tree 11 := .close 25 0x931093a891a4a94390524381908192319031215095a893a891a851a850a8a98591a495a3a94384a1a38193814381a0818031
private theorem box17503_2_gram878_checked : box17503_2_gram878.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram876_right = true :=
  Tree.checkToFrom_close_eq box17503_2_gram878_run (by decide +kernel)

def box17503_2_gram876 : Tree 11 := .split 7 0x84a554a153a891a851a891a4a981 1 8 (133067410655974) box17503_2_gram877 box17503_2_gram878
private theorem box17503_2_gram876_checked : box17503_2_gram876.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram874_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram876_run box17503_2_gram876_left_eq box17503_2_gram876_right_eq box17503_2_gram877_checked box17503_2_gram878_checked

def box17503_2_gram874 : Tree 11 := .split 14 0x504391a451a454a1a98153a851a454a14381a37151a851a484a140a1 8 10 (-79303983267753) box17503_2_gram875 box17503_2_gram876
private theorem box17503_2_gram874_checked : box17503_2_gram874.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram873_left = true :=
  Tree.checkToFrom_split_eq box17503_2_gram874_run box17503_2_gram874_left_eq box17503_2_gram874_right_eq box17503_2_gram875_checked box17503_2_gram876_checked

private def box17503_2_gram879_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram873_right.bind (run row17503Orientation.signs 8 0x931091a4905293819271a9419231903195a891a4a94397819381438191a850a8a98591a495a384a3a943504354a193814381a37153a891a851a891a451a4718387a184a140a1a981a381a031))).map Grid.toRows)
private def box17503_2_gram879_run0 : Option (Grid 11) := box17503_2_gram879_run0Rows.map Grid.ofRows
private theorem box17503_2_gram879_run0_eq : (box17503_2_gram873_right.bind (run row17503Orientation.signs 8 0x931091a4905293819271a9419231903195a891a4a94397819381438191a850a8a98591a495a384a3a943504354a193814381a37153a891a851a891a451a4718387a184a140a1a981a381a031)) = box17503_2_gram879_run0 := by decide +kernel

private def box17503_2_gram879_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram879_run0.bind (run row17503Orientation.signs 8 0x931091a4905293819271a9419231903195a891a4a94397819381438191a850a8a98591a495a384a3a943504354a193814381a37153a891a851a891a4))).map Grid.toRows)
private def box17503_2_gram879_run8 : Option (Grid 11) := box17503_2_gram879_run8Rows.map Grid.ofRows
private theorem box17503_2_gram879_run8_eq : (box17503_2_gram879_run0.bind (run row17503Orientation.signs 8 0x931091a4905293819271a9419231903195a891a4a94397819381438191a850a8a98591a495a384a3a943504354a193814381a37153a891a851a891a4)) = box17503_2_gram879_run8 := by decide +kernel

private def box17503_2_gram879_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram879_run8.bind (run row17503Orientation.signs 8 0x931091a4905293819271a9419231903195a891a4a94397819381438191a850a8a98591a495a384a3a9435043))).map Grid.toRows)
private def box17503_2_gram879_run16 : Option (Grid 11) := box17503_2_gram879_run16Rows.map Grid.ofRows
private theorem box17503_2_gram879_run16_eq : (box17503_2_gram879_run8.bind (run row17503Orientation.signs 8 0x931091a4905293819271a9419231903195a891a4a94397819381438191a850a8a98591a495a384a3a9435043)) = box17503_2_gram879_run16 := by decide +kernel

private def box17503_2_gram879_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram879_run16.bind (run row17503Orientation.signs 8 0x931091a4905293819271a9419231903195a891a4a943978193814381))).map Grid.toRows)
private def box17503_2_gram879_run24 : Option (Grid 11) := box17503_2_gram879_run24Rows.map Grid.ofRows
private theorem box17503_2_gram879_run24_eq : (box17503_2_gram879_run16.bind (run row17503Orientation.signs 8 0x931091a4905293819271a9419231903195a891a4a943978193814381)) = box17503_2_gram879_run24 := by decide +kernel

private def box17503_2_gram879_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram879_run24.bind (run row17503Orientation.signs 6 0x931091a4905293819271a941))).map Grid.toRows)
private def box17503_2_gram879_run32 : Option (Grid 11) := box17503_2_gram879_run32Rows.map Grid.ofRows
private theorem box17503_2_gram879_run32_eq : (box17503_2_gram879_run24.bind (run row17503Orientation.signs 6 0x931091a4905293819271a941)) = box17503_2_gram879_run32 := by decide +kernel

private theorem box17503_2_gram879_run : box17503_2_gram873_right.bind (run row17503Orientation.signs 38 0x931091a4905293819271a9419231903195a891a4a94397819381438191a850a8a98591a495a384a3a943504354a193814381a37153a891a851a891a451a4718387a184a140a1a981a381a031) = box17503_2_gram879_run32 :=
  run_from_eq row17503Orientation.signs 8 30 0x931091a4905293819271a9419231903195a891a4a94397819381438191a850a8a98591a495a384a3a943504354a193814381a37153a891a851a891a451a4718387a184a140a1a981a381a031 box17503_2_gram879_run0_eq (run_from_eq row17503Orientation.signs 8 22 0x931091a4905293819271a9419231903195a891a4a94397819381438191a850a8a98591a495a384a3a943504354a193814381a37153a891a851a891a4 box17503_2_gram879_run8_eq (run_from_eq row17503Orientation.signs 8 14 0x931091a4905293819271a9419231903195a891a4a94397819381438191a850a8a98591a495a384a3a9435043 box17503_2_gram879_run16_eq (run_from_eq row17503Orientation.signs 8 6 0x931091a4905293819271a9419231903195a891a4a943978193814381 box17503_2_gram879_run24_eq (box17503_2_gram879_run32_eq))))

def box17503_2_gram879 : Tree 11 := .close 38 0x931091a4905293819271a9419231903195a891a4a94397819381438191a850a8a98591a495a384a3a943504354a193814381a37153a891a851a891a451a4718387a184a140a1a981a381a031
private theorem box17503_2_gram879_checked : box17503_2_gram879.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram873_right = true :=
  Tree.checkToFrom_close_eq box17503_2_gram879_run (by decide +kernel)

def box17503_2_gram873 : Tree 11 := .split 2 0x91a48031 1 10 (182595846254938) box17503_2_gram874 box17503_2_gram879
private theorem box17503_2_gram873_checked : box17503_2_gram873.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram859_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram873_run box17503_2_gram873_left_eq box17503_2_gram873_right_eq box17503_2_gram874_checked box17503_2_gram879_checked

def box17503_2_gram859 : Tree 11 := .split 0 0x0 1 8 (120579426961502) box17503_2_gram860 box17503_2_gram873
private theorem box17503_2_gram859_checked : box17503_2_gram859.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram858_left = true :=
  Tree.checkToFrom_split_eq box17503_2_gram859_run box17503_2_gram859_left_eq box17503_2_gram859_right_eq box17503_2_gram860_checked box17503_2_gram873_checked

private theorem box17503_2_gram880_run : box17503_2_gram858_right.bind (run row17503Orientation.signs 0 0x0) = box17503_2_gram858_right :=
  run_from_zero row17503Orientation.signs 0 box17503_2_gram858_right

private def box17503_2_gram880_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram858_right 0 0 1 8 (120579426961502) false).map Grid.toRows)
private def box17503_2_gram880_left : Option (Grid 11) := box17503_2_gram880_leftRows.map Grid.ofRows
private theorem box17503_2_gram880_left_eq : splitChild? row17503Orientation.signs box17503_2_gram858_right 0 0 1 8 (120579426961502) false = box17503_2_gram880_left := by decide +kernel

private def box17503_2_gram880_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram858_right 0 0 1 8 (120579426961502) true).map Grid.toRows)
private def box17503_2_gram880_right : Option (Grid 11) := box17503_2_gram880_rightRows.map Grid.ofRows
private theorem box17503_2_gram880_right_eq : splitChild? row17503Orientation.signs box17503_2_gram858_right 0 0 1 8 (120579426961502) true = box17503_2_gram880_right := by decide +kernel

private def box17503_2_gram881_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram880_left.bind (run row17503Orientation.signs 6 0x51a454a151a451a8a0818031))).map Grid.toRows)
private def box17503_2_gram881_run0 : Option (Grid 11) := box17503_2_gram881_run0Rows.map Grid.ofRows
private theorem box17503_2_gram881_run0_eq : (box17503_2_gram880_left.bind (run row17503Orientation.signs 6 0x51a454a151a451a8a0818031)) = box17503_2_gram881_run0 := by decide +kernel

private theorem box17503_2_gram881_run : box17503_2_gram880_left.bind (run row17503Orientation.signs 6 0x51a454a151a451a8a0818031) = box17503_2_gram881_run0 :=
  box17503_2_gram881_run0_eq

private def box17503_2_gram881_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram881_run0 0 0 1 10 (182595846254938) false).map Grid.toRows)
private def box17503_2_gram881_left : Option (Grid 11) := box17503_2_gram881_leftRows.map Grid.ofRows
private theorem box17503_2_gram881_left_eq : splitChild? row17503Orientation.signs box17503_2_gram881_run0 0 0 1 10 (182595846254938) false = box17503_2_gram881_left := by decide +kernel

private def box17503_2_gram881_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram881_run0 0 0 1 10 (182595846254938) true).map Grid.toRows)
private def box17503_2_gram881_right : Option (Grid 11) := box17503_2_gram881_rightRows.map Grid.ofRows
private theorem box17503_2_gram881_right_eq : splitChild? row17503Orientation.signs box17503_2_gram881_run0 0 0 1 10 (182595846254938) true = box17503_2_gram881_right := by decide +kernel

private def box17503_2_gram882_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram881_left.bind (run row17503Orientation.signs 8 0x8094905292859543938182a053a8a285918454a14381904182a0a310431051a850a851a484a154a140a1a081))).map Grid.toRows)
private def box17503_2_gram882_run0 : Option (Grid 11) := box17503_2_gram882_run0Rows.map Grid.ofRows
private theorem box17503_2_gram882_run0_eq : (box17503_2_gram881_left.bind (run row17503Orientation.signs 8 0x8094905292859543938182a053a8a285918454a14381904182a0a310431051a850a851a484a154a140a1a081)) = box17503_2_gram882_run0 := by decide +kernel

private def box17503_2_gram882_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram882_run0.bind (run row17503Orientation.signs 8 0x8094905292859543938182a053a8a285918454a14381904182a0a310))).map Grid.toRows)
private def box17503_2_gram882_run8 : Option (Grid 11) := box17503_2_gram882_run8Rows.map Grid.ofRows
private theorem box17503_2_gram882_run8_eq : (box17503_2_gram882_run0.bind (run row17503Orientation.signs 8 0x8094905292859543938182a053a8a285918454a14381904182a0a310)) = box17503_2_gram882_run8 := by decide +kernel

private def box17503_2_gram882_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram882_run8.bind (run row17503Orientation.signs 6 0x8094905292859543938182a0))).map Grid.toRows)
private def box17503_2_gram882_run16 : Option (Grid 11) := box17503_2_gram882_run16Rows.map Grid.ofRows
private theorem box17503_2_gram882_run16_eq : (box17503_2_gram882_run8.bind (run row17503Orientation.signs 6 0x8094905292859543938182a0)) = box17503_2_gram882_run16 := by decide +kernel

private theorem box17503_2_gram882_run : box17503_2_gram881_left.bind (run row17503Orientation.signs 22 0x8094905292859543938182a053a8a285918454a14381904182a0a310431051a850a851a484a154a140a1a081) = box17503_2_gram882_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x8094905292859543938182a053a8a285918454a14381904182a0a310431051a850a851a484a154a140a1a081 box17503_2_gram882_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x8094905292859543938182a053a8a285918454a14381904182a0a310 box17503_2_gram882_run8_eq (box17503_2_gram882_run16_eq))

def box17503_2_gram882 : Tree 11 := .close 22 0x8094905292859543938182a053a8a285918454a14381904182a0a310431051a850a851a484a154a140a1a081
private theorem box17503_2_gram882_checked : box17503_2_gram882.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram881_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram882_run (by decide +kernel)

private def box17503_2_gram883_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram881_right.bind (run row17503Orientation.signs 8 0x82a0a28551a493814381904154a082a0a3104310918484a140a1a041))).map Grid.toRows)
private def box17503_2_gram883_run0 : Option (Grid 11) := box17503_2_gram883_run0Rows.map Grid.ofRows
private theorem box17503_2_gram883_run0_eq : (box17503_2_gram881_right.bind (run row17503Orientation.signs 8 0x82a0a28551a493814381904154a082a0a3104310918484a140a1a041)) = box17503_2_gram883_run0 := by decide +kernel

private def box17503_2_gram883_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram883_run0.bind (run row17503Orientation.signs 6 0x82a0a28551a4938143819041))).map Grid.toRows)
private def box17503_2_gram883_run8 : Option (Grid 11) := box17503_2_gram883_run8Rows.map Grid.ofRows
private theorem box17503_2_gram883_run8_eq : (box17503_2_gram883_run0.bind (run row17503Orientation.signs 6 0x82a0a28551a4938143819041)) = box17503_2_gram883_run8 := by decide +kernel

private theorem box17503_2_gram883_run : box17503_2_gram881_right.bind (run row17503Orientation.signs 14 0x82a0a28551a493814381904154a082a0a3104310918484a140a1a041) = box17503_2_gram883_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x82a0a28551a493814381904154a082a0a3104310918484a140a1a041 box17503_2_gram883_run0_eq (box17503_2_gram883_run8_eq)

private def box17503_2_gram883_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram883_run8 0 0 8 10 (-53481017520957) false).map Grid.toRows)
private def box17503_2_gram883_left : Option (Grid 11) := box17503_2_gram883_leftRows.map Grid.ofRows
private theorem box17503_2_gram883_left_eq : splitChild? row17503Orientation.signs box17503_2_gram883_run8 0 0 8 10 (-53481017520957) false = box17503_2_gram883_left := by decide +kernel

private def box17503_2_gram883_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram883_run8 0 0 8 10 (-53481017520957) true).map Grid.toRows)
private def box17503_2_gram883_right : Option (Grid 11) := box17503_2_gram883_rightRows.map Grid.ofRows
private theorem box17503_2_gram883_right_eq : splitChild? row17503Orientation.signs box17503_2_gram883_run8 0 0 8 10 (-53481017520957) true = box17503_2_gram883_right := by decide +kernel

private def box17503_2_gram884_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram883_left.bind (run row17503Orientation.signs 8 0x843084104310409890529285954354a153a851a850a8))).map Grid.toRows)
private def box17503_2_gram884_run0 : Option (Grid 11) := box17503_2_gram884_run0Rows.map Grid.ofRows
private theorem box17503_2_gram884_run0_eq : (box17503_2_gram883_left.bind (run row17503Orientation.signs 8 0x843084104310409890529285954354a153a851a850a8)) = box17503_2_gram884_run0 := by decide +kernel

private def box17503_2_gram884_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram884_run0.bind (run row17503Orientation.signs 3 0x843084104310))).map Grid.toRows)
private def box17503_2_gram884_run8 : Option (Grid 11) := box17503_2_gram884_run8Rows.map Grid.ofRows
private theorem box17503_2_gram884_run8_eq : (box17503_2_gram884_run0.bind (run row17503Orientation.signs 3 0x843084104310)) = box17503_2_gram884_run8 := by decide +kernel

private theorem box17503_2_gram884_run : box17503_2_gram883_left.bind (run row17503Orientation.signs 11 0x843084104310409890529285954354a153a851a850a8) = box17503_2_gram884_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x843084104310409890529285954354a153a851a850a8 box17503_2_gram884_run0_eq (box17503_2_gram884_run8_eq)

def box17503_2_gram884 : Tree 11 := .close 11 0x843084104310409890529285954354a153a851a850a8
private theorem box17503_2_gram884_checked : box17503_2_gram884.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram883_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram884_run (by decide +kernel)

private def box17503_2_gram885_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram883_right.bind (run row17503Orientation.signs 8 0xa14221a04298a2859285954354a19381438184a082a053a851a8918484a1a081))).map Grid.toRows)
private def box17503_2_gram885_run0 : Option (Grid 11) := box17503_2_gram885_run0Rows.map Grid.ofRows
private theorem box17503_2_gram885_run0_eq : (box17503_2_gram883_right.bind (run row17503Orientation.signs 8 0xa14221a04298a2859285954354a19381438184a082a053a851a8918484a1a081)) = box17503_2_gram885_run0 := by decide +kernel

private def box17503_2_gram885_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram885_run0.bind (run row17503Orientation.signs 8 0xa14221a04298a2859285954354a19381))).map Grid.toRows)
private def box17503_2_gram885_run8 : Option (Grid 11) := box17503_2_gram885_run8Rows.map Grid.ofRows
private theorem box17503_2_gram885_run8_eq : (box17503_2_gram885_run0.bind (run row17503Orientation.signs 8 0xa14221a04298a2859285954354a19381)) = box17503_2_gram885_run8 := by decide +kernel

private theorem box17503_2_gram885_run : box17503_2_gram883_right.bind (run row17503Orientation.signs 16 0xa14221a04298a2859285954354a19381438184a082a053a851a8918484a1a081) = box17503_2_gram885_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0xa14221a04298a2859285954354a19381438184a082a053a851a8918484a1a081 box17503_2_gram885_run0_eq (box17503_2_gram885_run8_eq)

def box17503_2_gram885 : Tree 11 := .close 16 0xa14221a04298a2859285954354a19381438184a082a053a851a8918484a1a081
private theorem box17503_2_gram885_checked : box17503_2_gram885.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram883_right = true :=
  Tree.checkToFrom_close_eq box17503_2_gram885_run (by decide +kernel)

def box17503_2_gram883 : Tree 11 := .split 14 0x82a0a28551a493814381904154a082a0a3104310918484a140a1a041 8 10 (-53481017520957) box17503_2_gram884 box17503_2_gram885
private theorem box17503_2_gram883_checked : box17503_2_gram883.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram881_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram883_run box17503_2_gram883_left_eq box17503_2_gram883_right_eq box17503_2_gram884_checked box17503_2_gram885_checked

def box17503_2_gram881 : Tree 11 := .split 6 0x51a454a151a451a8a0818031 1 10 (182595846254938) box17503_2_gram882 box17503_2_gram883
private theorem box17503_2_gram881_checked : box17503_2_gram881.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram880_left = true :=
  Tree.checkToFrom_split_eq box17503_2_gram881_run box17503_2_gram881_left_eq box17503_2_gram881_right_eq box17503_2_gram882_checked box17503_2_gram883_checked

private def box17503_2_gram886_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram880_right.bind (run row17503Orientation.signs 2 0x51a48031))).map Grid.toRows)
private def box17503_2_gram886_run0 : Option (Grid 11) := box17503_2_gram886_run0Rows.map Grid.ofRows
private theorem box17503_2_gram886_run0_eq : (box17503_2_gram880_right.bind (run row17503Orientation.signs 2 0x51a48031)) = box17503_2_gram886_run0 := by decide +kernel

private theorem box17503_2_gram886_run : box17503_2_gram880_right.bind (run row17503Orientation.signs 2 0x51a48031) = box17503_2_gram886_run0 :=
  box17503_2_gram886_run0_eq

private def box17503_2_gram886_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram886_run0 0 0 1 10 (182595846254938) false).map Grid.toRows)
private def box17503_2_gram886_left : Option (Grid 11) := box17503_2_gram886_leftRows.map Grid.ofRows
private theorem box17503_2_gram886_left_eq : splitChild? row17503Orientation.signs box17503_2_gram886_run0 0 0 1 10 (182595846254938) false = box17503_2_gram886_left := by decide +kernel

private def box17503_2_gram886_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram886_run0 0 0 1 10 (182595846254938) true).map Grid.toRows)
private def box17503_2_gram886_right : Option (Grid 11) := box17503_2_gram886_rightRows.map Grid.ofRows
private theorem box17503_2_gram886_right_eq : splitChild? row17503Orientation.signs box17503_2_gram886_run0 0 0 1 10 (182595846254938) true = box17503_2_gram886_right := by decide +kernel

private def box17503_2_gram887_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram886_left.bind (run row17503Orientation.signs 3 0x51a454a1a081))).map Grid.toRows)
private def box17503_2_gram887_run0 : Option (Grid 11) := box17503_2_gram887_run0Rows.map Grid.ofRows
private theorem box17503_2_gram887_run0_eq : (box17503_2_gram886_left.bind (run row17503Orientation.signs 3 0x51a454a1a081)) = box17503_2_gram887_run0 := by decide +kernel

private theorem box17503_2_gram887_run : box17503_2_gram886_left.bind (run row17503Orientation.signs 3 0x51a454a1a081) = box17503_2_gram887_run0 :=
  box17503_2_gram887_run0_eq

private def box17503_2_gram887_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram887_run0 0 0 8 10 (-53481017520957) false).map Grid.toRows)
private def box17503_2_gram887_left : Option (Grid 11) := box17503_2_gram887_leftRows.map Grid.ofRows
private theorem box17503_2_gram887_left_eq : splitChild? row17503Orientation.signs box17503_2_gram887_run0 0 0 8 10 (-53481017520957) false = box17503_2_gram887_left := by decide +kernel

private def box17503_2_gram887_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram887_run0 0 0 8 10 (-53481017520957) true).map Grid.toRows)
private def box17503_2_gram887_right : Option (Grid 11) := box17503_2_gram887_rightRows.map Grid.ofRows
private theorem box17503_2_gram887_right_eq : splitChild? row17503Orientation.signs box17503_2_gram887_run0 0 0 8 10 (-53481017520957) true = box17503_2_gram887_right := by decide +kernel

private def box17503_2_gram888_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram887_left.bind (run row17503Orientation.signs 8 0xa28591a4a98182a0a25151a891a484a1))).map Grid.toRows)
private def box17503_2_gram888_run0 : Option (Grid 11) := box17503_2_gram888_run0Rows.map Grid.ofRows
private theorem box17503_2_gram888_run0_eq : (box17503_2_gram887_left.bind (run row17503Orientation.signs 8 0xa28591a4a98182a0a25151a891a484a1)) = box17503_2_gram888_run0 := by decide +kernel

private theorem box17503_2_gram888_run : box17503_2_gram887_left.bind (run row17503Orientation.signs 8 0xa28591a4a98182a0a25151a891a484a1) = box17503_2_gram888_run0 :=
  box17503_2_gram888_run0_eq

private def box17503_2_gram888_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram888_run0 0 0 1 8 (133067410655974) false).map Grid.toRows)
private def box17503_2_gram888_left : Option (Grid 11) := box17503_2_gram888_leftRows.map Grid.ofRows
private theorem box17503_2_gram888_left_eq : splitChild? row17503Orientation.signs box17503_2_gram888_run0 0 0 1 8 (133067410655974) false = box17503_2_gram888_left := by decide +kernel

private def box17503_2_gram888_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram888_run0 0 0 1 8 (133067410655974) true).map Grid.toRows)
private def box17503_2_gram888_right : Option (Grid 11) := box17503_2_gram888_rightRows.map Grid.ofRows
private theorem box17503_2_gram888_right_eq : splitChild? row17503Orientation.signs box17503_2_gram888_run0 0 0 1 8 (133067410655974) true = box17503_2_gram888_right := by decide +kernel

private def box17503_2_gram889_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram888_left.bind (run row17503Orientation.signs 8 0x82a992a8a298a2859285a943954354a1a9819381438182a053a8918484a1a381a0818031))).map Grid.toRows)
private def box17503_2_gram889_run0 : Option (Grid 11) := box17503_2_gram889_run0Rows.map Grid.ofRows
private theorem box17503_2_gram889_run0_eq : (box17503_2_gram888_left.bind (run row17503Orientation.signs 8 0x82a992a8a298a2859285a943954354a1a9819381438182a053a8918484a1a381a0818031)) = box17503_2_gram889_run0 := by decide +kernel

private def box17503_2_gram889_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram889_run0.bind (run row17503Orientation.signs 8 0x82a992a8a298a2859285a943954354a1a9819381))).map Grid.toRows)
private def box17503_2_gram889_run8 : Option (Grid 11) := box17503_2_gram889_run8Rows.map Grid.ofRows
private theorem box17503_2_gram889_run8_eq : (box17503_2_gram889_run0.bind (run row17503Orientation.signs 8 0x82a992a8a298a2859285a943954354a1a9819381)) = box17503_2_gram889_run8 := by decide +kernel

private def box17503_2_gram889_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram889_run8.bind (run row17503Orientation.signs 2 0x82a992a8))).map Grid.toRows)
private def box17503_2_gram889_run16 : Option (Grid 11) := box17503_2_gram889_run16Rows.map Grid.ofRows
private theorem box17503_2_gram889_run16_eq : (box17503_2_gram889_run8.bind (run row17503Orientation.signs 2 0x82a992a8)) = box17503_2_gram889_run16 := by decide +kernel

private theorem box17503_2_gram889_run : box17503_2_gram888_left.bind (run row17503Orientation.signs 18 0x82a992a8a298a2859285a943954354a1a9819381438182a053a8918484a1a381a0818031) = box17503_2_gram889_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x82a992a8a298a2859285a943954354a1a9819381438182a053a8918484a1a381a0818031 box17503_2_gram889_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x82a992a8a298a2859285a943954354a1a9819381 box17503_2_gram889_run8_eq (box17503_2_gram889_run16_eq))

def box17503_2_gram889 : Tree 11 := .close 18 0x82a992a8a298a2859285a943954354a1a9819381438182a053a8918484a1a381a0818031
private theorem box17503_2_gram889_checked : box17503_2_gram889.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram888_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram889_run (by decide +kernel)

private def box17503_2_gram890_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram888_right.bind (run row17503Orientation.signs 8 0x321032a921a993a891a8a298a285928591a4a943954354a1438182a093a853a8a94384a1a981a38193814381a0818031))).map Grid.toRows)
private def box17503_2_gram890_run0 : Option (Grid 11) := box17503_2_gram890_run0Rows.map Grid.ofRows
private theorem box17503_2_gram890_run0_eq : (box17503_2_gram888_right.bind (run row17503Orientation.signs 8 0x321032a921a993a891a8a298a285928591a4a943954354a1438182a093a853a8a94384a1a981a38193814381a0818031)) = box17503_2_gram890_run0 := by decide +kernel

private def box17503_2_gram890_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram890_run0.bind (run row17503Orientation.signs 8 0x321032a921a993a891a8a298a285928591a4a943954354a1438182a093a853a8))).map Grid.toRows)
private def box17503_2_gram890_run8 : Option (Grid 11) := box17503_2_gram890_run8Rows.map Grid.ofRows
private theorem box17503_2_gram890_run8_eq : (box17503_2_gram890_run0.bind (run row17503Orientation.signs 8 0x321032a921a993a891a8a298a285928591a4a943954354a1438182a093a853a8)) = box17503_2_gram890_run8 := by decide +kernel

private def box17503_2_gram890_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram890_run8.bind (run row17503Orientation.signs 8 0x321032a921a993a891a8a298a2859285))).map Grid.toRows)
private def box17503_2_gram890_run16 : Option (Grid 11) := box17503_2_gram890_run16Rows.map Grid.ofRows
private theorem box17503_2_gram890_run16_eq : (box17503_2_gram890_run8.bind (run row17503Orientation.signs 8 0x321032a921a993a891a8a298a2859285)) = box17503_2_gram890_run16 := by decide +kernel

private theorem box17503_2_gram890_run : box17503_2_gram888_right.bind (run row17503Orientation.signs 24 0x321032a921a993a891a8a298a285928591a4a943954354a1438182a093a853a8a94384a1a981a38193814381a0818031) = box17503_2_gram890_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x321032a921a993a891a8a298a285928591a4a943954354a1438182a093a853a8a94384a1a981a38193814381a0818031 box17503_2_gram890_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x321032a921a993a891a8a298a285928591a4a943954354a1438182a093a853a8 box17503_2_gram890_run8_eq (box17503_2_gram890_run16_eq))

def box17503_2_gram890 : Tree 11 := .close 24 0x321032a921a993a891a8a298a285928591a4a943954354a1438182a093a853a8a94384a1a981a38193814381a0818031
private theorem box17503_2_gram890_checked : box17503_2_gram890.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram888_right = true :=
  Tree.checkToFrom_close_eq box17503_2_gram890_run (by decide +kernel)

def box17503_2_gram888 : Tree 11 := .split 8 0xa28591a4a98182a0a25151a891a484a1 1 8 (133067410655974) box17503_2_gram889 box17503_2_gram890
private theorem box17503_2_gram888_checked : box17503_2_gram888.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram887_left = true :=
  Tree.checkToFrom_split_eq box17503_2_gram888_run box17503_2_gram888_left_eq box17503_2_gram888_right_eq box17503_2_gram889_checked box17503_2_gram890_checked

private def box17503_2_gram891_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram887_right.bind (run row17503Orientation.signs 4 0xa28582a0a25151a8))).map Grid.toRows)
private def box17503_2_gram891_run0 : Option (Grid 11) := box17503_2_gram891_run0Rows.map Grid.ofRows
private theorem box17503_2_gram891_run0_eq : (box17503_2_gram887_right.bind (run row17503Orientation.signs 4 0xa28582a0a25151a8)) = box17503_2_gram891_run0 := by decide +kernel

private theorem box17503_2_gram891_run : box17503_2_gram887_right.bind (run row17503Orientation.signs 4 0xa28582a0a25151a8) = box17503_2_gram891_run0 :=
  box17503_2_gram891_run0_eq

private def box17503_2_gram891_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram891_run0 0 0 1 8 (133067410655974) false).map Grid.toRows)
private def box17503_2_gram891_left : Option (Grid 11) := box17503_2_gram891_leftRows.map Grid.ofRows
private theorem box17503_2_gram891_left_eq : splitChild? row17503Orientation.signs box17503_2_gram891_run0 0 0 1 8 (133067410655974) false = box17503_2_gram891_left := by decide +kernel

private def box17503_2_gram891_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram891_run0 0 0 1 8 (133067410655974) true).map Grid.toRows)
private def box17503_2_gram891_right : Option (Grid 11) := box17503_2_gram891_rightRows.map Grid.ofRows
private theorem box17503_2_gram891_right_eq : splitChild? row17503Orientation.signs box17503_2_gram891_run0 0 0 1 8 (133067410655974) true = box17503_2_gram891_right := by decide +kernel

private def box17503_2_gram892_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram891_left.bind (run row17503Orientation.signs 8 0x82a992a8a298a2859285a943954354a1a9819381438182a053a8918484a1a381a0818031))).map Grid.toRows)
private def box17503_2_gram892_run0 : Option (Grid 11) := box17503_2_gram892_run0Rows.map Grid.ofRows
private theorem box17503_2_gram892_run0_eq : (box17503_2_gram891_left.bind (run row17503Orientation.signs 8 0x82a992a8a298a2859285a943954354a1a9819381438182a053a8918484a1a381a0818031)) = box17503_2_gram892_run0 := by decide +kernel

private def box17503_2_gram892_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram892_run0.bind (run row17503Orientation.signs 8 0x82a992a8a298a2859285a943954354a1a9819381))).map Grid.toRows)
private def box17503_2_gram892_run8 : Option (Grid 11) := box17503_2_gram892_run8Rows.map Grid.ofRows
private theorem box17503_2_gram892_run8_eq : (box17503_2_gram892_run0.bind (run row17503Orientation.signs 8 0x82a992a8a298a2859285a943954354a1a9819381)) = box17503_2_gram892_run8 := by decide +kernel

private def box17503_2_gram892_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram892_run8.bind (run row17503Orientation.signs 2 0x82a992a8))).map Grid.toRows)
private def box17503_2_gram892_run16 : Option (Grid 11) := box17503_2_gram892_run16Rows.map Grid.ofRows
private theorem box17503_2_gram892_run16_eq : (box17503_2_gram892_run8.bind (run row17503Orientation.signs 2 0x82a992a8)) = box17503_2_gram892_run16 := by decide +kernel

private theorem box17503_2_gram892_run : box17503_2_gram891_left.bind (run row17503Orientation.signs 18 0x82a992a8a298a2859285a943954354a1a9819381438182a053a8918484a1a381a0818031) = box17503_2_gram892_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x82a992a8a298a2859285a943954354a1a9819381438182a053a8918484a1a381a0818031 box17503_2_gram892_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x82a992a8a298a2859285a943954354a1a9819381 box17503_2_gram892_run8_eq (box17503_2_gram892_run16_eq))

def box17503_2_gram892 : Tree 11 := .close 18 0x82a992a8a298a2859285a943954354a1a9819381438182a053a8918484a1a381a0818031
private theorem box17503_2_gram892_checked : box17503_2_gram892.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram891_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram892_run (by decide +kernel)

private def box17503_2_gram893_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram891_right.bind (run row17503Orientation.signs 8 0x82a992a8a298a985a2859285a943954354a1a9819381438182a053a8918484a1a381a0818031))).map Grid.toRows)
private def box17503_2_gram893_run0 : Option (Grid 11) := box17503_2_gram893_run0Rows.map Grid.ofRows
private theorem box17503_2_gram893_run0_eq : (box17503_2_gram891_right.bind (run row17503Orientation.signs 8 0x82a992a8a298a985a2859285a943954354a1a9819381438182a053a8918484a1a381a0818031)) = box17503_2_gram893_run0 := by decide +kernel

private def box17503_2_gram893_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram893_run0.bind (run row17503Orientation.signs 8 0x82a992a8a298a985a2859285a943954354a1a9819381))).map Grid.toRows)
private def box17503_2_gram893_run8 : Option (Grid 11) := box17503_2_gram893_run8Rows.map Grid.ofRows
private theorem box17503_2_gram893_run8_eq : (box17503_2_gram893_run0.bind (run row17503Orientation.signs 8 0x82a992a8a298a985a2859285a943954354a1a9819381)) = box17503_2_gram893_run8 := by decide +kernel

private def box17503_2_gram893_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram893_run8.bind (run row17503Orientation.signs 3 0x82a992a8a298))).map Grid.toRows)
private def box17503_2_gram893_run16 : Option (Grid 11) := box17503_2_gram893_run16Rows.map Grid.ofRows
private theorem box17503_2_gram893_run16_eq : (box17503_2_gram893_run8.bind (run row17503Orientation.signs 3 0x82a992a8a298)) = box17503_2_gram893_run16 := by decide +kernel

private theorem box17503_2_gram893_run : box17503_2_gram891_right.bind (run row17503Orientation.signs 19 0x82a992a8a298a985a2859285a943954354a1a9819381438182a053a8918484a1a381a0818031) = box17503_2_gram893_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x82a992a8a298a985a2859285a943954354a1a9819381438182a053a8918484a1a381a0818031 box17503_2_gram893_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x82a992a8a298a985a2859285a943954354a1a9819381 box17503_2_gram893_run8_eq (box17503_2_gram893_run16_eq))

def box17503_2_gram893 : Tree 11 := .close 19 0x82a992a8a298a985a2859285a943954354a1a9819381438182a053a8918484a1a381a0818031
private theorem box17503_2_gram893_checked : box17503_2_gram893.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram891_right = true :=
  Tree.checkToFrom_close_eq box17503_2_gram893_run (by decide +kernel)

def box17503_2_gram891 : Tree 11 := .split 4 0xa28582a0a25151a8 1 8 (133067410655974) box17503_2_gram892 box17503_2_gram893
private theorem box17503_2_gram891_checked : box17503_2_gram891.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram887_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram891_run box17503_2_gram891_left_eq box17503_2_gram891_right_eq box17503_2_gram892_checked box17503_2_gram893_checked

def box17503_2_gram887 : Tree 11 := .split 3 0x51a454a1a081 8 10 (-53481017520957) box17503_2_gram888 box17503_2_gram891
private theorem box17503_2_gram887_checked : box17503_2_gram887.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram886_left = true :=
  Tree.checkToFrom_split_eq box17503_2_gram887_run box17503_2_gram887_left_eq box17503_2_gram887_right_eq box17503_2_gram888_checked box17503_2_gram891_checked

private def box17503_2_gram894_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram886_right.bind (run row17503Orientation.signs 8 0x84a551a454a150a151a454a151a8a041a031))).map Grid.toRows)
private def box17503_2_gram894_run0 : Option (Grid 11) := box17503_2_gram894_run0Rows.map Grid.ofRows
private theorem box17503_2_gram894_run0_eq : (box17503_2_gram886_right.bind (run row17503Orientation.signs 8 0x84a551a454a150a151a454a151a8a041a031)) = box17503_2_gram894_run0 := by decide +kernel

private def box17503_2_gram894_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram894_run0.bind (run row17503Orientation.signs 1 0x84a5))).map Grid.toRows)
private def box17503_2_gram894_run8 : Option (Grid 11) := box17503_2_gram894_run8Rows.map Grid.ofRows
private theorem box17503_2_gram894_run8_eq : (box17503_2_gram894_run0.bind (run row17503Orientation.signs 1 0x84a5)) = box17503_2_gram894_run8 := by decide +kernel

private theorem box17503_2_gram894_run : box17503_2_gram886_right.bind (run row17503Orientation.signs 9 0x84a551a454a150a151a454a151a8a041a031) = box17503_2_gram894_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x84a551a454a150a151a454a151a8a041a031 box17503_2_gram894_run0_eq (box17503_2_gram894_run8_eq)

private def box17503_2_gram894_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram894_run8 0 0 8 10 (-53481017520957) false).map Grid.toRows)
private def box17503_2_gram894_left : Option (Grid 11) := box17503_2_gram894_leftRows.map Grid.ofRows
private theorem box17503_2_gram894_left_eq : splitChild? row17503Orientation.signs box17503_2_gram894_run8 0 0 8 10 (-53481017520957) false = box17503_2_gram894_left := by decide +kernel

private def box17503_2_gram894_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram894_run8 0 0 8 10 (-53481017520957) true).map Grid.toRows)
private def box17503_2_gram894_right : Option (Grid 11) := box17503_2_gram894_rightRows.map Grid.ofRows
private theorem box17503_2_gram894_right_eq : splitChild? row17503Orientation.signs box17503_2_gram894_run8 0 0 8 10 (-53481017520957) true = box17503_2_gram894_right := by decide +kernel

private def box17503_2_gram895_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram894_left.bind (run row17503Orientation.signs 8 0x321091a4a941215053a850a891a484a34381a371a941503153a891a851a891a4718387a184a1a381))).map Grid.toRows)
private def box17503_2_gram895_run0 : Option (Grid 11) := box17503_2_gram895_run0Rows.map Grid.ofRows
private theorem box17503_2_gram895_run0_eq : (box17503_2_gram894_left.bind (run row17503Orientation.signs 8 0x321091a4a941215053a850a891a484a34381a371a941503153a891a851a891a4718387a184a1a381)) = box17503_2_gram895_run0 := by decide +kernel

private def box17503_2_gram895_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram895_run0.bind (run row17503Orientation.signs 8 0x321091a4a941215053a850a891a484a34381a371a9415031))).map Grid.toRows)
private def box17503_2_gram895_run8 : Option (Grid 11) := box17503_2_gram895_run8Rows.map Grid.ofRows
private theorem box17503_2_gram895_run8_eq : (box17503_2_gram895_run0.bind (run row17503Orientation.signs 8 0x321091a4a941215053a850a891a484a34381a371a9415031)) = box17503_2_gram895_run8 := by decide +kernel

private def box17503_2_gram895_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram895_run8.bind (run row17503Orientation.signs 4 0x321091a4a9412150))).map Grid.toRows)
private def box17503_2_gram895_run16 : Option (Grid 11) := box17503_2_gram895_run16Rows.map Grid.ofRows
private theorem box17503_2_gram895_run16_eq : (box17503_2_gram895_run8.bind (run row17503Orientation.signs 4 0x321091a4a9412150)) = box17503_2_gram895_run16 := by decide +kernel

private theorem box17503_2_gram895_run : box17503_2_gram894_left.bind (run row17503Orientation.signs 20 0x321091a4a941215053a850a891a484a34381a371a941503153a891a851a891a4718387a184a1a381) = box17503_2_gram895_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x321091a4a941215053a850a891a484a34381a371a941503153a891a851a891a4718387a184a1a381 box17503_2_gram895_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x321091a4a941215053a850a891a484a34381a371a9415031 box17503_2_gram895_run8_eq (box17503_2_gram895_run16_eq))

private def box17503_2_gram895_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram895_run16 0 0 1 8 (133067410655974) false).map Grid.toRows)
private def box17503_2_gram895_left : Option (Grid 11) := box17503_2_gram895_leftRows.map Grid.ofRows
private theorem box17503_2_gram895_left_eq : splitChild? row17503Orientation.signs box17503_2_gram895_run16 0 0 1 8 (133067410655974) false = box17503_2_gram895_left := by decide +kernel

private def box17503_2_gram895_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram895_run16 0 0 1 8 (133067410655974) true).map Grid.toRows)
private def box17503_2_gram895_right : Option (Grid 11) := box17503_2_gram895_rightRows.map Grid.ofRows
private theorem box17503_2_gram895_right_eq : splitChild? row17503Orientation.signs box17503_2_gram895_run16 0 0 1 8 (133067410655974) true = box17503_2_gram895_right := by decide +kernel

private def box17503_2_gram896_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram895_left.bind (run row17503Orientation.signs 8 0x321032a921a9a28591a4a943438182a0a250215050a8a98595a3a94384a1a38193814381a0818031))).map Grid.toRows)
private def box17503_2_gram896_run0 : Option (Grid 11) := box17503_2_gram896_run0Rows.map Grid.ofRows
private theorem box17503_2_gram896_run0_eq : (box17503_2_gram895_left.bind (run row17503Orientation.signs 8 0x321032a921a9a28591a4a943438182a0a250215050a8a98595a3a94384a1a38193814381a0818031)) = box17503_2_gram896_run0 := by decide +kernel

private def box17503_2_gram896_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram896_run0.bind (run row17503Orientation.signs 8 0x321032a921a9a28591a4a943438182a0a250215050a8a985))).map Grid.toRows)
private def box17503_2_gram896_run8 : Option (Grid 11) := box17503_2_gram896_run8Rows.map Grid.ofRows
private theorem box17503_2_gram896_run8_eq : (box17503_2_gram896_run0.bind (run row17503Orientation.signs 8 0x321032a921a9a28591a4a943438182a0a250215050a8a985)) = box17503_2_gram896_run8 := by decide +kernel

private def box17503_2_gram896_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram896_run8.bind (run row17503Orientation.signs 4 0x321032a921a9a285))).map Grid.toRows)
private def box17503_2_gram896_run16 : Option (Grid 11) := box17503_2_gram896_run16Rows.map Grid.ofRows
private theorem box17503_2_gram896_run16_eq : (box17503_2_gram896_run8.bind (run row17503Orientation.signs 4 0x321032a921a9a285)) = box17503_2_gram896_run16 := by decide +kernel

private theorem box17503_2_gram896_run : box17503_2_gram895_left.bind (run row17503Orientation.signs 20 0x321032a921a9a28591a4a943438182a0a250215050a8a98595a3a94384a1a38193814381a0818031) = box17503_2_gram896_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x321032a921a9a28591a4a943438182a0a250215050a8a98595a3a94384a1a38193814381a0818031 box17503_2_gram896_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x321032a921a9a28591a4a943438182a0a250215050a8a985 box17503_2_gram896_run8_eq (box17503_2_gram896_run16_eq))

def box17503_2_gram896 : Tree 11 := .close 20 0x321032a921a9a28591a4a943438182a0a250215050a8a98595a3a94384a1a38193814381a0818031
private theorem box17503_2_gram896_checked : box17503_2_gram896.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram895_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram896_run (by decide +kernel)

private def box17503_2_gram897_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram895_right.bind (run row17503Orientation.signs 8 0x109891a4a943905243819081a37192319031215095a893a891a851a850a8a98591a451a495a354a37183a94387a184a1a38193814381a0818031))).map Grid.toRows)
private def box17503_2_gram897_run0 : Option (Grid 11) := box17503_2_gram897_run0Rows.map Grid.ofRows
private theorem box17503_2_gram897_run0_eq : (box17503_2_gram895_right.bind (run row17503Orientation.signs 8 0x109891a4a943905243819081a37192319031215095a893a891a851a850a8a98591a451a495a354a37183a94387a184a1a38193814381a0818031)) = box17503_2_gram897_run0 := by decide +kernel

private def box17503_2_gram897_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram897_run0.bind (run row17503Orientation.signs 8 0x109891a4a943905243819081a37192319031215095a893a891a851a850a8a98591a451a495a354a37183))).map Grid.toRows)
private def box17503_2_gram897_run8 : Option (Grid 11) := box17503_2_gram897_run8Rows.map Grid.ofRows
private theorem box17503_2_gram897_run8_eq : (box17503_2_gram897_run0.bind (run row17503Orientation.signs 8 0x109891a4a943905243819081a37192319031215095a893a891a851a850a8a98591a451a495a354a37183)) = box17503_2_gram897_run8 := by decide +kernel

private def box17503_2_gram897_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram897_run8.bind (run row17503Orientation.signs 8 0x109891a4a943905243819081a37192319031215095a893a891a8))).map Grid.toRows)
private def box17503_2_gram897_run16 : Option (Grid 11) := box17503_2_gram897_run16Rows.map Grid.ofRows
private theorem box17503_2_gram897_run16_eq : (box17503_2_gram897_run8.bind (run row17503Orientation.signs 8 0x109891a4a943905243819081a37192319031215095a893a891a8)) = box17503_2_gram897_run16 := by decide +kernel

private def box17503_2_gram897_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram897_run16.bind (run row17503Orientation.signs 5 0x109891a4a94390524381))).map Grid.toRows)
private def box17503_2_gram897_run24 : Option (Grid 11) := box17503_2_gram897_run24Rows.map Grid.ofRows
private theorem box17503_2_gram897_run24_eq : (box17503_2_gram897_run16.bind (run row17503Orientation.signs 5 0x109891a4a94390524381)) = box17503_2_gram897_run24 := by decide +kernel

private theorem box17503_2_gram897_run : box17503_2_gram895_right.bind (run row17503Orientation.signs 29 0x109891a4a943905243819081a37192319031215095a893a891a851a850a8a98591a451a495a354a37183a94387a184a1a38193814381a0818031) = box17503_2_gram897_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x109891a4a943905243819081a37192319031215095a893a891a851a850a8a98591a451a495a354a37183a94387a184a1a38193814381a0818031 box17503_2_gram897_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x109891a4a943905243819081a37192319031215095a893a891a851a850a8a98591a451a495a354a37183 box17503_2_gram897_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x109891a4a943905243819081a37192319031215095a893a891a8 box17503_2_gram897_run16_eq (box17503_2_gram897_run24_eq)))

def box17503_2_gram897 : Tree 11 := .close 29 0x109891a4a943905243819081a37192319031215095a893a891a851a850a8a98591a451a495a354a37183a94387a184a1a38193814381a0818031
private theorem box17503_2_gram897_checked : box17503_2_gram897.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram895_right = true :=
  Tree.checkToFrom_close_eq box17503_2_gram897_run (by decide +kernel)

def box17503_2_gram895 : Tree 11 := .split 20 0x321091a4a941215053a850a891a484a34381a371a941503153a891a851a891a4718387a184a1a381 1 8 (133067410655974) box17503_2_gram896 box17503_2_gram897
private theorem box17503_2_gram895_checked : box17503_2_gram895.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram894_left = true :=
  Tree.checkToFrom_split_eq box17503_2_gram895_run box17503_2_gram895_left_eq box17503_2_gram895_right_eq box17503_2_gram896_checked box17503_2_gram897_checked

private def box17503_2_gram898_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram894_right.bind (run row17503Orientation.signs 8 0xa28591a4a98182a0a28591a4a98182a091a4a981a251215050a891a450a1a98151a891a4a081))).map Grid.toRows)
private def box17503_2_gram898_run0 : Option (Grid 11) := box17503_2_gram898_run0Rows.map Grid.ofRows
private theorem box17503_2_gram898_run0_eq : (box17503_2_gram894_right.bind (run row17503Orientation.signs 8 0xa28591a4a98182a0a28591a4a98182a091a4a981a251215050a891a450a1a98151a891a4a081)) = box17503_2_gram898_run0 := by decide +kernel

private def box17503_2_gram898_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram898_run0.bind (run row17503Orientation.signs 8 0xa28591a4a98182a0a28591a4a98182a091a4a981a251))).map Grid.toRows)
private def box17503_2_gram898_run8 : Option (Grid 11) := box17503_2_gram898_run8Rows.map Grid.ofRows
private theorem box17503_2_gram898_run8_eq : (box17503_2_gram898_run0.bind (run row17503Orientation.signs 8 0xa28591a4a98182a0a28591a4a98182a091a4a981a251)) = box17503_2_gram898_run8 := by decide +kernel

private def box17503_2_gram898_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram898_run8.bind (run row17503Orientation.signs 3 0xa28591a4a981))).map Grid.toRows)
private def box17503_2_gram898_run16 : Option (Grid 11) := box17503_2_gram898_run16Rows.map Grid.ofRows
private theorem box17503_2_gram898_run16_eq : (box17503_2_gram898_run8.bind (run row17503Orientation.signs 3 0xa28591a4a981)) = box17503_2_gram898_run16 := by decide +kernel

private theorem box17503_2_gram898_run : box17503_2_gram894_right.bind (run row17503Orientation.signs 19 0xa28591a4a98182a0a28591a4a98182a091a4a981a251215050a891a450a1a98151a891a4a081) = box17503_2_gram898_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0xa28591a4a98182a0a28591a4a98182a091a4a981a251215050a891a450a1a98151a891a4a081 box17503_2_gram898_run0_eq (run_from_eq row17503Orientation.signs 8 3 0xa28591a4a98182a0a28591a4a98182a091a4a981a251 box17503_2_gram898_run8_eq (box17503_2_gram898_run16_eq))

private def box17503_2_gram898_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram898_run16 0 0 1 8 (133067410655974) false).map Grid.toRows)
private def box17503_2_gram898_left : Option (Grid 11) := box17503_2_gram898_leftRows.map Grid.ofRows
private theorem box17503_2_gram898_left_eq : splitChild? row17503Orientation.signs box17503_2_gram898_run16 0 0 1 8 (133067410655974) false = box17503_2_gram898_left := by decide +kernel

private def box17503_2_gram898_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram898_run16 0 0 1 8 (133067410655974) true).map Grid.toRows)
private def box17503_2_gram898_right : Option (Grid 11) := box17503_2_gram898_rightRows.map Grid.ofRows
private theorem box17503_2_gram898_right_eq : splitChild? row17503Orientation.signs box17503_2_gram898_run16 0 0 1 8 (133067410655974) true = box17503_2_gram898_right := by decide +kernel

private def box17503_2_gram899_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram898_left.bind (run row17503Orientation.signs 8 0x82a992a8a298a2859285a943954354a1a9819381438182a053a8918484a1a381a0818031))).map Grid.toRows)
private def box17503_2_gram899_run0 : Option (Grid 11) := box17503_2_gram899_run0Rows.map Grid.ofRows
private theorem box17503_2_gram899_run0_eq : (box17503_2_gram898_left.bind (run row17503Orientation.signs 8 0x82a992a8a298a2859285a943954354a1a9819381438182a053a8918484a1a381a0818031)) = box17503_2_gram899_run0 := by decide +kernel

private def box17503_2_gram899_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram899_run0.bind (run row17503Orientation.signs 8 0x82a992a8a298a2859285a943954354a1a9819381))).map Grid.toRows)
private def box17503_2_gram899_run8 : Option (Grid 11) := box17503_2_gram899_run8Rows.map Grid.ofRows
private theorem box17503_2_gram899_run8_eq : (box17503_2_gram899_run0.bind (run row17503Orientation.signs 8 0x82a992a8a298a2859285a943954354a1a9819381)) = box17503_2_gram899_run8 := by decide +kernel

private def box17503_2_gram899_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram899_run8.bind (run row17503Orientation.signs 2 0x82a992a8))).map Grid.toRows)
private def box17503_2_gram899_run16 : Option (Grid 11) := box17503_2_gram899_run16Rows.map Grid.ofRows
private theorem box17503_2_gram899_run16_eq : (box17503_2_gram899_run8.bind (run row17503Orientation.signs 2 0x82a992a8)) = box17503_2_gram899_run16 := by decide +kernel

private theorem box17503_2_gram899_run : box17503_2_gram898_left.bind (run row17503Orientation.signs 18 0x82a992a8a298a2859285a943954354a1a9819381438182a053a8918484a1a381a0818031) = box17503_2_gram899_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x82a992a8a298a2859285a943954354a1a9819381438182a053a8918484a1a381a0818031 box17503_2_gram899_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x82a992a8a298a2859285a943954354a1a9819381 box17503_2_gram899_run8_eq (box17503_2_gram899_run16_eq))

def box17503_2_gram899 : Tree 11 := .close 18 0x82a992a8a298a2859285a943954354a1a9819381438182a053a8918484a1a381a0818031
private theorem box17503_2_gram899_checked : box17503_2_gram899.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram898_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram899_run (by decide +kernel)

private def box17503_2_gram900_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram898_right.bind (run row17503Orientation.signs 8 0x321032a9219882a5a285928591a495a3a293a943438182a0215093a853a891a851a8a94384a1a981a38193814381a0818031))).map Grid.toRows)
private def box17503_2_gram900_run0 : Option (Grid 11) := box17503_2_gram900_run0Rows.map Grid.ofRows
private theorem box17503_2_gram900_run0_eq : (box17503_2_gram898_right.bind (run row17503Orientation.signs 8 0x321032a9219882a5a285928591a495a3a293a943438182a0215093a853a891a851a8a94384a1a981a38193814381a0818031)) = box17503_2_gram900_run0 := by decide +kernel

private def box17503_2_gram900_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram900_run0.bind (run row17503Orientation.signs 8 0x321032a9219882a5a285928591a495a3a293a943438182a0215093a853a891a851a8))).map Grid.toRows)
private def box17503_2_gram900_run8 : Option (Grid 11) := box17503_2_gram900_run8Rows.map Grid.ofRows
private theorem box17503_2_gram900_run8_eq : (box17503_2_gram900_run0.bind (run row17503Orientation.signs 8 0x321032a9219882a5a285928591a495a3a293a943438182a0215093a853a891a851a8)) = box17503_2_gram900_run8 := by decide +kernel

private def box17503_2_gram900_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram900_run8.bind (run row17503Orientation.signs 8 0x321032a9219882a5a285928591a495a3a293))).map Grid.toRows)
private def box17503_2_gram900_run16 : Option (Grid 11) := box17503_2_gram900_run16Rows.map Grid.ofRows
private theorem box17503_2_gram900_run16_eq : (box17503_2_gram900_run8.bind (run row17503Orientation.signs 8 0x321032a9219882a5a285928591a495a3a293)) = box17503_2_gram900_run16 := by decide +kernel

private def box17503_2_gram900_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram900_run16.bind (run row17503Orientation.signs 1 0x3210))).map Grid.toRows)
private def box17503_2_gram900_run24 : Option (Grid 11) := box17503_2_gram900_run24Rows.map Grid.ofRows
private theorem box17503_2_gram900_run24_eq : (box17503_2_gram900_run16.bind (run row17503Orientation.signs 1 0x3210)) = box17503_2_gram900_run24 := by decide +kernel

private theorem box17503_2_gram900_run : box17503_2_gram898_right.bind (run row17503Orientation.signs 25 0x321032a9219882a5a285928591a495a3a293a943438182a0215093a853a891a851a8a94384a1a981a38193814381a0818031) = box17503_2_gram900_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x321032a9219882a5a285928591a495a3a293a943438182a0215093a853a891a851a8a94384a1a981a38193814381a0818031 box17503_2_gram900_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x321032a9219882a5a285928591a495a3a293a943438182a0215093a853a891a851a8 box17503_2_gram900_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x321032a9219882a5a285928591a495a3a293 box17503_2_gram900_run16_eq (box17503_2_gram900_run24_eq)))

def box17503_2_gram900 : Tree 11 := .close 25 0x321032a9219882a5a285928591a495a3a293a943438182a0215093a853a891a851a8a94384a1a981a38193814381a0818031
private theorem box17503_2_gram900_checked : box17503_2_gram900.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram898_right = true :=
  Tree.checkToFrom_close_eq box17503_2_gram900_run (by decide +kernel)

def box17503_2_gram898 : Tree 11 := .split 19 0xa28591a4a98182a0a28591a4a98182a091a4a981a251215050a891a450a1a98151a891a4a081 1 8 (133067410655974) box17503_2_gram899 box17503_2_gram900
private theorem box17503_2_gram898_checked : box17503_2_gram898.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram894_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram898_run box17503_2_gram898_left_eq box17503_2_gram898_right_eq box17503_2_gram899_checked box17503_2_gram900_checked

def box17503_2_gram894 : Tree 11 := .split 9 0x84a551a454a150a151a454a151a8a041a031 8 10 (-53481017520957) box17503_2_gram895 box17503_2_gram898
private theorem box17503_2_gram894_checked : box17503_2_gram894.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram886_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram894_run box17503_2_gram894_left_eq box17503_2_gram894_right_eq box17503_2_gram895_checked box17503_2_gram898_checked

def box17503_2_gram886 : Tree 11 := .split 2 0x51a48031 1 10 (182595846254938) box17503_2_gram887 box17503_2_gram894
private theorem box17503_2_gram886_checked : box17503_2_gram886.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram880_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram886_run box17503_2_gram886_left_eq box17503_2_gram886_right_eq box17503_2_gram887_checked box17503_2_gram894_checked

def box17503_2_gram880 : Tree 11 := .split 0 0x0 1 8 (120579426961502) box17503_2_gram881 box17503_2_gram886
private theorem box17503_2_gram880_checked : box17503_2_gram880.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram858_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram880_run box17503_2_gram880_left_eq box17503_2_gram880_right_eq box17503_2_gram881_checked box17503_2_gram886_checked

def box17503_2_gram858 : Tree 11 := .split 1 0xa041 8 10 (-66392500394355) box17503_2_gram859 box17503_2_gram880
theorem box17503_2_gram858_checked : box17503_2_gram858.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram824_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram858_run box17503_2_gram858_left_eq box17503_2_gram858_right_eq box17503_2_gram859_checked box17503_2_gram880_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
