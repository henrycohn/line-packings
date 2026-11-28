module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box12.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box12.Bounds

/-! # Gram checks for row 17503 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_12_gram945_run : box17503_12_gram917_right.bind (run row17503Orientation.signs 0 0x0) = box17503_12_gram917_right :=
  run_from_zero row17503Orientation.signs 0 box17503_12_gram917_right

private def box17503_12_gram945_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram917_right 0 0 1 8 (127412003606019) false).map Grid.toRows)
private def box17503_12_gram945_left : Option (Grid 11) := box17503_12_gram945_leftRows.map Grid.ofRows
private theorem box17503_12_gram945_left_eq : splitChild? row17503Orientation.signs box17503_12_gram917_right 0 0 1 8 (127412003606019) false = box17503_12_gram945_left := by decide +kernel

private def box17503_12_gram945_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram917_right 0 0 1 8 (127412003606019) true).map Grid.toRows)
private def box17503_12_gram945_right : Option (Grid 11) := box17503_12_gram945_rightRows.map Grid.ofRows
private theorem box17503_12_gram945_right_eq : splitChild? row17503Orientation.signs box17503_12_gram917_right 0 0 1 8 (127412003606019) true = box17503_12_gram945_right := by decide +kernel

private def box17503_12_gram946_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram945_left.bind (run row17503Orientation.signs 3 0x408184a18031))).map Grid.toRows)
private def box17503_12_gram946_run0 : Option (Grid 11) := box17503_12_gram946_run0Rows.map Grid.ofRows
private theorem box17503_12_gram946_run0_eq : (box17503_12_gram945_left.bind (run row17503Orientation.signs 3 0x408184a18031)) = box17503_12_gram946_run0 := by decide +kernel

private theorem box17503_12_gram946_run : box17503_12_gram945_left.bind (run row17503Orientation.signs 3 0x408184a18031) = box17503_12_gram946_run0 :=
  box17503_12_gram946_run0_eq

private def box17503_12_gram946_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram946_run0 0 0 1 10 (137670265682877) false).map Grid.toRows)
private def box17503_12_gram946_left : Option (Grid 11) := box17503_12_gram946_leftRows.map Grid.ofRows
private theorem box17503_12_gram946_left_eq : splitChild? row17503Orientation.signs box17503_12_gram946_run0 0 0 1 10 (137670265682877) false = box17503_12_gram946_left := by decide +kernel

private def box17503_12_gram946_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram946_run0 0 0 1 10 (137670265682877) true).map Grid.toRows)
private def box17503_12_gram946_right : Option (Grid 11) := box17503_12_gram946_rightRows.map Grid.ofRows
private theorem box17503_12_gram946_right_eq : splitChild? row17503Orientation.signs box17503_12_gram946_run0 0 0 1 10 (137670265682877) true = box17503_12_gram946_right := by decide +kernel

private def box17503_12_gram947_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram946_left.bind (run row17503Orientation.signs 1 0xa041))).map Grid.toRows)
private def box17503_12_gram947_run0 : Option (Grid 11) := box17503_12_gram947_run0Rows.map Grid.ofRows
private theorem box17503_12_gram947_run0_eq : (box17503_12_gram946_left.bind (run row17503Orientation.signs 1 0xa041)) = box17503_12_gram947_run0 := by decide +kernel

private theorem box17503_12_gram947_run : box17503_12_gram946_left.bind (run row17503Orientation.signs 1 0xa041) = box17503_12_gram947_run0 :=
  box17503_12_gram947_run0_eq

private def box17503_12_gram947_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram947_run0 0 0 8 10 (-112815980040714) false).map Grid.toRows)
private def box17503_12_gram947_left : Option (Grid 11) := box17503_12_gram947_leftRows.map Grid.ofRows
private theorem box17503_12_gram947_left_eq : splitChild? row17503Orientation.signs box17503_12_gram947_run0 0 0 8 10 (-112815980040714) false = box17503_12_gram947_left := by decide +kernel

private def box17503_12_gram947_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram947_run0 0 0 8 10 (-112815980040714) true).map Grid.toRows)
private def box17503_12_gram947_right : Option (Grid 11) := box17503_12_gram947_rightRows.map Grid.ofRows
private theorem box17503_12_gram947_right_eq : splitChild? row17503Orientation.signs box17503_12_gram947_run0 0 0 8 10 (-112815980040714) true = box17503_12_gram947_right := by decide +kernel

private def box17503_12_gram948_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram947_left.bind (run row17503Orientation.signs 8 0xa09292a190a1a941a041a980918021404210409890a2905292a142a1a9412180a285954391a282a042a021a0a980a28543814081904184a082a0a285408184a082a054a19381a25153a851a850a882a5a381a081))).map Grid.toRows)
private def box17503_12_gram948_run0 : Option (Grid 11) := box17503_12_gram948_run0Rows.map Grid.ofRows
private theorem box17503_12_gram948_run0_eq : (box17503_12_gram947_left.bind (run row17503Orientation.signs 8 0xa09292a190a1a941a041a980918021404210409890a2905292a142a1a9412180a285954391a282a042a021a0a980a28543814081904184a082a0a285408184a082a054a19381a25153a851a850a882a5a381a081)) = box17503_12_gram948_run0 := by decide +kernel

private def box17503_12_gram948_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram948_run0.bind (run row17503Orientation.signs 8 0xa09292a190a1a941a041a980918021404210409890a2905292a142a1a9412180a285954391a282a042a021a0a980a28543814081904184a082a0a285408184a082a054a1))).map Grid.toRows)
private def box17503_12_gram948_run8 : Option (Grid 11) := box17503_12_gram948_run8Rows.map Grid.ofRows
private theorem box17503_12_gram948_run8_eq : (box17503_12_gram948_run0.bind (run row17503Orientation.signs 8 0xa09292a190a1a941a041a980918021404210409890a2905292a142a1a9412180a285954391a282a042a021a0a980a28543814081904184a082a0a285408184a082a054a1)) = box17503_12_gram948_run8 := by decide +kernel

private def box17503_12_gram948_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram948_run8.bind (run row17503Orientation.signs 8 0xa09292a190a1a941a041a980918021404210409890a2905292a142a1a9412180a285954391a282a042a021a0a980a28543814081))).map Grid.toRows)
private def box17503_12_gram948_run16 : Option (Grid 11) := box17503_12_gram948_run16Rows.map Grid.ofRows
private theorem box17503_12_gram948_run16_eq : (box17503_12_gram948_run8.bind (run row17503Orientation.signs 8 0xa09292a190a1a941a041a980918021404210409890a2905292a142a1a9412180a285954391a282a042a021a0a980a28543814081)) = box17503_12_gram948_run16 := by decide +kernel

private def box17503_12_gram948_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram948_run16.bind (run row17503Orientation.signs 8 0xa09292a190a1a941a041a980918021404210409890a2905292a142a1a9412180a2859543))).map Grid.toRows)
private def box17503_12_gram948_run24 : Option (Grid 11) := box17503_12_gram948_run24Rows.map Grid.ofRows
private theorem box17503_12_gram948_run24_eq : (box17503_12_gram948_run16.bind (run row17503Orientation.signs 8 0xa09292a190a1a941a041a980918021404210409890a2905292a142a1a9412180a2859543)) = box17503_12_gram948_run24 := by decide +kernel

private def box17503_12_gram948_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram948_run24.bind (run row17503Orientation.signs 8 0xa09292a190a1a941a041a9809180214042104098))).map Grid.toRows)
private def box17503_12_gram948_run32 : Option (Grid 11) := box17503_12_gram948_run32Rows.map Grid.ofRows
private theorem box17503_12_gram948_run32_eq : (box17503_12_gram948_run24.bind (run row17503Orientation.signs 8 0xa09292a190a1a941a041a9809180214042104098)) = box17503_12_gram948_run32 := by decide +kernel

private def box17503_12_gram948_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram948_run32.bind (run row17503Orientation.signs 2 0xa09292a1))).map Grid.toRows)
private def box17503_12_gram948_run40 : Option (Grid 11) := box17503_12_gram948_run40Rows.map Grid.ofRows
private theorem box17503_12_gram948_run40_eq : (box17503_12_gram948_run32.bind (run row17503Orientation.signs 2 0xa09292a1)) = box17503_12_gram948_run40 := by decide +kernel

private theorem box17503_12_gram948_run : box17503_12_gram947_left.bind (run row17503Orientation.signs 42 0xa09292a190a1a941a041a980918021404210409890a2905292a142a1a9412180a285954391a282a042a021a0a980a28543814081904184a082a0a285408184a082a054a19381a25153a851a850a882a5a381a081) = box17503_12_gram948_run40 :=
  run_from_eq row17503Orientation.signs 8 34 0xa09292a190a1a941a041a980918021404210409890a2905292a142a1a9412180a285954391a282a042a021a0a980a28543814081904184a082a0a285408184a082a054a19381a25153a851a850a882a5a381a081 box17503_12_gram948_run0_eq (run_from_eq row17503Orientation.signs 8 26 0xa09292a190a1a941a041a980918021404210409890a2905292a142a1a9412180a285954391a282a042a021a0a980a28543814081904184a082a0a285408184a082a054a1 box17503_12_gram948_run8_eq (run_from_eq row17503Orientation.signs 8 18 0xa09292a190a1a941a041a980918021404210409890a2905292a142a1a9412180a285954391a282a042a021a0a980a28543814081 box17503_12_gram948_run16_eq (run_from_eq row17503Orientation.signs 8 10 0xa09292a190a1a941a041a980918021404210409890a2905292a142a1a9412180a2859543 box17503_12_gram948_run24_eq (run_from_eq row17503Orientation.signs 8 2 0xa09292a190a1a941a041a9809180214042104098 box17503_12_gram948_run32_eq (box17503_12_gram948_run40_eq)))))

def box17503_12_gram948 : Tree 11 := .close 42 0xa09292a190a1a941a041a980918021404210409890a2905292a142a1a9412180a285954391a282a042a021a0a980a28543814081904184a082a0a285408184a082a054a19381a25153a851a850a882a5a381a081
private theorem box17503_12_gram948_checked : box17503_12_gram948.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram947_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram948_run (by decide +kernel)

private def box17503_12_gram949_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram947_right.bind (run row17503Orientation.signs 8 0x809490a2905292a1a94191a221a09580a28582a0a980a2859084408184a082a04081a251904184a051a850a8918484a1a081))).map Grid.toRows)
private def box17503_12_gram949_run0 : Option (Grid 11) := box17503_12_gram949_run0Rows.map Grid.ofRows
private theorem box17503_12_gram949_run0_eq : (box17503_12_gram947_right.bind (run row17503Orientation.signs 8 0x809490a2905292a1a94191a221a09580a28582a0a980a2859084408184a082a04081a251904184a051a850a8918484a1a081)) = box17503_12_gram949_run0 := by decide +kernel

private def box17503_12_gram949_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram949_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a1a94191a221a09580a28582a0a980a2859084408184a082a04081))).map Grid.toRows)
private def box17503_12_gram949_run8 : Option (Grid 11) := box17503_12_gram949_run8Rows.map Grid.ofRows
private theorem box17503_12_gram949_run8_eq : (box17503_12_gram949_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a1a94191a221a09580a28582a0a980a2859084408184a082a04081)) = box17503_12_gram949_run8 := by decide +kernel

private def box17503_12_gram949_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram949_run8.bind (run row17503Orientation.signs 8 0x809490a2905292a1a94191a221a09580a285))).map Grid.toRows)
private def box17503_12_gram949_run16 : Option (Grid 11) := box17503_12_gram949_run16Rows.map Grid.ofRows
private theorem box17503_12_gram949_run16_eq : (box17503_12_gram949_run8.bind (run row17503Orientation.signs 8 0x809490a2905292a1a94191a221a09580a285)) = box17503_12_gram949_run16 := by decide +kernel

private def box17503_12_gram949_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram949_run16.bind (run row17503Orientation.signs 1 0x8094))).map Grid.toRows)
private def box17503_12_gram949_run24 : Option (Grid 11) := box17503_12_gram949_run24Rows.map Grid.ofRows
private theorem box17503_12_gram949_run24_eq : (box17503_12_gram949_run16.bind (run row17503Orientation.signs 1 0x8094)) = box17503_12_gram949_run24 := by decide +kernel

private theorem box17503_12_gram949_run : box17503_12_gram947_right.bind (run row17503Orientation.signs 25 0x809490a2905292a1a94191a221a09580a28582a0a980a2859084408184a082a04081a251904184a051a850a8918484a1a081) = box17503_12_gram949_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x809490a2905292a1a94191a221a09580a28582a0a980a2859084408184a082a04081a251904184a051a850a8918484a1a081 box17503_12_gram949_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x809490a2905292a1a94191a221a09580a28582a0a980a2859084408184a082a04081 box17503_12_gram949_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x809490a2905292a1a94191a221a09580a285 box17503_12_gram949_run16_eq (box17503_12_gram949_run24_eq)))

def box17503_12_gram949 : Tree 11 := .close 25 0x809490a2905292a1a94191a221a09580a28582a0a980a2859084408184a082a04081a251904184a051a850a8918484a1a081
private theorem box17503_12_gram949_checked : box17503_12_gram949.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram947_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram949_run (by decide +kernel)

def box17503_12_gram947 : Tree 11 := .split 1 0xa041 8 10 (-112815980040714) box17503_12_gram948 box17503_12_gram949
private theorem box17503_12_gram947_checked : box17503_12_gram947.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram946_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram947_run box17503_12_gram947_left_eq box17503_12_gram947_right_eq box17503_12_gram948_checked box17503_12_gram949_checked

private def box17503_12_gram950_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram946_right.bind (run row17503Orientation.signs 5 0x9041a98191a451a4a041))).map Grid.toRows)
private def box17503_12_gram950_run0 : Option (Grid 11) := box17503_12_gram950_run0Rows.map Grid.ofRows
private theorem box17503_12_gram950_run0_eq : (box17503_12_gram946_right.bind (run row17503Orientation.signs 5 0x9041a98191a451a4a041)) = box17503_12_gram950_run0 := by decide +kernel

private theorem box17503_12_gram950_run : box17503_12_gram946_right.bind (run row17503Orientation.signs 5 0x9041a98191a451a4a041) = box17503_12_gram950_run0 :=
  box17503_12_gram950_run0_eq

private def box17503_12_gram950_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram950_run0 0 0 8 10 (-112815980040714) false).map Grid.toRows)
private def box17503_12_gram950_left : Option (Grid 11) := box17503_12_gram950_leftRows.map Grid.ofRows
private theorem box17503_12_gram950_left_eq : splitChild? row17503Orientation.signs box17503_12_gram950_run0 0 0 8 10 (-112815980040714) false = box17503_12_gram950_left := by decide +kernel

private def box17503_12_gram950_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram950_run0 0 0 8 10 (-112815980040714) true).map Grid.toRows)
private def box17503_12_gram950_right : Option (Grid 11) := box17503_12_gram950_rightRows.map Grid.ofRows
private theorem box17503_12_gram950_right_eq : splitChild? row17503Orientation.signs box17503_12_gram950_run0 0 0 8 10 (-112815980040714) true = box17503_12_gram950_right := by decide +kernel

private def box17503_12_gram951_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram950_left.bind (run row17503Orientation.signs 3 0xa25191a851a8))).map Grid.toRows)
private def box17503_12_gram951_run0 : Option (Grid 11) := box17503_12_gram951_run0Rows.map Grid.ofRows
private theorem box17503_12_gram951_run0_eq : (box17503_12_gram950_left.bind (run row17503Orientation.signs 3 0xa25191a851a8)) = box17503_12_gram951_run0 := by decide +kernel

private theorem box17503_12_gram951_run : box17503_12_gram950_left.bind (run row17503Orientation.signs 3 0xa25191a851a8) = box17503_12_gram951_run0 :=
  box17503_12_gram951_run0_eq

private def box17503_12_gram951_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram951_run0 0 0 1 8 (115346340908974) false).map Grid.toRows)
private def box17503_12_gram951_left : Option (Grid 11) := box17503_12_gram951_leftRows.map Grid.ofRows
private theorem box17503_12_gram951_left_eq : splitChild? row17503Orientation.signs box17503_12_gram951_run0 0 0 1 8 (115346340908974) false = box17503_12_gram951_left := by decide +kernel

private def box17503_12_gram951_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram951_run0 0 0 1 8 (115346340908974) true).map Grid.toRows)
private def box17503_12_gram951_right : Option (Grid 11) := box17503_12_gram951_rightRows.map Grid.ofRows
private theorem box17503_12_gram951_right_eq : splitChild? row17503Orientation.signs box17503_12_gram951_run0 0 0 1 8 (115346340908974) true = box17503_12_gram951_right := by decide +kernel

private def box17503_12_gram952_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram951_left.bind (run row17503Orientation.signs 8 0x809490a2905292a1408121a0a28582a0a980958050a884a1a08190818031))).map Grid.toRows)
private def box17503_12_gram952_run0 : Option (Grid 11) := box17503_12_gram952_run0Rows.map Grid.ofRows
private theorem box17503_12_gram952_run0_eq : (box17503_12_gram951_left.bind (run row17503Orientation.signs 8 0x809490a2905292a1408121a0a28582a0a980958050a884a1a08190818031)) = box17503_12_gram952_run0 := by decide +kernel

private def box17503_12_gram952_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram952_run0.bind (run row17503Orientation.signs 7 0x809490a2905292a1408121a0a285))).map Grid.toRows)
private def box17503_12_gram952_run8 : Option (Grid 11) := box17503_12_gram952_run8Rows.map Grid.ofRows
private theorem box17503_12_gram952_run8_eq : (box17503_12_gram952_run0.bind (run row17503Orientation.signs 7 0x809490a2905292a1408121a0a285)) = box17503_12_gram952_run8 := by decide +kernel

private theorem box17503_12_gram952_run : box17503_12_gram951_left.bind (run row17503Orientation.signs 15 0x809490a2905292a1408121a0a28582a0a980958050a884a1a08190818031) = box17503_12_gram952_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x809490a2905292a1408121a0a28582a0a980958050a884a1a08190818031 box17503_12_gram952_run0_eq (box17503_12_gram952_run8_eq)

def box17503_12_gram952 : Tree 11 := .close 15 0x809490a2905292a1408121a0a28582a0a980958050a884a1a08190818031
private theorem box17503_12_gram952_checked : box17503_12_gram952.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram951_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram952_run (by decide +kernel)

private def box17503_12_gram953_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram951_right.bind (run row17503Orientation.signs 8 0xa19491a2a920a285905292a182a021a0a285a943954354a193814381908182a053a891a850a884a1a381a0818031))).map Grid.toRows)
private def box17503_12_gram953_run0 : Option (Grid 11) := box17503_12_gram953_run0Rows.map Grid.ofRows
private theorem box17503_12_gram953_run0_eq : (box17503_12_gram951_right.bind (run row17503Orientation.signs 8 0xa19491a2a920a285905292a182a021a0a285a943954354a193814381908182a053a891a850a884a1a381a0818031)) = box17503_12_gram953_run0 := by decide +kernel

private def box17503_12_gram953_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram953_run0.bind (run row17503Orientation.signs 8 0xa19491a2a920a285905292a182a021a0a285a943954354a1938143819081))).map Grid.toRows)
private def box17503_12_gram953_run8 : Option (Grid 11) := box17503_12_gram953_run8Rows.map Grid.ofRows
private theorem box17503_12_gram953_run8_eq : (box17503_12_gram953_run0.bind (run row17503Orientation.signs 8 0xa19491a2a920a285905292a182a021a0a285a943954354a1938143819081)) = box17503_12_gram953_run8 := by decide +kernel

private def box17503_12_gram953_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram953_run8.bind (run row17503Orientation.signs 7 0xa19491a2a920a285905292a182a0))).map Grid.toRows)
private def box17503_12_gram953_run16 : Option (Grid 11) := box17503_12_gram953_run16Rows.map Grid.ofRows
private theorem box17503_12_gram953_run16_eq : (box17503_12_gram953_run8.bind (run row17503Orientation.signs 7 0xa19491a2a920a285905292a182a0)) = box17503_12_gram953_run16 := by decide +kernel

private theorem box17503_12_gram953_run : box17503_12_gram951_right.bind (run row17503Orientation.signs 23 0xa19491a2a920a285905292a182a021a0a285a943954354a193814381908182a053a891a850a884a1a381a0818031) = box17503_12_gram953_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0xa19491a2a920a285905292a182a021a0a285a943954354a193814381908182a053a891a850a884a1a381a0818031 box17503_12_gram953_run0_eq (run_from_eq row17503Orientation.signs 8 7 0xa19491a2a920a285905292a182a021a0a285a943954354a1938143819081 box17503_12_gram953_run8_eq (box17503_12_gram953_run16_eq))

def box17503_12_gram953 : Tree 11 := .close 23 0xa19491a2a920a285905292a182a021a0a285a943954354a193814381908182a053a891a850a884a1a381a0818031
private theorem box17503_12_gram953_checked : box17503_12_gram953.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram951_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram953_run (by decide +kernel)

def box17503_12_gram951 : Tree 11 := .split 3 0xa25191a851a8 1 8 (115346340908974) box17503_12_gram952 box17503_12_gram953
private theorem box17503_12_gram951_checked : box17503_12_gram951.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram950_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram951_run box17503_12_gram951_left_eq box17503_12_gram951_right_eq box17503_12_gram952_checked box17503_12_gram953_checked

private def box17503_12_gram954_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram950_right.bind (run row17503Orientation.signs 8 0x4098809490a292a1a9419180905292a1a941954391a2a980438190814081903191a2938121a0a28582a0a28582a0a28582a054a1a25153a851a850a884a1a381a081))).map Grid.toRows)
private def box17503_12_gram954_run0 : Option (Grid 11) := box17503_12_gram954_run0Rows.map Grid.ofRows
private theorem box17503_12_gram954_run0_eq : (box17503_12_gram950_right.bind (run row17503Orientation.signs 8 0x4098809490a292a1a9419180905292a1a941954391a2a980438190814081903191a2938121a0a28582a0a28582a0a28582a054a1a25153a851a850a884a1a381a081)) = box17503_12_gram954_run0 := by decide +kernel

private def box17503_12_gram954_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram954_run0.bind (run row17503Orientation.signs 8 0x4098809490a292a1a9419180905292a1a941954391a2a980438190814081903191a2938121a0a28582a0a28582a0a28582a0))).map Grid.toRows)
private def box17503_12_gram954_run8 : Option (Grid 11) := box17503_12_gram954_run8Rows.map Grid.ofRows
private theorem box17503_12_gram954_run8_eq : (box17503_12_gram954_run0.bind (run row17503Orientation.signs 8 0x4098809490a292a1a9419180905292a1a941954391a2a980438190814081903191a2938121a0a28582a0a28582a0a28582a0)) = box17503_12_gram954_run8 := by decide +kernel

private def box17503_12_gram954_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram954_run8.bind (run row17503Orientation.signs 8 0x4098809490a292a1a9419180905292a1a941954391a2a980438190814081903191a2))).map Grid.toRows)
private def box17503_12_gram954_run16 : Option (Grid 11) := box17503_12_gram954_run16Rows.map Grid.ofRows
private theorem box17503_12_gram954_run16_eq : (box17503_12_gram954_run8.bind (run row17503Orientation.signs 8 0x4098809490a292a1a9419180905292a1a941954391a2a980438190814081903191a2)) = box17503_12_gram954_run16 := by decide +kernel

private def box17503_12_gram954_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram954_run16.bind (run row17503Orientation.signs 8 0x4098809490a292a1a9419180905292a1a941))).map Grid.toRows)
private def box17503_12_gram954_run24 : Option (Grid 11) := box17503_12_gram954_run24Rows.map Grid.ofRows
private theorem box17503_12_gram954_run24_eq : (box17503_12_gram954_run16.bind (run row17503Orientation.signs 8 0x4098809490a292a1a9419180905292a1a941)) = box17503_12_gram954_run24 := by decide +kernel

private def box17503_12_gram954_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram954_run24.bind (run row17503Orientation.signs 1 0x4098))).map Grid.toRows)
private def box17503_12_gram954_run32 : Option (Grid 11) := box17503_12_gram954_run32Rows.map Grid.ofRows
private theorem box17503_12_gram954_run32_eq : (box17503_12_gram954_run24.bind (run row17503Orientation.signs 1 0x4098)) = box17503_12_gram954_run32 := by decide +kernel

private theorem box17503_12_gram954_run : box17503_12_gram950_right.bind (run row17503Orientation.signs 33 0x4098809490a292a1a9419180905292a1a941954391a2a980438190814081903191a2938121a0a28582a0a28582a0a28582a054a1a25153a851a850a884a1a381a081) = box17503_12_gram954_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x4098809490a292a1a9419180905292a1a941954391a2a980438190814081903191a2938121a0a28582a0a28582a0a28582a054a1a25153a851a850a884a1a381a081 box17503_12_gram954_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x4098809490a292a1a9419180905292a1a941954391a2a980438190814081903191a2938121a0a28582a0a28582a0a28582a0 box17503_12_gram954_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x4098809490a292a1a9419180905292a1a941954391a2a980438190814081903191a2 box17503_12_gram954_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x4098809490a292a1a9419180905292a1a941 box17503_12_gram954_run24_eq (box17503_12_gram954_run32_eq))))

def box17503_12_gram954 : Tree 11 := .close 33 0x4098809490a292a1a9419180905292a1a941954391a2a980438190814081903191a2938121a0a28582a0a28582a0a28582a054a1a25153a851a850a884a1a381a081
private theorem box17503_12_gram954_checked : box17503_12_gram954.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram950_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram954_run (by decide +kernel)

def box17503_12_gram950 : Tree 11 := .split 5 0x9041a98191a451a4a041 8 10 (-112815980040714) box17503_12_gram951 box17503_12_gram954
private theorem box17503_12_gram950_checked : box17503_12_gram950.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram946_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram950_run box17503_12_gram950_left_eq box17503_12_gram950_right_eq box17503_12_gram951_checked box17503_12_gram954_checked

def box17503_12_gram946 : Tree 11 := .split 3 0x408184a18031 1 10 (137670265682877) box17503_12_gram947 box17503_12_gram950
private theorem box17503_12_gram946_checked : box17503_12_gram946.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram945_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram946_run box17503_12_gram946_left_eq box17503_12_gram946_right_eq box17503_12_gram947_checked box17503_12_gram950_checked

private def box17503_12_gram955_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram945_right.bind (run row17503Orientation.signs 3 0x938191a88031))).map Grid.toRows)
private def box17503_12_gram955_run0 : Option (Grid 11) := box17503_12_gram955_run0Rows.map Grid.ofRows
private theorem box17503_12_gram955_run0_eq : (box17503_12_gram945_right.bind (run row17503Orientation.signs 3 0x938191a88031)) = box17503_12_gram955_run0 := by decide +kernel

private theorem box17503_12_gram955_run : box17503_12_gram945_right.bind (run row17503Orientation.signs 3 0x938191a88031) = box17503_12_gram955_run0 :=
  box17503_12_gram955_run0_eq

private def box17503_12_gram955_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram955_run0 0 0 1 10 (137670265682877) false).map Grid.toRows)
private def box17503_12_gram955_left : Option (Grid 11) := box17503_12_gram955_leftRows.map Grid.ofRows
private theorem box17503_12_gram955_left_eq : splitChild? row17503Orientation.signs box17503_12_gram955_run0 0 0 1 10 (137670265682877) false = box17503_12_gram955_left := by decide +kernel

private def box17503_12_gram955_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram955_run0 0 0 1 10 (137670265682877) true).map Grid.toRows)
private def box17503_12_gram955_right : Option (Grid 11) := box17503_12_gram955_rightRows.map Grid.ofRows
private theorem box17503_12_gram955_right_eq : splitChild? row17503Orientation.signs box17503_12_gram955_run0 0 0 1 10 (137670265682877) true = box17503_12_gram955_right := by decide +kernel

private theorem box17503_12_gram956_run : box17503_12_gram955_left.bind (run row17503Orientation.signs 0 0x0) = box17503_12_gram955_left :=
  run_from_zero row17503Orientation.signs 0 box17503_12_gram955_left

private def box17503_12_gram956_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram955_left 0 0 8 10 (-112815980040714) false).map Grid.toRows)
private def box17503_12_gram956_left : Option (Grid 11) := box17503_12_gram956_leftRows.map Grid.ofRows
private theorem box17503_12_gram956_left_eq : splitChild? row17503Orientation.signs box17503_12_gram955_left 0 0 8 10 (-112815980040714) false = box17503_12_gram956_left := by decide +kernel

private def box17503_12_gram956_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram955_left 0 0 8 10 (-112815980040714) true).map Grid.toRows)
private def box17503_12_gram956_right : Option (Grid 11) := box17503_12_gram956_rightRows.map Grid.ofRows
private theorem box17503_12_gram956_right_eq : splitChild? row17503Orientation.signs box17503_12_gram955_left 0 0 8 10 (-112815980040714) true = box17503_12_gram956_right := by decide +kernel

private def box17503_12_gram957_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram956_left.bind (run row17503Orientation.signs 2 0x903191a8))).map Grid.toRows)
private def box17503_12_gram957_run0 : Option (Grid 11) := box17503_12_gram957_run0Rows.map Grid.ofRows
private theorem box17503_12_gram957_run0_eq : (box17503_12_gram956_left.bind (run row17503Orientation.signs 2 0x903191a8)) = box17503_12_gram957_run0 := by decide +kernel

private theorem box17503_12_gram957_run : box17503_12_gram956_left.bind (run row17503Orientation.signs 2 0x903191a8) = box17503_12_gram957_run0 :=
  box17503_12_gram957_run0_eq

private def box17503_12_gram957_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram957_run0 0 0 1 8 (139477666303064) false).map Grid.toRows)
private def box17503_12_gram957_left : Option (Grid 11) := box17503_12_gram957_leftRows.map Grid.ofRows
private theorem box17503_12_gram957_left_eq : splitChild? row17503Orientation.signs box17503_12_gram957_run0 0 0 1 8 (139477666303064) false = box17503_12_gram957_left := by decide +kernel

private def box17503_12_gram957_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram957_run0 0 0 1 8 (139477666303064) true).map Grid.toRows)
private def box17503_12_gram957_right : Option (Grid 11) := box17503_12_gram957_rightRows.map Grid.ofRows
private theorem box17503_12_gram957_right_eq : splitChild? row17503Orientation.signs box17503_12_gram957_run0 0 0 1 8 (139477666303064) true = box17503_12_gram957_right := by decide +kernel

private def box17503_12_gram958_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram957_left.bind (run row17503Orientation.signs 8 0x908490a2a941a0418490a9809180409890a2905292a121a0a28582a04081a251a9809580215051a850a884a1a08190818031))).map Grid.toRows)
private def box17503_12_gram958_run0 : Option (Grid 11) := box17503_12_gram958_run0Rows.map Grid.ofRows
private theorem box17503_12_gram958_run0_eq : (box17503_12_gram957_left.bind (run row17503Orientation.signs 8 0x908490a2a941a0418490a9809180409890a2905292a121a0a28582a04081a251a9809580215051a850a884a1a08190818031)) = box17503_12_gram958_run0 := by decide +kernel

private def box17503_12_gram958_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram958_run0.bind (run row17503Orientation.signs 8 0x908490a2a941a0418490a9809180409890a2905292a121a0a28582a04081a251a980))).map Grid.toRows)
private def box17503_12_gram958_run8 : Option (Grid 11) := box17503_12_gram958_run8Rows.map Grid.ofRows
private theorem box17503_12_gram958_run8_eq : (box17503_12_gram958_run0.bind (run row17503Orientation.signs 8 0x908490a2a941a0418490a9809180409890a2905292a121a0a28582a04081a251a980)) = box17503_12_gram958_run8 := by decide +kernel

private def box17503_12_gram958_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram958_run8.bind (run row17503Orientation.signs 8 0x908490a2a941a0418490a9809180409890a2))).map Grid.toRows)
private def box17503_12_gram958_run16 : Option (Grid 11) := box17503_12_gram958_run16Rows.map Grid.ofRows
private theorem box17503_12_gram958_run16_eq : (box17503_12_gram958_run8.bind (run row17503Orientation.signs 8 0x908490a2a941a0418490a9809180409890a2)) = box17503_12_gram958_run16 := by decide +kernel

private def box17503_12_gram958_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram958_run16.bind (run row17503Orientation.signs 1 0x9084))).map Grid.toRows)
private def box17503_12_gram958_run24 : Option (Grid 11) := box17503_12_gram958_run24Rows.map Grid.ofRows
private theorem box17503_12_gram958_run24_eq : (box17503_12_gram958_run16.bind (run row17503Orientation.signs 1 0x9084)) = box17503_12_gram958_run24 := by decide +kernel

private theorem box17503_12_gram958_run : box17503_12_gram957_left.bind (run row17503Orientation.signs 25 0x908490a2a941a0418490a9809180409890a2905292a121a0a28582a04081a251a9809580215051a850a884a1a08190818031) = box17503_12_gram958_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x908490a2a941a0418490a9809180409890a2905292a121a0a28582a04081a251a9809580215051a850a884a1a08190818031 box17503_12_gram958_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x908490a2a941a0418490a9809180409890a2905292a121a0a28582a04081a251a980 box17503_12_gram958_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x908490a2a941a0418490a9809180409890a2 box17503_12_gram958_run16_eq (box17503_12_gram958_run24_eq)))

def box17503_12_gram958 : Tree 11 := .close 25 0x908490a2a941a0418490a9809180409890a2905292a121a0a28582a04081a251a9809580215051a850a884a1a08190818031
private theorem box17503_12_gram958_checked : box17503_12_gram958.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram957_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram958_run (by decide +kernel)

private def box17503_12_gram959_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram957_right.bind (run row17503Orientation.signs 8 0x5198954354a151a85198954354a19381438153a891a851a8718387a184a1a3818031))).map Grid.toRows)
private def box17503_12_gram959_run0 : Option (Grid 11) := box17503_12_gram959_run0Rows.map Grid.ofRows
private theorem box17503_12_gram959_run0_eq : (box17503_12_gram957_right.bind (run row17503Orientation.signs 8 0x5198954354a151a85198954354a19381438153a891a851a8718387a184a1a3818031)) = box17503_12_gram959_run0 := by decide +kernel

private def box17503_12_gram959_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram959_run0.bind (run row17503Orientation.signs 8 0x5198954354a151a85198954354a193814381))).map Grid.toRows)
private def box17503_12_gram959_run8 : Option (Grid 11) := box17503_12_gram959_run8Rows.map Grid.ofRows
private theorem box17503_12_gram959_run8_eq : (box17503_12_gram959_run0.bind (run row17503Orientation.signs 8 0x5198954354a151a85198954354a193814381)) = box17503_12_gram959_run8 := by decide +kernel

private def box17503_12_gram959_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram959_run8.bind (run row17503Orientation.signs 1 0x5198))).map Grid.toRows)
private def box17503_12_gram959_run16 : Option (Grid 11) := box17503_12_gram959_run16Rows.map Grid.ofRows
private theorem box17503_12_gram959_run16_eq : (box17503_12_gram959_run8.bind (run row17503Orientation.signs 1 0x5198)) = box17503_12_gram959_run16 := by decide +kernel

private theorem box17503_12_gram959_run : box17503_12_gram957_right.bind (run row17503Orientation.signs 17 0x5198954354a151a85198954354a19381438153a891a851a8718387a184a1a3818031) = box17503_12_gram959_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x5198954354a151a85198954354a19381438153a891a851a8718387a184a1a3818031 box17503_12_gram959_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x5198954354a151a85198954354a193814381 box17503_12_gram959_run8_eq (box17503_12_gram959_run16_eq))

private def box17503_12_gram959_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram959_run16 0 0 1 10 (131456694272336) false).map Grid.toRows)
private def box17503_12_gram959_left : Option (Grid 11) := box17503_12_gram959_leftRows.map Grid.ofRows
private theorem box17503_12_gram959_left_eq : splitChild? row17503Orientation.signs box17503_12_gram959_run16 0 0 1 10 (131456694272336) false = box17503_12_gram959_left := by decide +kernel

private def box17503_12_gram959_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram959_run16 0 0 1 10 (131456694272336) true).map Grid.toRows)
private def box17503_12_gram959_right : Option (Grid 11) := box17503_12_gram959_rightRows.map Grid.ofRows
private theorem box17503_12_gram959_right_eq : splitChild? row17503Orientation.signs box17503_12_gram959_run16 0 0 1 10 (131456694272336) true = box17503_12_gram959_right := by decide +kernel

private def box17503_12_gram960_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram959_left.bind (run row17503Orientation.signs 8 0xa291a25121305120321032a921a99276a285a9434381725182a021a051a850a897a175a184a1a381a081a251a941a031))).map Grid.toRows)
private def box17503_12_gram960_run0 : Option (Grid 11) := box17503_12_gram960_run0Rows.map Grid.ofRows
private theorem box17503_12_gram960_run0_eq : (box17503_12_gram959_left.bind (run row17503Orientation.signs 8 0xa291a25121305120321032a921a99276a285a9434381725182a021a051a850a897a175a184a1a381a081a251a941a031)) = box17503_12_gram960_run0 := by decide +kernel

private def box17503_12_gram960_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram960_run0.bind (run row17503Orientation.signs 8 0xa291a25121305120321032a921a99276a285a9434381725182a021a051a850a8))).map Grid.toRows)
private def box17503_12_gram960_run8 : Option (Grid 11) := box17503_12_gram960_run8Rows.map Grid.ofRows
private theorem box17503_12_gram960_run8_eq : (box17503_12_gram960_run0.bind (run row17503Orientation.signs 8 0xa291a25121305120321032a921a99276a285a9434381725182a021a051a850a8)) = box17503_12_gram960_run8 := by decide +kernel

private def box17503_12_gram960_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram960_run8.bind (run row17503Orientation.signs 8 0xa291a25121305120321032a921a99276))).map Grid.toRows)
private def box17503_12_gram960_run16 : Option (Grid 11) := box17503_12_gram960_run16Rows.map Grid.ofRows
private theorem box17503_12_gram960_run16_eq : (box17503_12_gram960_run8.bind (run row17503Orientation.signs 8 0xa291a25121305120321032a921a99276)) = box17503_12_gram960_run16 := by decide +kernel

private theorem box17503_12_gram960_run : box17503_12_gram959_left.bind (run row17503Orientation.signs 24 0xa291a25121305120321032a921a99276a285a9434381725182a021a051a850a897a175a184a1a381a081a251a941a031) = box17503_12_gram960_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0xa291a25121305120321032a921a99276a285a9434381725182a021a051a850a897a175a184a1a381a081a251a941a031 box17503_12_gram960_run0_eq (run_from_eq row17503Orientation.signs 8 8 0xa291a25121305120321032a921a99276a285a9434381725182a021a051a850a8 box17503_12_gram960_run8_eq (box17503_12_gram960_run16_eq))

def box17503_12_gram960 : Tree 11 := .close 24 0xa291a25121305120321032a921a99276a285a9434381725182a021a051a850a897a175a184a1a381a081a251a941a031
private theorem box17503_12_gram960_checked : box17503_12_gram960.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram959_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram960_run (by decide +kernel)

private def box17503_12_gram961_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram959_right.bind (run row17503Orientation.signs 8 0x321032a9219772969276976292a1a251725121a07296927697a175a192a19381a2517251a94121a091a851a8519891a4718387a175a1a381a081a251a031))).map Grid.toRows)
private def box17503_12_gram961_run0 : Option (Grid 11) := box17503_12_gram961_run0Rows.map Grid.ofRows
private theorem box17503_12_gram961_run0_eq : (box17503_12_gram959_right.bind (run row17503Orientation.signs 8 0x321032a9219772969276976292a1a251725121a07296927697a175a192a19381a2517251a94121a091a851a8519891a4718387a175a1a381a081a251a031)) = box17503_12_gram961_run0 := by decide +kernel

private def box17503_12_gram961_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram961_run0.bind (run row17503Orientation.signs 8 0x321032a9219772969276976292a1a251725121a07296927697a175a192a19381a2517251a94121a091a851a85198))).map Grid.toRows)
private def box17503_12_gram961_run8 : Option (Grid 11) := box17503_12_gram961_run8Rows.map Grid.ofRows
private theorem box17503_12_gram961_run8_eq : (box17503_12_gram961_run0.bind (run row17503Orientation.signs 8 0x321032a9219772969276976292a1a251725121a07296927697a175a192a19381a2517251a94121a091a851a85198)) = box17503_12_gram961_run8 := by decide +kernel

private def box17503_12_gram961_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram961_run8.bind (run row17503Orientation.signs 8 0x321032a9219772969276976292a1a251725121a07296927697a175a192a1))).map Grid.toRows)
private def box17503_12_gram961_run16 : Option (Grid 11) := box17503_12_gram961_run16Rows.map Grid.ofRows
private theorem box17503_12_gram961_run16_eq : (box17503_12_gram961_run8.bind (run row17503Orientation.signs 8 0x321032a9219772969276976292a1a251725121a07296927697a175a192a1)) = box17503_12_gram961_run16 := by decide +kernel

private def box17503_12_gram961_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram961_run16.bind (run row17503Orientation.signs 7 0x321032a9219772969276976292a1))).map Grid.toRows)
private def box17503_12_gram961_run24 : Option (Grid 11) := box17503_12_gram961_run24Rows.map Grid.ofRows
private theorem box17503_12_gram961_run24_eq : (box17503_12_gram961_run16.bind (run row17503Orientation.signs 7 0x321032a9219772969276976292a1)) = box17503_12_gram961_run24 := by decide +kernel

private theorem box17503_12_gram961_run : box17503_12_gram959_right.bind (run row17503Orientation.signs 31 0x321032a9219772969276976292a1a251725121a07296927697a175a192a19381a2517251a94121a091a851a8519891a4718387a175a1a381a081a251a031) = box17503_12_gram961_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x321032a9219772969276976292a1a251725121a07296927697a175a192a19381a2517251a94121a091a851a8519891a4718387a175a1a381a081a251a031 box17503_12_gram961_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x321032a9219772969276976292a1a251725121a07296927697a175a192a19381a2517251a94121a091a851a85198 box17503_12_gram961_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x321032a9219772969276976292a1a251725121a07296927697a175a192a1 box17503_12_gram961_run16_eq (box17503_12_gram961_run24_eq)))

def box17503_12_gram961 : Tree 11 := .close 31 0x321032a9219772969276976292a1a251725121a07296927697a175a192a19381a2517251a94121a091a851a8519891a4718387a175a1a381a081a251a031
private theorem box17503_12_gram961_checked : box17503_12_gram961.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram959_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram961_run (by decide +kernel)

def box17503_12_gram959 : Tree 11 := .split 17 0x5198954354a151a85198954354a19381438153a891a851a8718387a184a1a3818031 1 10 (131456694272336) box17503_12_gram960 box17503_12_gram961
private theorem box17503_12_gram959_checked : box17503_12_gram959.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram957_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram959_run box17503_12_gram959_left_eq box17503_12_gram959_right_eq box17503_12_gram960_checked box17503_12_gram961_checked

def box17503_12_gram957 : Tree 11 := .split 2 0x903191a8 1 8 (139477666303064) box17503_12_gram958 box17503_12_gram959
private theorem box17503_12_gram957_checked : box17503_12_gram957.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram956_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram957_run box17503_12_gram957_left_eq box17503_12_gram957_right_eq box17503_12_gram958_checked box17503_12_gram959_checked

private def box17503_12_gram962_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram956_right.bind (run row17503Orientation.signs 3 0xa251903151a8))).map Grid.toRows)
private def box17503_12_gram962_run0 : Option (Grid 11) := box17503_12_gram962_run0Rows.map Grid.ofRows
private theorem box17503_12_gram962_run0_eq : (box17503_12_gram956_right.bind (run row17503Orientation.signs 3 0xa251903151a8)) = box17503_12_gram962_run0 := by decide +kernel

private theorem box17503_12_gram962_run : box17503_12_gram956_right.bind (run row17503Orientation.signs 3 0xa251903151a8) = box17503_12_gram962_run0 :=
  box17503_12_gram962_run0_eq

private def box17503_12_gram962_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram962_run0 0 0 1 8 (139477666303064) false).map Grid.toRows)
private def box17503_12_gram962_left : Option (Grid 11) := box17503_12_gram962_leftRows.map Grid.ofRows
private theorem box17503_12_gram962_left_eq : splitChild? row17503Orientation.signs box17503_12_gram962_run0 0 0 1 8 (139477666303064) false = box17503_12_gram962_left := by decide +kernel

private def box17503_12_gram962_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram962_run0 0 0 1 8 (139477666303064) true).map Grid.toRows)
private def box17503_12_gram962_right : Option (Grid 11) := box17503_12_gram962_rightRows.map Grid.ofRows
private theorem box17503_12_gram962_right_eq : splitChild? row17503Orientation.signs box17503_12_gram962_run0 0 0 1 8 (139477666303064) true = box17503_12_gram962_right := by decide +kernel

private def box17503_12_gram963_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram962_left.bind (run row17503Orientation.signs 8 0x809490a29052a285928582a0a285a943954354a193814381408182a0a98053a851a850a884a1a381a0818031))).map Grid.toRows)
private def box17503_12_gram963_run0 : Option (Grid 11) := box17503_12_gram963_run0Rows.map Grid.ofRows
private theorem box17503_12_gram963_run0_eq : (box17503_12_gram962_left.bind (run row17503Orientation.signs 8 0x809490a29052a285928582a0a285a943954354a193814381408182a0a98053a851a850a884a1a381a0818031)) = box17503_12_gram963_run0 := by decide +kernel

private def box17503_12_gram963_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram963_run0.bind (run row17503Orientation.signs 8 0x809490a29052a285928582a0a285a943954354a193814381408182a0))).map Grid.toRows)
private def box17503_12_gram963_run8 : Option (Grid 11) := box17503_12_gram963_run8Rows.map Grid.ofRows
private theorem box17503_12_gram963_run8_eq : (box17503_12_gram963_run0.bind (run row17503Orientation.signs 8 0x809490a29052a285928582a0a285a943954354a193814381408182a0)) = box17503_12_gram963_run8 := by decide +kernel

private def box17503_12_gram963_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram963_run8.bind (run row17503Orientation.signs 6 0x809490a29052a285928582a0))).map Grid.toRows)
private def box17503_12_gram963_run16 : Option (Grid 11) := box17503_12_gram963_run16Rows.map Grid.ofRows
private theorem box17503_12_gram963_run16_eq : (box17503_12_gram963_run8.bind (run row17503Orientation.signs 6 0x809490a29052a285928582a0)) = box17503_12_gram963_run16 := by decide +kernel

private theorem box17503_12_gram963_run : box17503_12_gram962_left.bind (run row17503Orientation.signs 22 0x809490a29052a285928582a0a285a943954354a193814381408182a0a98053a851a850a884a1a381a0818031) = box17503_12_gram963_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x809490a29052a285928582a0a285a943954354a193814381408182a0a98053a851a850a884a1a381a0818031 box17503_12_gram963_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x809490a29052a285928582a0a285a943954354a193814381408182a0 box17503_12_gram963_run8_eq (box17503_12_gram963_run16_eq))

def box17503_12_gram963 : Tree 11 := .close 22 0x809490a29052a285928582a0a285a943954354a193814381408182a0a98053a851a850a884a1a381a0818031
private theorem box17503_12_gram963_checked : box17503_12_gram963.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram962_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram963_run (by decide +kernel)

private def box17503_12_gram964_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram962_right.bind (run row17503Orientation.signs 8 0x908490a240a1a941a04184909180409890a2905292a1a9419180905292a121a0a28582a0a285a943954354a143819081408182a053a891a850a884a190a1a981a381a0818031))).map Grid.toRows)
private def box17503_12_gram964_run0 : Option (Grid 11) := box17503_12_gram964_run0Rows.map Grid.ofRows
private theorem box17503_12_gram964_run0_eq : (box17503_12_gram962_right.bind (run row17503Orientation.signs 8 0x908490a240a1a941a04184909180409890a2905292a1a9419180905292a121a0a28582a0a285a943954354a143819081408182a053a891a850a884a190a1a981a381a0818031)) = box17503_12_gram964_run0 := by decide +kernel

private def box17503_12_gram964_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram964_run0.bind (run row17503Orientation.signs 8 0x908490a240a1a941a04184909180409890a2905292a1a9419180905292a121a0a28582a0a285a943954354a143819081408182a053a8))).map Grid.toRows)
private def box17503_12_gram964_run8 : Option (Grid 11) := box17503_12_gram964_run8Rows.map Grid.ofRows
private theorem box17503_12_gram964_run8_eq : (box17503_12_gram964_run0.bind (run row17503Orientation.signs 8 0x908490a240a1a941a04184909180409890a2905292a1a9419180905292a121a0a28582a0a285a943954354a143819081408182a053a8)) = box17503_12_gram964_run8 := by decide +kernel

private def box17503_12_gram964_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram964_run8.bind (run row17503Orientation.signs 8 0x908490a240a1a941a04184909180409890a2905292a1a9419180905292a121a0a28582a0a285))).map Grid.toRows)
private def box17503_12_gram964_run16 : Option (Grid 11) := box17503_12_gram964_run16Rows.map Grid.ofRows
private theorem box17503_12_gram964_run16_eq : (box17503_12_gram964_run8.bind (run row17503Orientation.signs 8 0x908490a240a1a941a04184909180409890a2905292a1a9419180905292a121a0a28582a0a285)) = box17503_12_gram964_run16 := by decide +kernel

private def box17503_12_gram964_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram964_run16.bind (run row17503Orientation.signs 8 0x908490a240a1a941a04184909180409890a2905292a1))).map Grid.toRows)
private def box17503_12_gram964_run24 : Option (Grid 11) := box17503_12_gram964_run24Rows.map Grid.ofRows
private theorem box17503_12_gram964_run24_eq : (box17503_12_gram964_run16.bind (run row17503Orientation.signs 8 0x908490a240a1a941a04184909180409890a2905292a1)) = box17503_12_gram964_run24 := by decide +kernel

private def box17503_12_gram964_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram964_run24.bind (run row17503Orientation.signs 3 0x908490a240a1))).map Grid.toRows)
private def box17503_12_gram964_run32 : Option (Grid 11) := box17503_12_gram964_run32Rows.map Grid.ofRows
private theorem box17503_12_gram964_run32_eq : (box17503_12_gram964_run24.bind (run row17503Orientation.signs 3 0x908490a240a1)) = box17503_12_gram964_run32 := by decide +kernel

private theorem box17503_12_gram964_run : box17503_12_gram962_right.bind (run row17503Orientation.signs 35 0x908490a240a1a941a04184909180409890a2905292a1a9419180905292a121a0a28582a0a285a943954354a143819081408182a053a891a850a884a190a1a981a381a0818031) = box17503_12_gram964_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0x908490a240a1a941a04184909180409890a2905292a1a9419180905292a121a0a28582a0a285a943954354a143819081408182a053a891a850a884a190a1a981a381a0818031 box17503_12_gram964_run0_eq (run_from_eq row17503Orientation.signs 8 19 0x908490a240a1a941a04184909180409890a2905292a1a9419180905292a121a0a28582a0a285a943954354a143819081408182a053a8 box17503_12_gram964_run8_eq (run_from_eq row17503Orientation.signs 8 11 0x908490a240a1a941a04184909180409890a2905292a1a9419180905292a121a0a28582a0a285 box17503_12_gram964_run16_eq (run_from_eq row17503Orientation.signs 8 3 0x908490a240a1a941a04184909180409890a2905292a1 box17503_12_gram964_run24_eq (box17503_12_gram964_run32_eq))))

def box17503_12_gram964 : Tree 11 := .close 35 0x908490a240a1a941a04184909180409890a2905292a1a9419180905292a121a0a28582a0a285a943954354a143819081408182a053a891a850a884a190a1a981a381a0818031
private theorem box17503_12_gram964_checked : box17503_12_gram964.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram962_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram964_run (by decide +kernel)

def box17503_12_gram962 : Tree 11 := .split 3 0xa251903151a8 1 8 (139477666303064) box17503_12_gram963 box17503_12_gram964
private theorem box17503_12_gram962_checked : box17503_12_gram962.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram956_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram962_run box17503_12_gram962_left_eq box17503_12_gram962_right_eq box17503_12_gram963_checked box17503_12_gram964_checked

def box17503_12_gram956 : Tree 11 := .split 0 0x0 8 10 (-112815980040714) box17503_12_gram957 box17503_12_gram962
private theorem box17503_12_gram956_checked : box17503_12_gram956.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram955_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram956_run box17503_12_gram956_left_eq box17503_12_gram956_right_eq box17503_12_gram957_checked box17503_12_gram962_checked

private def box17503_12_gram965_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram955_right.bind (run row17503Orientation.signs 4 0x903191a891a451a4))).map Grid.toRows)
private def box17503_12_gram965_run0 : Option (Grid 11) := box17503_12_gram965_run0Rows.map Grid.ofRows
private theorem box17503_12_gram965_run0_eq : (box17503_12_gram955_right.bind (run row17503Orientation.signs 4 0x903191a891a451a4)) = box17503_12_gram965_run0 := by decide +kernel

private theorem box17503_12_gram965_run : box17503_12_gram955_right.bind (run row17503Orientation.signs 4 0x903191a891a451a4) = box17503_12_gram965_run0 :=
  box17503_12_gram965_run0_eq

private def box17503_12_gram965_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram965_run0 0 0 8 10 (-112815980040714) false).map Grid.toRows)
private def box17503_12_gram965_left : Option (Grid 11) := box17503_12_gram965_leftRows.map Grid.ofRows
private theorem box17503_12_gram965_left_eq : splitChild? row17503Orientation.signs box17503_12_gram965_run0 0 0 8 10 (-112815980040714) false = box17503_12_gram965_left := by decide +kernel

private def box17503_12_gram965_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram965_run0 0 0 8 10 (-112815980040714) true).map Grid.toRows)
private def box17503_12_gram965_right : Option (Grid 11) := box17503_12_gram965_rightRows.map Grid.ofRows
private theorem box17503_12_gram965_right_eq : splitChild? row17503Orientation.signs box17503_12_gram965_run0 0 0 8 10 (-112815980040714) true = box17503_12_gram965_right := by decide +kernel

private def box17503_12_gram966_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram965_left.bind (run row17503Orientation.signs 7 0x503153a891a851a8718387a1a381))).map Grid.toRows)
private def box17503_12_gram966_run0 : Option (Grid 11) := box17503_12_gram966_run0Rows.map Grid.ofRows
private theorem box17503_12_gram966_run0_eq : (box17503_12_gram965_left.bind (run row17503Orientation.signs 7 0x503153a891a851a8718387a1a381)) = box17503_12_gram966_run0 := by decide +kernel

private theorem box17503_12_gram966_run : box17503_12_gram965_left.bind (run row17503Orientation.signs 7 0x503153a891a851a8718387a1a381) = box17503_12_gram966_run0 :=
  box17503_12_gram966_run0_eq

private def box17503_12_gram966_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram966_run0 0 0 1 8 (139477666303064) false).map Grid.toRows)
private def box17503_12_gram966_left : Option (Grid 11) := box17503_12_gram966_leftRows.map Grid.ofRows
private theorem box17503_12_gram966_left_eq : splitChild? row17503Orientation.signs box17503_12_gram966_run0 0 0 1 8 (139477666303064) false = box17503_12_gram966_left := by decide +kernel

private def box17503_12_gram966_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram966_run0 0 0 1 8 (139477666303064) true).map Grid.toRows)
private def box17503_12_gram966_right : Option (Grid 11) := box17503_12_gram966_rightRows.map Grid.ofRows
private theorem box17503_12_gram966_right_eq : splitChild? row17503Orientation.signs box17503_12_gram966_run0 0 0 1 8 (139477666303064) true = box17503_12_gram966_right := by decide +kernel

private def box17503_12_gram967_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram966_left.bind (run row17503Orientation.signs 8 0xa28582a0a2856052425182a050a8a081a251a0415198954354a14381408151a884a193818031))).map Grid.toRows)
private def box17503_12_gram967_run0 : Option (Grid 11) := box17503_12_gram967_run0Rows.map Grid.ofRows
private theorem box17503_12_gram967_run0_eq : (box17503_12_gram966_left.bind (run row17503Orientation.signs 8 0xa28582a0a2856052425182a050a8a081a251a0415198954354a14381408151a884a193818031)) = box17503_12_gram967_run0 := by decide +kernel

private def box17503_12_gram967_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram967_run0.bind (run row17503Orientation.signs 8 0xa28582a0a2856052425182a050a8a081a251a0415198))).map Grid.toRows)
private def box17503_12_gram967_run8 : Option (Grid 11) := box17503_12_gram967_run8Rows.map Grid.ofRows
private theorem box17503_12_gram967_run8_eq : (box17503_12_gram967_run0.bind (run row17503Orientation.signs 8 0xa28582a0a2856052425182a050a8a081a251a0415198)) = box17503_12_gram967_run8 := by decide +kernel

private def box17503_12_gram967_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram967_run8.bind (run row17503Orientation.signs 3 0xa28582a0a285))).map Grid.toRows)
private def box17503_12_gram967_run16 : Option (Grid 11) := box17503_12_gram967_run16Rows.map Grid.ofRows
private theorem box17503_12_gram967_run16_eq : (box17503_12_gram967_run8.bind (run row17503Orientation.signs 3 0xa28582a0a285)) = box17503_12_gram967_run16 := by decide +kernel

private theorem box17503_12_gram967_run : box17503_12_gram966_left.bind (run row17503Orientation.signs 19 0xa28582a0a2856052425182a050a8a081a251a0415198954354a14381408151a884a193818031) = box17503_12_gram967_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0xa28582a0a2856052425182a050a8a081a251a0415198954354a14381408151a884a193818031 box17503_12_gram967_run0_eq (run_from_eq row17503Orientation.signs 8 3 0xa28582a0a2856052425182a050a8a081a251a0415198 box17503_12_gram967_run8_eq (box17503_12_gram967_run16_eq))

private def box17503_12_gram967_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram967_run16 0 0 1 10 (143883837093418) false).map Grid.toRows)
private def box17503_12_gram967_left : Option (Grid 11) := box17503_12_gram967_leftRows.map Grid.ofRows
private theorem box17503_12_gram967_left_eq : splitChild? row17503Orientation.signs box17503_12_gram967_run16 0 0 1 10 (143883837093418) false = box17503_12_gram967_left := by decide +kernel

private def box17503_12_gram967_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram967_run16 0 0 1 10 (143883837093418) true).map Grid.toRows)
private def box17503_12_gram967_right : Option (Grid 11) := box17503_12_gram967_rightRows.map Grid.ofRows
private theorem box17503_12_gram967_right_eq : splitChild? row17503Orientation.signs box17503_12_gram967_run16 0 0 1 10 (143883837093418) true = box17503_12_gram967_right := by decide +kernel

private def box17503_12_gram968_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram967_left.bind (run row17503Orientation.signs 8 0x312032a921a99276a285725182a021a051a897a175a1a381a081a941))).map Grid.toRows)
private def box17503_12_gram968_run0 : Option (Grid 11) := box17503_12_gram968_run0Rows.map Grid.ofRows
private theorem box17503_12_gram968_run0_eq : (box17503_12_gram967_left.bind (run row17503Orientation.signs 8 0x312032a921a99276a285725182a021a051a897a175a1a381a081a941)) = box17503_12_gram968_run0 := by decide +kernel

private def box17503_12_gram968_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram968_run0.bind (run row17503Orientation.signs 6 0x312032a921a99276a2857251))).map Grid.toRows)
private def box17503_12_gram968_run8 : Option (Grid 11) := box17503_12_gram968_run8Rows.map Grid.ofRows
private theorem box17503_12_gram968_run8_eq : (box17503_12_gram968_run0.bind (run row17503Orientation.signs 6 0x312032a921a99276a2857251)) = box17503_12_gram968_run8 := by decide +kernel

private theorem box17503_12_gram968_run : box17503_12_gram967_left.bind (run row17503Orientation.signs 14 0x312032a921a99276a285725182a021a051a897a175a1a381a081a941) = box17503_12_gram968_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x312032a921a99276a285725182a021a051a897a175a1a381a081a941 box17503_12_gram968_run0_eq (box17503_12_gram968_run8_eq)

def box17503_12_gram968 : Tree 11 := .close 14 0x312032a921a99276a285725182a021a051a897a175a1a381a081a941
private theorem box17503_12_gram968_checked : box17503_12_gram968.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram967_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram968_run (by decide +kernel)

private def box17503_12_gram969_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram967_right.bind (run row17503Orientation.signs 8 0x9062605250426032908165716371324061204296619475a192a121a0648091a851a8519886a791a4718387a184a140a1a081a941))).map Grid.toRows)
private def box17503_12_gram969_run0 : Option (Grid 11) := box17503_12_gram969_run0Rows.map Grid.ofRows
private theorem box17503_12_gram969_run0_eq : (box17503_12_gram967_right.bind (run row17503Orientation.signs 8 0x9062605250426032908165716371324061204296619475a192a121a0648091a851a8519886a791a4718387a184a140a1a081a941)) = box17503_12_gram969_run0 := by decide +kernel

private def box17503_12_gram969_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram969_run0.bind (run row17503Orientation.signs 8 0x9062605250426032908165716371324061204296619475a192a121a0648091a851a85198))).map Grid.toRows)
private def box17503_12_gram969_run8 : Option (Grid 11) := box17503_12_gram969_run8Rows.map Grid.ofRows
private theorem box17503_12_gram969_run8_eq : (box17503_12_gram969_run0.bind (run row17503Orientation.signs 8 0x9062605250426032908165716371324061204296619475a192a121a0648091a851a85198)) = box17503_12_gram969_run8 := by decide +kernel

private def box17503_12_gram969_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram969_run8.bind (run row17503Orientation.signs 8 0x9062605250426032908165716371324061204296))).map Grid.toRows)
private def box17503_12_gram969_run16 : Option (Grid 11) := box17503_12_gram969_run16Rows.map Grid.ofRows
private theorem box17503_12_gram969_run16_eq : (box17503_12_gram969_run8.bind (run row17503Orientation.signs 8 0x9062605250426032908165716371324061204296)) = box17503_12_gram969_run16 := by decide +kernel

private def box17503_12_gram969_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram969_run16.bind (run row17503Orientation.signs 2 0x90626052))).map Grid.toRows)
private def box17503_12_gram969_run24 : Option (Grid 11) := box17503_12_gram969_run24Rows.map Grid.ofRows
private theorem box17503_12_gram969_run24_eq : (box17503_12_gram969_run16.bind (run row17503Orientation.signs 2 0x90626052)) = box17503_12_gram969_run24 := by decide +kernel

private theorem box17503_12_gram969_run : box17503_12_gram967_right.bind (run row17503Orientation.signs 26 0x9062605250426032908165716371324061204296619475a192a121a0648091a851a8519886a791a4718387a184a140a1a081a941) = box17503_12_gram969_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x9062605250426032908165716371324061204296619475a192a121a0648091a851a8519886a791a4718387a184a140a1a081a941 box17503_12_gram969_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x9062605250426032908165716371324061204296619475a192a121a0648091a851a85198 box17503_12_gram969_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x9062605250426032908165716371324061204296 box17503_12_gram969_run16_eq (box17503_12_gram969_run24_eq)))

def box17503_12_gram969 : Tree 11 := .close 26 0x9062605250426032908165716371324061204296619475a192a121a0648091a851a8519886a791a4718387a184a140a1a081a941
private theorem box17503_12_gram969_checked : box17503_12_gram969.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram967_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram969_run (by decide +kernel)

def box17503_12_gram967 : Tree 11 := .split 19 0xa28582a0a2856052425182a050a8a081a251a0415198954354a14381408151a884a193818031 1 10 (143883837093418) box17503_12_gram968 box17503_12_gram969
private theorem box17503_12_gram967_checked : box17503_12_gram967.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram966_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram967_run box17503_12_gram967_left_eq box17503_12_gram967_right_eq box17503_12_gram968_checked box17503_12_gram969_checked

private def box17503_12_gram970_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram966_right.bind (run row17503Orientation.signs 8 0x4210409621766194608442539062615260526571869064806120321060849052605254a192a186716571a251725121505198619475a143814081425164a995a8519854a1a941849095a853a891a861a850a85198a09895a3718387a184a1a981a3819381a08190818031))).map Grid.toRows)
private def box17503_12_gram970_run0 : Option (Grid 11) := box17503_12_gram970_run0Rows.map Grid.ofRows
private theorem box17503_12_gram970_run0_eq : (box17503_12_gram966_right.bind (run row17503Orientation.signs 8 0x4210409621766194608442539062615260526571869064806120321060849052605254a192a186716571a251725121505198619475a143814081425164a995a8519854a1a941849095a853a891a861a850a85198a09895a3718387a184a1a981a3819381a08190818031)) = box17503_12_gram970_run0 := by decide +kernel

private def box17503_12_gram970_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram970_run0.bind (run row17503Orientation.signs 8 0x4210409621766194608442539062615260526571869064806120321060849052605254a192a186716571a251725121505198619475a143814081425164a995a8519854a1a941849095a853a891a861a850a85198a09895a37183))).map Grid.toRows)
private def box17503_12_gram970_run8 : Option (Grid 11) := box17503_12_gram970_run8Rows.map Grid.ofRows
private theorem box17503_12_gram970_run8_eq : (box17503_12_gram970_run0.bind (run row17503Orientation.signs 8 0x4210409621766194608442539062615260526571869064806120321060849052605254a192a186716571a251725121505198619475a143814081425164a995a8519854a1a941849095a853a891a861a850a85198a09895a37183)) = box17503_12_gram970_run8 := by decide +kernel

private def box17503_12_gram970_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram970_run8.bind (run row17503Orientation.signs 8 0x4210409621766194608442539062615260526571869064806120321060849052605254a192a186716571a251725121505198619475a143814081425164a995a8519854a1a941849095a8))).map Grid.toRows)
private def box17503_12_gram970_run16 : Option (Grid 11) := box17503_12_gram970_run16Rows.map Grid.ofRows
private theorem box17503_12_gram970_run16_eq : (box17503_12_gram970_run8.bind (run row17503Orientation.signs 8 0x4210409621766194608442539062615260526571869064806120321060849052605254a192a186716571a251725121505198619475a143814081425164a995a8519854a1a941849095a8)) = box17503_12_gram970_run16 := by decide +kernel

private def box17503_12_gram970_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram970_run16.bind (run row17503Orientation.signs 8 0x4210409621766194608442539062615260526571869064806120321060849052605254a192a186716571a251725121505198619475a143814081))).map Grid.toRows)
private def box17503_12_gram970_run24 : Option (Grid 11) := box17503_12_gram970_run24Rows.map Grid.ofRows
private theorem box17503_12_gram970_run24_eq : (box17503_12_gram970_run16.bind (run row17503Orientation.signs 8 0x4210409621766194608442539062615260526571869064806120321060849052605254a192a186716571a251725121505198619475a143814081)) = box17503_12_gram970_run24 := by decide +kernel

private def box17503_12_gram970_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram970_run24.bind (run row17503Orientation.signs 8 0x4210409621766194608442539062615260526571869064806120321060849052605254a192a186716571))).map Grid.toRows)
private def box17503_12_gram970_run32 : Option (Grid 11) := box17503_12_gram970_run32Rows.map Grid.ofRows
private theorem box17503_12_gram970_run32_eq : (box17503_12_gram970_run24.bind (run row17503Orientation.signs 8 0x4210409621766194608442539062615260526571869064806120321060849052605254a192a186716571)) = box17503_12_gram970_run32 := by decide +kernel

private def box17503_12_gram970_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram970_run32.bind (run row17503Orientation.signs 8 0x4210409621766194608442539062615260526571869064806120))).map Grid.toRows)
private def box17503_12_gram970_run40 : Option (Grid 11) := box17503_12_gram970_run40Rows.map Grid.ofRows
private theorem box17503_12_gram970_run40_eq : (box17503_12_gram970_run32.bind (run row17503Orientation.signs 8 0x4210409621766194608442539062615260526571869064806120)) = box17503_12_gram970_run40 := by decide +kernel

private def box17503_12_gram970_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram970_run40.bind (run row17503Orientation.signs 5 0x42104096217661946084))).map Grid.toRows)
private def box17503_12_gram970_run48 : Option (Grid 11) := box17503_12_gram970_run48Rows.map Grid.ofRows
private theorem box17503_12_gram970_run48_eq : (box17503_12_gram970_run40.bind (run row17503Orientation.signs 5 0x42104096217661946084)) = box17503_12_gram970_run48 := by decide +kernel

private theorem box17503_12_gram970_run : box17503_12_gram966_right.bind (run row17503Orientation.signs 53 0x4210409621766194608442539062615260526571869064806120321060849052605254a192a186716571a251725121505198619475a143814081425164a995a8519854a1a941849095a853a891a861a850a85198a09895a3718387a184a1a981a3819381a08190818031) = box17503_12_gram970_run48 :=
  run_from_eq row17503Orientation.signs 8 45 0x4210409621766194608442539062615260526571869064806120321060849052605254a192a186716571a251725121505198619475a143814081425164a995a8519854a1a941849095a853a891a861a850a85198a09895a3718387a184a1a981a3819381a08190818031 box17503_12_gram970_run0_eq (run_from_eq row17503Orientation.signs 8 37 0x4210409621766194608442539062615260526571869064806120321060849052605254a192a186716571a251725121505198619475a143814081425164a995a8519854a1a941849095a853a891a861a850a85198a09895a37183 box17503_12_gram970_run8_eq (run_from_eq row17503Orientation.signs 8 29 0x4210409621766194608442539062615260526571869064806120321060849052605254a192a186716571a251725121505198619475a143814081425164a995a8519854a1a941849095a8 box17503_12_gram970_run16_eq (run_from_eq row17503Orientation.signs 8 21 0x4210409621766194608442539062615260526571869064806120321060849052605254a192a186716571a251725121505198619475a143814081 box17503_12_gram970_run24_eq (run_from_eq row17503Orientation.signs 8 13 0x4210409621766194608442539062615260526571869064806120321060849052605254a192a186716571 box17503_12_gram970_run32_eq (run_from_eq row17503Orientation.signs 8 5 0x4210409621766194608442539062615260526571869064806120 box17503_12_gram970_run40_eq (box17503_12_gram970_run48_eq))))))

def box17503_12_gram970 : Tree 11 := .close 53 0x4210409621766194608442539062615260526571869064806120321060849052605254a192a186716571a251725121505198619475a143814081425164a995a8519854a1a941849095a853a891a861a850a85198a09895a3718387a184a1a981a3819381a08190818031
private theorem box17503_12_gram970_checked : box17503_12_gram970.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram966_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram970_run (by decide +kernel)

def box17503_12_gram966 : Tree 11 := .split 7 0x503153a891a851a8718387a1a381 1 8 (139477666303064) box17503_12_gram967 box17503_12_gram970
private theorem box17503_12_gram966_checked : box17503_12_gram966.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram965_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram966_run box17503_12_gram966_left_eq box17503_12_gram966_right_eq box17503_12_gram967_checked box17503_12_gram970_checked

private def box17503_12_gram971_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram965_right.bind (run row17503Orientation.signs 2 0x84909081))).map Grid.toRows)
private def box17503_12_gram971_run0 : Option (Grid 11) := box17503_12_gram971_run0Rows.map Grid.ofRows
private theorem box17503_12_gram971_run0_eq : (box17503_12_gram965_right.bind (run row17503Orientation.signs 2 0x84909081)) = box17503_12_gram971_run0 := by decide +kernel

private theorem box17503_12_gram971_run : box17503_12_gram965_right.bind (run row17503Orientation.signs 2 0x84909081) = box17503_12_gram971_run0 :=
  box17503_12_gram971_run0_eq

private def box17503_12_gram971_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram971_run0 0 0 1 8 (139477666303064) false).map Grid.toRows)
private def box17503_12_gram971_left : Option (Grid 11) := box17503_12_gram971_leftRows.map Grid.ofRows
private theorem box17503_12_gram971_left_eq : splitChild? row17503Orientation.signs box17503_12_gram971_run0 0 0 1 8 (139477666303064) false = box17503_12_gram971_left := by decide +kernel

private def box17503_12_gram971_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram971_run0 0 0 1 8 (139477666303064) true).map Grid.toRows)
private def box17503_12_gram971_right : Option (Grid 11) := box17503_12_gram971_rightRows.map Grid.ofRows
private theorem box17503_12_gram971_right_eq : splitChild? row17503Orientation.signs box17503_12_gram971_run0 0 0 1 8 (139477666303064) true = box17503_12_gram971_right := by decide +kernel

private def box17503_12_gram972_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram971_left.bind (run row17503Orientation.signs 8 0x809490a2a0929081a9419180a285905292a182a021a0a28582a0a94343814081a251a9809580215051a850a884a1a3819381a0818031))).map Grid.toRows)
private def box17503_12_gram972_run0 : Option (Grid 11) := box17503_12_gram972_run0Rows.map Grid.ofRows
private theorem box17503_12_gram972_run0_eq : (box17503_12_gram971_left.bind (run row17503Orientation.signs 8 0x809490a2a0929081a9419180a285905292a182a021a0a28582a0a94343814081a251a9809580215051a850a884a1a3819381a0818031)) = box17503_12_gram972_run0 := by decide +kernel

private def box17503_12_gram972_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram972_run0.bind (run row17503Orientation.signs 8 0x809490a2a0929081a9419180a285905292a182a021a0a28582a0a94343814081a251a9809580))).map Grid.toRows)
private def box17503_12_gram972_run8 : Option (Grid 11) := box17503_12_gram972_run8Rows.map Grid.ofRows
private theorem box17503_12_gram972_run8_eq : (box17503_12_gram972_run0.bind (run row17503Orientation.signs 8 0x809490a2a0929081a9419180a285905292a182a021a0a28582a0a94343814081a251a9809580)) = box17503_12_gram972_run8 := by decide +kernel

private def box17503_12_gram972_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram972_run8.bind (run row17503Orientation.signs 8 0x809490a2a0929081a9419180a285905292a182a021a0))).map Grid.toRows)
private def box17503_12_gram972_run16 : Option (Grid 11) := box17503_12_gram972_run16Rows.map Grid.ofRows
private theorem box17503_12_gram972_run16_eq : (box17503_12_gram972_run8.bind (run row17503Orientation.signs 8 0x809490a2a0929081a9419180a285905292a182a021a0)) = box17503_12_gram972_run16 := by decide +kernel

private def box17503_12_gram972_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram972_run16.bind (run row17503Orientation.signs 3 0x809490a2a092))).map Grid.toRows)
private def box17503_12_gram972_run24 : Option (Grid 11) := box17503_12_gram972_run24Rows.map Grid.ofRows
private theorem box17503_12_gram972_run24_eq : (box17503_12_gram972_run16.bind (run row17503Orientation.signs 3 0x809490a2a092)) = box17503_12_gram972_run24 := by decide +kernel

private theorem box17503_12_gram972_run : box17503_12_gram971_left.bind (run row17503Orientation.signs 27 0x809490a2a0929081a9419180a285905292a182a021a0a28582a0a94343814081a251a9809580215051a850a884a1a3819381a0818031) = box17503_12_gram972_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x809490a2a0929081a9419180a285905292a182a021a0a28582a0a94343814081a251a9809580215051a850a884a1a3819381a0818031 box17503_12_gram972_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x809490a2a0929081a9419180a285905292a182a021a0a28582a0a94343814081a251a9809580 box17503_12_gram972_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x809490a2a0929081a9419180a285905292a182a021a0 box17503_12_gram972_run16_eq (box17503_12_gram972_run24_eq)))

def box17503_12_gram972 : Tree 11 := .close 27 0x809490a2a0929081a9419180a285905292a182a021a0a28582a0a94343814081a251a9809580215051a850a884a1a3819381a0818031
private theorem box17503_12_gram972_checked : box17503_12_gram972.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram971_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram972_run (by decide +kernel)

private def box17503_12_gram973_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram971_right.bind (run row17503Orientation.signs 8 0x6052504354a15198954354a193814381408153a891a851a8718387a184a1a3818031))).map Grid.toRows)
private def box17503_12_gram973_run0 : Option (Grid 11) := box17503_12_gram973_run0Rows.map Grid.ofRows
private theorem box17503_12_gram973_run0_eq : (box17503_12_gram971_right.bind (run row17503Orientation.signs 8 0x6052504354a15198954354a193814381408153a891a851a8718387a184a1a3818031)) = box17503_12_gram973_run0 := by decide +kernel

private def box17503_12_gram973_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram973_run0.bind (run row17503Orientation.signs 8 0x6052504354a15198954354a1938143814081))).map Grid.toRows)
private def box17503_12_gram973_run8 : Option (Grid 11) := box17503_12_gram973_run8Rows.map Grid.ofRows
private theorem box17503_12_gram973_run8_eq : (box17503_12_gram973_run0.bind (run row17503Orientation.signs 8 0x6052504354a15198954354a1938143814081)) = box17503_12_gram973_run8 := by decide +kernel

private def box17503_12_gram973_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram973_run8.bind (run row17503Orientation.signs 1 0x6052))).map Grid.toRows)
private def box17503_12_gram973_run16 : Option (Grid 11) := box17503_12_gram973_run16Rows.map Grid.ofRows
private theorem box17503_12_gram973_run16_eq : (box17503_12_gram973_run8.bind (run row17503Orientation.signs 1 0x6052)) = box17503_12_gram973_run16 := by decide +kernel

private theorem box17503_12_gram973_run : box17503_12_gram971_right.bind (run row17503Orientation.signs 17 0x6052504354a15198954354a193814381408153a891a851a8718387a184a1a3818031) = box17503_12_gram973_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x6052504354a15198954354a193814381408153a891a851a8718387a184a1a3818031 box17503_12_gram973_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x6052504354a15198954354a1938143814081 box17503_12_gram973_run8_eq (box17503_12_gram973_run16_eq))

private def box17503_12_gram973_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram973_run16 0 0 1 10 (143883837093418) false).map Grid.toRows)
private def box17503_12_gram973_left : Option (Grid 11) := box17503_12_gram973_leftRows.map Grid.ofRows
private theorem box17503_12_gram973_left_eq : splitChild? row17503Orientation.signs box17503_12_gram973_run16 0 0 1 10 (143883837093418) false = box17503_12_gram973_left := by decide +kernel

private def box17503_12_gram973_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram973_run16 0 0 1 10 (143883837093418) true).map Grid.toRows)
private def box17503_12_gram973_right : Option (Grid 11) := box17503_12_gram973_rightRows.map Grid.ofRows
private theorem box17503_12_gram973_right_eq : splitChild? row17503Orientation.signs box17503_12_gram973_run16 0 0 1 10 (143883837093418) true = box17503_12_gram973_right := by decide +kernel

private def box17503_12_gram974_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram973_left.bind (run row17503Orientation.signs 8 0x312032a921a99276a28592a1725182a021a0a285a94375a1438182a051a897a184a1a381a081a251a941))).map Grid.toRows)
private def box17503_12_gram974_run0 : Option (Grid 11) := box17503_12_gram974_run0Rows.map Grid.ofRows
private theorem box17503_12_gram974_run0_eq : (box17503_12_gram973_left.bind (run row17503Orientation.signs 8 0x312032a921a99276a28592a1725182a021a0a285a94375a1438182a051a897a184a1a381a081a251a941)) = box17503_12_gram974_run0 := by decide +kernel

private def box17503_12_gram974_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram974_run0.bind (run row17503Orientation.signs 8 0x312032a921a99276a28592a1725182a021a0a285a94375a14381))).map Grid.toRows)
private def box17503_12_gram974_run8 : Option (Grid 11) := box17503_12_gram974_run8Rows.map Grid.ofRows
private theorem box17503_12_gram974_run8_eq : (box17503_12_gram974_run0.bind (run row17503Orientation.signs 8 0x312032a921a99276a28592a1725182a021a0a285a94375a14381)) = box17503_12_gram974_run8 := by decide +kernel

private def box17503_12_gram974_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram974_run8.bind (run row17503Orientation.signs 5 0x312032a921a99276a285))).map Grid.toRows)
private def box17503_12_gram974_run16 : Option (Grid 11) := box17503_12_gram974_run16Rows.map Grid.ofRows
private theorem box17503_12_gram974_run16_eq : (box17503_12_gram974_run8.bind (run row17503Orientation.signs 5 0x312032a921a99276a285)) = box17503_12_gram974_run16 := by decide +kernel

private theorem box17503_12_gram974_run : box17503_12_gram973_left.bind (run row17503Orientation.signs 21 0x312032a921a99276a28592a1725182a021a0a285a94375a1438182a051a897a184a1a381a081a251a941) = box17503_12_gram974_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x312032a921a99276a28592a1725182a021a0a285a94375a1438182a051a897a184a1a381a081a251a941 box17503_12_gram974_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x312032a921a99276a28592a1725182a021a0a285a94375a14381 box17503_12_gram974_run8_eq (box17503_12_gram974_run16_eq))

def box17503_12_gram974 : Tree 11 := .close 21 0x312032a921a99276a28592a1725182a021a0a285a94375a1438182a051a897a184a1a381a081a251a941
private theorem box17503_12_gram974_checked : box17503_12_gram974.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram973_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram974_run (by decide +kernel)

private def box17503_12_gram975_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram973_right.bind (run row17503Orientation.signs 8 0x5120509821769076619460847183615260528671657172516480612095a887a56194a943605297a175a170a1938143816480215064a950a8519886a791a47183a94387a184a140a1a381a081a941a031))).map Grid.toRows)
private def box17503_12_gram975_run0 : Option (Grid 11) := box17503_12_gram975_run0Rows.map Grid.ofRows
private theorem box17503_12_gram975_run0_eq : (box17503_12_gram973_right.bind (run row17503Orientation.signs 8 0x5120509821769076619460847183615260528671657172516480612095a887a56194a943605297a175a170a1938143816480215064a950a8519886a791a47183a94387a184a140a1a381a081a941a031)) = box17503_12_gram975_run0 := by decide +kernel

private def box17503_12_gram975_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram975_run0.bind (run row17503Orientation.signs 8 0x5120509821769076619460847183615260528671657172516480612095a887a56194a943605297a175a170a1938143816480215064a950a8519886a791a47183))).map Grid.toRows)
private def box17503_12_gram975_run8 : Option (Grid 11) := box17503_12_gram975_run8Rows.map Grid.ofRows
private theorem box17503_12_gram975_run8_eq : (box17503_12_gram975_run0.bind (run row17503Orientation.signs 8 0x5120509821769076619460847183615260528671657172516480612095a887a56194a943605297a175a170a1938143816480215064a950a8519886a791a47183)) = box17503_12_gram975_run8 := by decide +kernel

private def box17503_12_gram975_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram975_run8.bind (run row17503Orientation.signs 8 0x5120509821769076619460847183615260528671657172516480612095a887a56194a943605297a175a170a193814381))).map Grid.toRows)
private def box17503_12_gram975_run16 : Option (Grid 11) := box17503_12_gram975_run16Rows.map Grid.ofRows
private theorem box17503_12_gram975_run16_eq : (box17503_12_gram975_run8.bind (run row17503Orientation.signs 8 0x5120509821769076619460847183615260528671657172516480612095a887a56194a943605297a175a170a193814381)) = box17503_12_gram975_run16 := by decide +kernel

private def box17503_12_gram975_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram975_run16.bind (run row17503Orientation.signs 8 0x5120509821769076619460847183615260528671657172516480612095a887a5))).map Grid.toRows)
private def box17503_12_gram975_run24 : Option (Grid 11) := box17503_12_gram975_run24Rows.map Grid.ofRows
private theorem box17503_12_gram975_run24_eq : (box17503_12_gram975_run16.bind (run row17503Orientation.signs 8 0x5120509821769076619460847183615260528671657172516480612095a887a5)) = box17503_12_gram975_run24 := by decide +kernel

private def box17503_12_gram975_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram975_run24.bind (run row17503Orientation.signs 8 0x51205098217690766194608471836152))).map Grid.toRows)
private def box17503_12_gram975_run32 : Option (Grid 11) := box17503_12_gram975_run32Rows.map Grid.ofRows
private theorem box17503_12_gram975_run32_eq : (box17503_12_gram975_run24.bind (run row17503Orientation.signs 8 0x51205098217690766194608471836152)) = box17503_12_gram975_run32 := by decide +kernel

private theorem box17503_12_gram975_run : box17503_12_gram973_right.bind (run row17503Orientation.signs 40 0x5120509821769076619460847183615260528671657172516480612095a887a56194a943605297a175a170a1938143816480215064a950a8519886a791a47183a94387a184a140a1a381a081a941a031) = box17503_12_gram975_run32 :=
  run_from_eq row17503Orientation.signs 8 32 0x5120509821769076619460847183615260528671657172516480612095a887a56194a943605297a175a170a1938143816480215064a950a8519886a791a47183a94387a184a140a1a381a081a941a031 box17503_12_gram975_run0_eq (run_from_eq row17503Orientation.signs 8 24 0x5120509821769076619460847183615260528671657172516480612095a887a56194a943605297a175a170a1938143816480215064a950a8519886a791a47183 box17503_12_gram975_run8_eq (run_from_eq row17503Orientation.signs 8 16 0x5120509821769076619460847183615260528671657172516480612095a887a56194a943605297a175a170a193814381 box17503_12_gram975_run16_eq (run_from_eq row17503Orientation.signs 8 8 0x5120509821769076619460847183615260528671657172516480612095a887a5 box17503_12_gram975_run24_eq (box17503_12_gram975_run32_eq))))

def box17503_12_gram975 : Tree 11 := .close 40 0x5120509821769076619460847183615260528671657172516480612095a887a56194a943605297a175a170a1938143816480215064a950a8519886a791a47183a94387a184a140a1a381a081a941a031
private theorem box17503_12_gram975_checked : box17503_12_gram975.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram973_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram975_run (by decide +kernel)

def box17503_12_gram973 : Tree 11 := .split 17 0x6052504354a15198954354a193814381408153a891a851a8718387a184a1a3818031 1 10 (143883837093418) box17503_12_gram974 box17503_12_gram975
private theorem box17503_12_gram973_checked : box17503_12_gram973.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram971_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram973_run box17503_12_gram973_left_eq box17503_12_gram973_right_eq box17503_12_gram974_checked box17503_12_gram975_checked

def box17503_12_gram971 : Tree 11 := .split 2 0x84909081 1 8 (139477666303064) box17503_12_gram972 box17503_12_gram973
private theorem box17503_12_gram971_checked : box17503_12_gram971.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram965_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram971_run box17503_12_gram971_left_eq box17503_12_gram971_right_eq box17503_12_gram972_checked box17503_12_gram973_checked

def box17503_12_gram965 : Tree 11 := .split 4 0x903191a891a451a4 8 10 (-112815980040714) box17503_12_gram966 box17503_12_gram971
private theorem box17503_12_gram965_checked : box17503_12_gram965.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram955_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram965_run box17503_12_gram965_left_eq box17503_12_gram965_right_eq box17503_12_gram966_checked box17503_12_gram971_checked

def box17503_12_gram955 : Tree 11 := .split 3 0x938191a88031 1 10 (137670265682877) box17503_12_gram956 box17503_12_gram965
private theorem box17503_12_gram955_checked : box17503_12_gram955.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram945_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram955_run box17503_12_gram955_left_eq box17503_12_gram955_right_eq box17503_12_gram956_checked box17503_12_gram965_checked

def box17503_12_gram945 : Tree 11 := .split 0 0x0 1 8 (127412003606019) box17503_12_gram946 box17503_12_gram955
theorem box17503_12_gram945_checked : box17503_12_gram945.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram917_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram945_run box17503_12_gram945_left_eq box17503_12_gram945_right_eq box17503_12_gram946_checked box17503_12_gram955_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
