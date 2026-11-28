module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part02.Row1373Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part02.Row1373Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 1373 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box1373_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row1373Pattern row1373Cuts (206373934487043, 206743370393976)))).map Grid.toRows)
private def box1373_7_start : Option (Grid 12) := box1373_7_startRows.map Grid.ofRows
private theorem box1373_7_start_eq : (some (angleStart row1373Pattern row1373Cuts (206373934487043, 206743370393976))) = box1373_7_start := by decide +kernel

private def box1373_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_7_start.bind (run row1373Orientation.signs 8 0xa195a865a26582659184843180314031643064a996a895a865a896a5a8653184a49391439381843165a8958696a5a865a365538431849143a0729381843165a89586a86531849143658293814081843140313180))).map Grid.toRows)
private def box1373_7_gram0_run0 : Option (Grid 12) := box1373_7_gram0_run0Rows.map Grid.ofRows
private theorem box1373_7_gram0_run0_eq : (box1373_7_start.bind (run row1373Orientation.signs 8 0xa195a865a26582659184843180314031643064a996a895a865a896a5a8653184a49391439381843165a8958696a5a865a365538431849143a0729381843165a89586a86531849143658293814081843140313180)) = box1373_7_gram0_run0 := by decide +kernel

private def box1373_7_gram0_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_7_gram0_run0.bind (run row1373Orientation.signs 8 0xa195a865a26582659184843180314031643064a996a895a865a896a5a8653184a49391439381843165a8958696a5a865a365538431849143a0729381843165a89586a865))).map Grid.toRows)
private def box1373_7_gram0_run8 : Option (Grid 12) := box1373_7_gram0_run8Rows.map Grid.ofRows
private theorem box1373_7_gram0_run8_eq : (box1373_7_gram0_run0.bind (run row1373Orientation.signs 8 0xa195a865a26582659184843180314031643064a996a895a865a896a5a8653184a49391439381843165a8958696a5a865a365538431849143a0729381843165a89586a865)) = box1373_7_gram0_run8 := by decide +kernel

private def box1373_7_gram0_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_7_gram0_run8.bind (run row1373Orientation.signs 8 0xa195a865a26582659184843180314031643064a996a895a865a896a5a8653184a49391439381843165a8958696a5a865a3655384))).map Grid.toRows)
private def box1373_7_gram0_run16 : Option (Grid 12) := box1373_7_gram0_run16Rows.map Grid.ofRows
private theorem box1373_7_gram0_run16_eq : (box1373_7_gram0_run8.bind (run row1373Orientation.signs 8 0xa195a865a26582659184843180314031643064a996a895a865a896a5a8653184a49391439381843165a8958696a5a865a3655384)) = box1373_7_gram0_run16 := by decide +kernel

private def box1373_7_gram0_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_7_gram0_run16.bind (run row1373Orientation.signs 8 0xa195a865a26582659184843180314031643064a996a895a865a896a5a8653184a4939143))).map Grid.toRows)
private def box1373_7_gram0_run24 : Option (Grid 12) := box1373_7_gram0_run24Rows.map Grid.ofRows
private theorem box1373_7_gram0_run24_eq : (box1373_7_gram0_run16.bind (run row1373Orientation.signs 8 0xa195a865a26582659184843180314031643064a996a895a865a896a5a8653184a4939143)) = box1373_7_gram0_run24 := by decide +kernel

private def box1373_7_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_7_gram0_run24.bind (run row1373Orientation.signs 8 0xa195a865a26582659184843180314031643064a9))).map Grid.toRows)
private def box1373_7_gram0_run32 : Option (Grid 12) := box1373_7_gram0_run32Rows.map Grid.ofRows
private theorem box1373_7_gram0_run32_eq : (box1373_7_gram0_run24.bind (run row1373Orientation.signs 8 0xa195a865a26582659184843180314031643064a9)) = box1373_7_gram0_run32 := by decide +kernel

private def box1373_7_gram0_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_7_gram0_run32.bind (run row1373Orientation.signs 2 0xa195a865))).map Grid.toRows)
private def box1373_7_gram0_run40 : Option (Grid 12) := box1373_7_gram0_run40Rows.map Grid.ofRows
private theorem box1373_7_gram0_run40_eq : (box1373_7_gram0_run32.bind (run row1373Orientation.signs 2 0xa195a865)) = box1373_7_gram0_run40 := by decide +kernel

private theorem box1373_7_gram0_run : box1373_7_start.bind (run row1373Orientation.signs 42 0xa195a865a26582659184843180314031643064a996a895a865a896a5a8653184a49391439381843165a8958696a5a865a365538431849143a0729381843165a89586a86531849143658293814081843140313180) = box1373_7_gram0_run40 :=
  run_from_eq row1373Orientation.signs 8 34 0xa195a865a26582659184843180314031643064a996a895a865a896a5a8653184a49391439381843165a8958696a5a865a365538431849143a0729381843165a89586a86531849143658293814081843140313180 box1373_7_gram0_run0_eq (run_from_eq row1373Orientation.signs 8 26 0xa195a865a26582659184843180314031643064a996a895a865a896a5a8653184a49391439381843165a8958696a5a865a365538431849143a0729381843165a89586a865 box1373_7_gram0_run8_eq (run_from_eq row1373Orientation.signs 8 18 0xa195a865a26582659184843180314031643064a996a895a865a896a5a8653184a49391439381843165a8958696a5a865a3655384 box1373_7_gram0_run16_eq (run_from_eq row1373Orientation.signs 8 10 0xa195a865a26582659184843180314031643064a996a895a865a896a5a8653184a4939143 box1373_7_gram0_run24_eq (run_from_eq row1373Orientation.signs 8 2 0xa195a865a26582659184843180314031643064a9 box1373_7_gram0_run32_eq (box1373_7_gram0_run40_eq)))))

private def box1373_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row1373Orientation.signs box1373_7_gram0_run40 0 0 0 5 (113188284582429) false).map Grid.toRows)
private def box1373_7_gram0_left : Option (Grid 12) := box1373_7_gram0_leftRows.map Grid.ofRows
private theorem box1373_7_gram0_left_eq : splitChild? row1373Orientation.signs box1373_7_gram0_run40 0 0 0 5 (113188284582429) false = box1373_7_gram0_left := by decide +kernel

private def box1373_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row1373Orientation.signs box1373_7_gram0_run40 0 0 0 5 (113188284582429) true).map Grid.toRows)
private def box1373_7_gram0_right : Option (Grid 12) := box1373_7_gram0_rightRows.map Grid.ofRows
private theorem box1373_7_gram0_right_eq : splitChild? row1373Orientation.signs box1373_7_gram0_run40 0 0 0 5 (113188284582429) true = box1373_7_gram0_right := by decide +kernel

private def box1373_7_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_7_gram0_left.bind (run row1373Orientation.signs 1 0x2150))).map Grid.toRows)
private def box1373_7_gram1_run0 : Option (Grid 12) := box1373_7_gram1_run0Rows.map Grid.ofRows
private theorem box1373_7_gram1_run0_eq : (box1373_7_gram0_left.bind (run row1373Orientation.signs 1 0x2150)) = box1373_7_gram1_run0 := by decide +kernel

private theorem box1373_7_gram1_run : box1373_7_gram0_left.bind (run row1373Orientation.signs 1 0x2150) = box1373_7_gram1_run0 :=
  box1373_7_gram1_run0_eq

private def box1373_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row1373Orientation.signs box1373_7_gram1_run0 0 0 3 5 (-120246733661160) false).map Grid.toRows)
private def box1373_7_gram1_left : Option (Grid 12) := box1373_7_gram1_leftRows.map Grid.ofRows
private theorem box1373_7_gram1_left_eq : splitChild? row1373Orientation.signs box1373_7_gram1_run0 0 0 3 5 (-120246733661160) false = box1373_7_gram1_left := by decide +kernel

private def box1373_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row1373Orientation.signs box1373_7_gram1_run0 0 0 3 5 (-120246733661160) true).map Grid.toRows)
private def box1373_7_gram1_right : Option (Grid 12) := box1373_7_gram1_rightRows.map Grid.ofRows
private theorem box1373_7_gram1_right_eq : splitChild? row1373Orientation.signs box1373_7_gram1_run0 0 0 3 5 (-120246733661160) true = box1373_7_gram1_right := by decide +kernel

private def box1373_7_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_7_gram1_left.bind (run row1373Orientation.signs 8 0xa08464a7a486a194a463a072a481a381a28164a7a1867685a865a194a06387537643a4815361645165316120a186a8658265a1946053536165316120a495a365615360535431))).map Grid.toRows)
private def box1373_7_gram2_run0 : Option (Grid 12) := box1373_7_gram2_run0Rows.map Grid.ofRows
private theorem box1373_7_gram2_run0_eq : (box1373_7_gram1_left.bind (run row1373Orientation.signs 8 0xa08464a7a486a194a463a072a481a381a28164a7a1867685a865a194a06387537643a4815361645165316120a186a8658265a1946053536165316120a495a365615360535431)) = box1373_7_gram2_run0 := by decide +kernel

private def box1373_7_gram2_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_7_gram2_run0.bind (run row1373Orientation.signs 8 0xa08464a7a486a194a463a072a481a381a28164a7a1867685a865a194a06387537643a4815361645165316120a186a8658265a1946053))).map Grid.toRows)
private def box1373_7_gram2_run8 : Option (Grid 12) := box1373_7_gram2_run8Rows.map Grid.ofRows
private theorem box1373_7_gram2_run8_eq : (box1373_7_gram2_run0.bind (run row1373Orientation.signs 8 0xa08464a7a486a194a463a072a481a381a28164a7a1867685a865a194a06387537643a4815361645165316120a186a8658265a1946053)) = box1373_7_gram2_run8 := by decide +kernel

private def box1373_7_gram2_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_7_gram2_run8.bind (run row1373Orientation.signs 8 0xa08464a7a486a194a463a072a481a381a28164a7a1867685a865a194a06387537643a4815361))).map Grid.toRows)
private def box1373_7_gram2_run16 : Option (Grid 12) := box1373_7_gram2_run16Rows.map Grid.ofRows
private theorem box1373_7_gram2_run16_eq : (box1373_7_gram2_run8.bind (run row1373Orientation.signs 8 0xa08464a7a486a194a463a072a481a381a28164a7a1867685a865a194a06387537643a4815361)) = box1373_7_gram2_run16 := by decide +kernel

private def box1373_7_gram2_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_7_gram2_run16.bind (run row1373Orientation.signs 8 0xa08464a7a486a194a463a072a481a381a28164a7a186))).map Grid.toRows)
private def box1373_7_gram2_run24 : Option (Grid 12) := box1373_7_gram2_run24Rows.map Grid.ofRows
private theorem box1373_7_gram2_run24_eq : (box1373_7_gram2_run16.bind (run row1373Orientation.signs 8 0xa08464a7a486a194a463a072a481a381a28164a7a186)) = box1373_7_gram2_run24 := by decide +kernel

private def box1373_7_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_7_gram2_run24.bind (run row1373Orientation.signs 3 0xa08464a7a486))).map Grid.toRows)
private def box1373_7_gram2_run32 : Option (Grid 12) := box1373_7_gram2_run32Rows.map Grid.ofRows
private theorem box1373_7_gram2_run32_eq : (box1373_7_gram2_run24.bind (run row1373Orientation.signs 3 0xa08464a7a486)) = box1373_7_gram2_run32 := by decide +kernel

private theorem box1373_7_gram2_run : box1373_7_gram1_left.bind (run row1373Orientation.signs 35 0xa08464a7a486a194a463a072a481a381a28164a7a1867685a865a194a06387537643a4815361645165316120a186a8658265a1946053536165316120a495a365615360535431) = box1373_7_gram2_run32 :=
  run_from_eq row1373Orientation.signs 8 27 0xa08464a7a486a194a463a072a481a381a28164a7a1867685a865a194a06387537643a4815361645165316120a186a8658265a1946053536165316120a495a365615360535431 box1373_7_gram2_run0_eq (run_from_eq row1373Orientation.signs 8 19 0xa08464a7a486a194a463a072a481a381a28164a7a1867685a865a194a06387537643a4815361645165316120a186a8658265a1946053 box1373_7_gram2_run8_eq (run_from_eq row1373Orientation.signs 8 11 0xa08464a7a486a194a463a072a481a381a28164a7a1867685a865a194a06387537643a4815361 box1373_7_gram2_run16_eq (run_from_eq row1373Orientation.signs 8 3 0xa08464a7a486a194a463a072a481a381a28164a7a186 box1373_7_gram2_run24_eq (box1373_7_gram2_run32_eq))))

private def box1373_7_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row1373Orientation.signs box1373_7_gram2_run32 0 0 0 5 (67167443027604) false).map Grid.toRows)
private def box1373_7_gram2_left : Option (Grid 12) := box1373_7_gram2_leftRows.map Grid.ofRows
private theorem box1373_7_gram2_left_eq : splitChild? row1373Orientation.signs box1373_7_gram2_run32 0 0 0 5 (67167443027604) false = box1373_7_gram2_left := by decide +kernel

private def box1373_7_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row1373Orientation.signs box1373_7_gram2_run32 0 0 0 5 (67167443027604) true).map Grid.toRows)
private def box1373_7_gram2_right : Option (Grid 12) := box1373_7_gram2_rightRows.map Grid.ofRows
private theorem box1373_7_gram2_right_eq : splitChild? row1373Orientation.signs box1373_7_gram2_run32 0 0 0 5 (67167443027604) true = box1373_7_gram2_right := by decide +kernel

private def box1373_7_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_7_gram2_left.bind (run row1373Orientation.signs 8 0xa651652161a5a165a1747183a163875353617150215071206120605350212150))).map Grid.toRows)
private def box1373_7_gram3_run0 : Option (Grid 12) := box1373_7_gram3_run0Rows.map Grid.ofRows
private theorem box1373_7_gram3_run0_eq : (box1373_7_gram2_left.bind (run row1373Orientation.signs 8 0xa651652161a5a165a1747183a163875353617150215071206120605350212150)) = box1373_7_gram3_run0 := by decide +kernel

private def box1373_7_gram3_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_7_gram3_run0.bind (run row1373Orientation.signs 8 0xa651652161a5a165a1747183a1638753))).map Grid.toRows)
private def box1373_7_gram3_run8 : Option (Grid 12) := box1373_7_gram3_run8Rows.map Grid.ofRows
private theorem box1373_7_gram3_run8_eq : (box1373_7_gram3_run0.bind (run row1373Orientation.signs 8 0xa651652161a5a165a1747183a1638753)) = box1373_7_gram3_run8 := by decide +kernel

private theorem box1373_7_gram3_run : box1373_7_gram2_left.bind (run row1373Orientation.signs 16 0xa651652161a5a165a1747183a163875353617150215071206120605350212150) = box1373_7_gram3_run8 :=
  run_from_eq row1373Orientation.signs 8 8 0xa651652161a5a165a1747183a163875353617150215071206120605350212150 box1373_7_gram3_run0_eq (box1373_7_gram3_run8_eq)

def box1373_7_gram3 : Tree 12 := .close 16 0xa651652161a5a165a1747183a163875353617150215071206120605350212150
private theorem box1373_7_gram3_checked : box1373_7_gram3.checkToFrom row1373Orientation.signs (fun _ => false) box1373_7_gram2_left = true :=
  Tree.checkToFrom_close_eq box1373_7_gram3_run (by decide +kernel)

private def box1373_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_7_gram2_right.bind (run row1373Orientation.signs 8 0xa651a54154a6a486a1656451653154706120541040a7a0656053a051))).map Grid.toRows)
private def box1373_7_gram4_run0 : Option (Grid 12) := box1373_7_gram4_run0Rows.map Grid.ofRows
private theorem box1373_7_gram4_run0_eq : (box1373_7_gram2_right.bind (run row1373Orientation.signs 8 0xa651a54154a6a486a1656451653154706120541040a7a0656053a051)) = box1373_7_gram4_run0 := by decide +kernel

private def box1373_7_gram4_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_7_gram4_run0.bind (run row1373Orientation.signs 6 0xa651a54154a6a486a1656451))).map Grid.toRows)
private def box1373_7_gram4_run8 : Option (Grid 12) := box1373_7_gram4_run8Rows.map Grid.ofRows
private theorem box1373_7_gram4_run8_eq : (box1373_7_gram4_run0.bind (run row1373Orientation.signs 6 0xa651a54154a6a486a1656451)) = box1373_7_gram4_run8 := by decide +kernel

private theorem box1373_7_gram4_run : box1373_7_gram2_right.bind (run row1373Orientation.signs 14 0xa651a54154a6a486a1656451653154706120541040a7a0656053a051) = box1373_7_gram4_run8 :=
  run_from_eq row1373Orientation.signs 8 6 0xa651a54154a6a486a1656451653154706120541040a7a0656053a051 box1373_7_gram4_run0_eq (box1373_7_gram4_run8_eq)

def box1373_7_gram4 : Tree 12 := .close 14 0xa651a54154a6a486a1656451653154706120541040a7a0656053a051
private theorem box1373_7_gram4_checked : box1373_7_gram4.checkToFrom row1373Orientation.signs (fun _ => false) box1373_7_gram2_right = true :=
  Tree.checkToFrom_close_eq box1373_7_gram4_run (by decide +kernel)

def box1373_7_gram2 : Tree 12 := .split 35 0xa08464a7a486a194a463a072a481a381a28164a7a1867685a865a194a06387537643a4815361645165316120a186a8658265a1946053536165316120a495a365615360535431 0 5 (67167443027604) box1373_7_gram3 box1373_7_gram4
private theorem box1373_7_gram2_checked : box1373_7_gram2.checkToFrom row1373Orientation.signs (fun _ => false) box1373_7_gram1_left = true :=
  Tree.checkToFrom_split_eq box1373_7_gram2_run box1373_7_gram2_left_eq box1373_7_gram2_right_eq box1373_7_gram3_checked box1373_7_gram4_checked

private def box1373_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_7_gram1_right.bind (run row1373Orientation.signs 8 0xa084a072a28182a5a194a453a281a194538454738753a453a385a375538454835473))).map Grid.toRows)
private def box1373_7_gram5_run0 : Option (Grid 12) := box1373_7_gram5_run0Rows.map Grid.ofRows
private theorem box1373_7_gram5_run0_eq : (box1373_7_gram1_right.bind (run row1373Orientation.signs 8 0xa084a072a28182a5a194a453a281a194538454738753a453a385a375538454835473)) = box1373_7_gram5_run0 := by decide +kernel

private def box1373_7_gram5_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_7_gram5_run0.bind (run row1373Orientation.signs 8 0xa084a072a28182a5a194a453a281a1945384))).map Grid.toRows)
private def box1373_7_gram5_run8 : Option (Grid 12) := box1373_7_gram5_run8Rows.map Grid.ofRows
private theorem box1373_7_gram5_run8_eq : (box1373_7_gram5_run0.bind (run row1373Orientation.signs 8 0xa084a072a28182a5a194a453a281a1945384)) = box1373_7_gram5_run8 := by decide +kernel

private def box1373_7_gram5_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_7_gram5_run8.bind (run row1373Orientation.signs 1 0xa084))).map Grid.toRows)
private def box1373_7_gram5_run16 : Option (Grid 12) := box1373_7_gram5_run16Rows.map Grid.ofRows
private theorem box1373_7_gram5_run16_eq : (box1373_7_gram5_run8.bind (run row1373Orientation.signs 1 0xa084)) = box1373_7_gram5_run16 := by decide +kernel

private theorem box1373_7_gram5_run : box1373_7_gram1_right.bind (run row1373Orientation.signs 17 0xa084a072a28182a5a194a453a281a194538454738753a453a385a375538454835473) = box1373_7_gram5_run16 :=
  run_from_eq row1373Orientation.signs 8 9 0xa084a072a28182a5a194a453a281a194538454738753a453a385a375538454835473 box1373_7_gram5_run0_eq (run_from_eq row1373Orientation.signs 8 1 0xa084a072a28182a5a194a453a281a1945384 box1373_7_gram5_run8_eq (box1373_7_gram5_run16_eq))

private def box1373_7_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row1373Orientation.signs box1373_7_gram5_run16 0 0 0 5 (67167443027604) false).map Grid.toRows)
private def box1373_7_gram5_left : Option (Grid 12) := box1373_7_gram5_leftRows.map Grid.ofRows
private theorem box1373_7_gram5_left_eq : splitChild? row1373Orientation.signs box1373_7_gram5_run16 0 0 0 5 (67167443027604) false = box1373_7_gram5_left := by decide +kernel

private def box1373_7_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row1373Orientation.signs box1373_7_gram5_run16 0 0 0 5 (67167443027604) true).map Grid.toRows)
private def box1373_7_gram5_right : Option (Grid 12) := box1373_7_gram5_rightRows.map Grid.ofRows
private theorem box1373_7_gram5_right_eq : splitChild? row1373Orientation.signs box1373_7_gram5_run16 0 0 0 5 (67167443027604) true = box1373_7_gram5_right := by decide +kernel

private def box1373_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_7_gram5_left.bind (run row1373Orientation.signs 8 0xa36131a0a350a1506120a51060a5a174a372a062a481a251a0515021a15071502150a174a062a251a051502171502150a1868175a174a18250217150215071206120605250212150))).map Grid.toRows)
private def box1373_7_gram6_run0 : Option (Grid 12) := box1373_7_gram6_run0Rows.map Grid.ofRows
private theorem box1373_7_gram6_run0_eq : (box1373_7_gram5_left.bind (run row1373Orientation.signs 8 0xa36131a0a350a1506120a51060a5a174a372a062a481a251a0515021a15071502150a174a062a251a051502171502150a1868175a174a18250217150215071206120605250212150)) = box1373_7_gram6_run0 := by decide +kernel

private def box1373_7_gram6_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_7_gram6_run0.bind (run row1373Orientation.signs 8 0xa36131a0a350a1506120a51060a5a174a372a062a481a251a0515021a15071502150a174a062a251a051502171502150a1868175a174a182))).map Grid.toRows)
private def box1373_7_gram6_run8 : Option (Grid 12) := box1373_7_gram6_run8Rows.map Grid.ofRows
private theorem box1373_7_gram6_run8_eq : (box1373_7_gram6_run0.bind (run row1373Orientation.signs 8 0xa36131a0a350a1506120a51060a5a174a372a062a481a251a0515021a15071502150a174a062a251a051502171502150a1868175a174a182)) = box1373_7_gram6_run8 := by decide +kernel

private def box1373_7_gram6_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_7_gram6_run8.bind (run row1373Orientation.signs 8 0xa36131a0a350a1506120a51060a5a174a372a062a481a251a0515021a15071502150a174a062a251))).map Grid.toRows)
private def box1373_7_gram6_run16 : Option (Grid 12) := box1373_7_gram6_run16Rows.map Grid.ofRows
private theorem box1373_7_gram6_run16_eq : (box1373_7_gram6_run8.bind (run row1373Orientation.signs 8 0xa36131a0a350a1506120a51060a5a174a372a062a481a251a0515021a15071502150a174a062a251)) = box1373_7_gram6_run16 := by decide +kernel

private def box1373_7_gram6_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_7_gram6_run16.bind (run row1373Orientation.signs 8 0xa36131a0a350a1506120a51060a5a174a372a062a481a251))).map Grid.toRows)
private def box1373_7_gram6_run24 : Option (Grid 12) := box1373_7_gram6_run24Rows.map Grid.ofRows
private theorem box1373_7_gram6_run24_eq : (box1373_7_gram6_run16.bind (run row1373Orientation.signs 8 0xa36131a0a350a1506120a51060a5a174a372a062a481a251)) = box1373_7_gram6_run24 := by decide +kernel

private def box1373_7_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_7_gram6_run24.bind (run row1373Orientation.signs 4 0xa36131a0a350a150))).map Grid.toRows)
private def box1373_7_gram6_run32 : Option (Grid 12) := box1373_7_gram6_run32Rows.map Grid.ofRows
private theorem box1373_7_gram6_run32_eq : (box1373_7_gram6_run24.bind (run row1373Orientation.signs 4 0xa36131a0a350a150)) = box1373_7_gram6_run32 := by decide +kernel

private theorem box1373_7_gram6_run : box1373_7_gram5_left.bind (run row1373Orientation.signs 36 0xa36131a0a350a1506120a51060a5a174a372a062a481a251a0515021a15071502150a174a062a251a051502171502150a1868175a174a18250217150215071206120605250212150) = box1373_7_gram6_run32 :=
  run_from_eq row1373Orientation.signs 8 28 0xa36131a0a350a1506120a51060a5a174a372a062a481a251a0515021a15071502150a174a062a251a051502171502150a1868175a174a18250217150215071206120605250212150 box1373_7_gram6_run0_eq (run_from_eq row1373Orientation.signs 8 20 0xa36131a0a350a1506120a51060a5a174a372a062a481a251a0515021a15071502150a174a062a251a051502171502150a1868175a174a182 box1373_7_gram6_run8_eq (run_from_eq row1373Orientation.signs 8 12 0xa36131a0a350a1506120a51060a5a174a372a062a481a251a0515021a15071502150a174a062a251 box1373_7_gram6_run16_eq (run_from_eq row1373Orientation.signs 8 4 0xa36131a0a350a1506120a51060a5a174a372a062a481a251 box1373_7_gram6_run24_eq (box1373_7_gram6_run32_eq))))

def box1373_7_gram6 : Tree 12 := .close 36 0xa36131a0a350a1506120a51060a5a174a372a062a481a251a0515021a15071502150a174a062a251a051502171502150a1868175a174a18250217150215071206120605250212150
private theorem box1373_7_gram6_checked : box1373_7_gram6.checkToFrom row1373Orientation.signs (fun _ => false) box1373_7_gram5_left = true :=
  Tree.checkToFrom_close_eq box1373_7_gram6_run (by decide +kernel)

private theorem box1373_7_gram7_run : box1373_7_gram5_right.bind (run row1373Orientation.signs 0 0x0) = box1373_7_gram5_right :=
  run_from_zero row1373Orientation.signs 0 box1373_7_gram5_right

private def box1373_7_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row1373Orientation.signs box1373_7_gram5_right 0 0 3 5 (-79826282685792) false).map Grid.toRows)
private def box1373_7_gram7_left : Option (Grid 12) := box1373_7_gram7_leftRows.map Grid.ofRows
private theorem box1373_7_gram7_left_eq : splitChild? row1373Orientation.signs box1373_7_gram5_right 0 0 3 5 (-79826282685792) false = box1373_7_gram7_left := by decide +kernel

private def box1373_7_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row1373Orientation.signs box1373_7_gram5_right 0 0 3 5 (-79826282685792) true).map Grid.toRows)
private def box1373_7_gram7_right : Option (Grid 12) := box1373_7_gram7_rightRows.map Grid.ofRows
private theorem box1373_7_gram7_right_eq : splitChild? row1373Orientation.signs box1373_7_gram5_right 0 0 3 5 (-79826282685792) true = box1373_7_gram7_right := by decide +kernel

private def box1373_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_7_gram7_left.bind (run row1373Orientation.signs 8 0x406364516480612060a780a5a0515470a084406364a7a186a06364816430612076a861a8a487a365a1948753a45361536053))).map Grid.toRows)
private def box1373_7_gram8_run0 : Option (Grid 12) := box1373_7_gram8_run0Rows.map Grid.ofRows
private theorem box1373_7_gram8_run0_eq : (box1373_7_gram7_left.bind (run row1373Orientation.signs 8 0x406364516480612060a780a5a0515470a084406364a7a186a06364816430612076a861a8a487a365a1948753a45361536053)) = box1373_7_gram8_run0 := by decide +kernel

private def box1373_7_gram8_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_7_gram8_run0.bind (run row1373Orientation.signs 8 0x406364516480612060a780a5a0515470a084406364a7a186a06364816430612076a8))).map Grid.toRows)
private def box1373_7_gram8_run8 : Option (Grid 12) := box1373_7_gram8_run8Rows.map Grid.ofRows
private theorem box1373_7_gram8_run8_eq : (box1373_7_gram8_run0.bind (run row1373Orientation.signs 8 0x406364516480612060a780a5a0515470a084406364a7a186a06364816430612076a8)) = box1373_7_gram8_run8 := by decide +kernel

private def box1373_7_gram8_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_7_gram8_run8.bind (run row1373Orientation.signs 8 0x406364516480612060a780a5a0515470a084))).map Grid.toRows)
private def box1373_7_gram8_run16 : Option (Grid 12) := box1373_7_gram8_run16Rows.map Grid.ofRows
private theorem box1373_7_gram8_run16_eq : (box1373_7_gram8_run8.bind (run row1373Orientation.signs 8 0x406364516480612060a780a5a0515470a084)) = box1373_7_gram8_run16 := by decide +kernel

private def box1373_7_gram8_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_7_gram8_run16.bind (run row1373Orientation.signs 1 0x4063))).map Grid.toRows)
private def box1373_7_gram8_run24 : Option (Grid 12) := box1373_7_gram8_run24Rows.map Grid.ofRows
private theorem box1373_7_gram8_run24_eq : (box1373_7_gram8_run16.bind (run row1373Orientation.signs 1 0x4063)) = box1373_7_gram8_run24 := by decide +kernel

private theorem box1373_7_gram8_run : box1373_7_gram7_left.bind (run row1373Orientation.signs 25 0x406364516480612060a780a5a0515470a084406364a7a186a06364816430612076a861a8a487a365a1948753a45361536053) = box1373_7_gram8_run24 :=
  run_from_eq row1373Orientation.signs 8 17 0x406364516480612060a780a5a0515470a084406364a7a186a06364816430612076a861a8a487a365a1948753a45361536053 box1373_7_gram8_run0_eq (run_from_eq row1373Orientation.signs 8 9 0x406364516480612060a780a5a0515470a084406364a7a186a06364816430612076a8 box1373_7_gram8_run8_eq (run_from_eq row1373Orientation.signs 8 1 0x406364516480612060a780a5a0515470a084 box1373_7_gram8_run16_eq (box1373_7_gram8_run24_eq)))

private def box1373_7_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row1373Orientation.signs box1373_7_gram8_run24 0 0 0 5 (90177863805016) false).map Grid.toRows)
private def box1373_7_gram8_left : Option (Grid 12) := box1373_7_gram8_leftRows.map Grid.ofRows
private theorem box1373_7_gram8_left_eq : splitChild? row1373Orientation.signs box1373_7_gram8_run24 0 0 0 5 (90177863805016) false = box1373_7_gram8_left := by decide +kernel

private def box1373_7_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row1373Orientation.signs box1373_7_gram8_run24 0 0 0 5 (90177863805016) true).map Grid.toRows)
private def box1373_7_gram8_right : Option (Grid 12) := box1373_7_gram8_rightRows.map Grid.ofRows
private theorem box1373_7_gram8_right_eq : splitChild? row1373Orientation.signs box1373_7_gram8_run24 0 0 0 5 (90177863805016) true = box1373_7_gram8_right := by decide +kernel

private theorem box1373_7_gram9_run : box1373_7_gram8_left.bind (run row1373Orientation.signs 0 0x0) = box1373_7_gram8_left :=
  run_from_zero row1373Orientation.signs 0 box1373_7_gram8_left

private def box1373_7_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row1373Orientation.signs box1373_7_gram8_left 0 0 3 5 (-100036508173476) false).map Grid.toRows)
private def box1373_7_gram9_left : Option (Grid 12) := box1373_7_gram9_leftRows.map Grid.ofRows
private theorem box1373_7_gram9_left_eq : splitChild? row1373Orientation.signs box1373_7_gram8_left 0 0 3 5 (-100036508173476) false = box1373_7_gram9_left := by decide +kernel

private def box1373_7_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row1373Orientation.signs box1373_7_gram8_left 0 0 3 5 (-100036508173476) true).map Grid.toRows)
private def box1373_7_gram9_right : Option (Grid 12) := box1373_7_gram9_rightRows.map Grid.ofRows
private theorem box1373_7_gram9_right_eq : splitChild? row1373Orientation.signs box1373_7_gram8_left 0 0 3 5 (-100036508173476) true = box1373_7_gram9_right := by decide +kernel

private def box1373_7_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_7_gram9_left.bind (run row1373Orientation.signs 8 0x31a661a5a174a354715454615470541064a861a840a7a186a0868075a065a17471838673a0637063612076a8a4878175a3657184875376536053))).map Grid.toRows)
private def box1373_7_gram10_run0 : Option (Grid 12) := box1373_7_gram10_run0Rows.map Grid.ofRows
private theorem box1373_7_gram10_run0_eq : (box1373_7_gram9_left.bind (run row1373Orientation.signs 8 0x31a661a5a174a354715454615470541064a861a840a7a186a0868075a065a17471838673a0637063612076a8a4878175a3657184875376536053)) = box1373_7_gram10_run0 := by decide +kernel

private def box1373_7_gram10_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_7_gram10_run0.bind (run row1373Orientation.signs 8 0x31a661a5a174a354715454615470541064a861a840a7a186a0868075a065a17471838673a06370636120))).map Grid.toRows)
private def box1373_7_gram10_run8 : Option (Grid 12) := box1373_7_gram10_run8Rows.map Grid.ofRows
private theorem box1373_7_gram10_run8_eq : (box1373_7_gram10_run0.bind (run row1373Orientation.signs 8 0x31a661a5a174a354715454615470541064a861a840a7a186a0868075a065a17471838673a06370636120)) = box1373_7_gram10_run8 := by decide +kernel

private def box1373_7_gram10_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_7_gram10_run8.bind (run row1373Orientation.signs 8 0x31a661a5a174a354715454615470541064a861a840a7a186a086))).map Grid.toRows)
private def box1373_7_gram10_run16 : Option (Grid 12) := box1373_7_gram10_run16Rows.map Grid.ofRows
private theorem box1373_7_gram10_run16_eq : (box1373_7_gram10_run8.bind (run row1373Orientation.signs 8 0x31a661a5a174a354715454615470541064a861a840a7a186a086)) = box1373_7_gram10_run16 := by decide +kernel

private def box1373_7_gram10_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_7_gram10_run16.bind (run row1373Orientation.signs 5 0x31a661a5a174a3547154))).map Grid.toRows)
private def box1373_7_gram10_run24 : Option (Grid 12) := box1373_7_gram10_run24Rows.map Grid.ofRows
private theorem box1373_7_gram10_run24_eq : (box1373_7_gram10_run16.bind (run row1373Orientation.signs 5 0x31a661a5a174a3547154)) = box1373_7_gram10_run24 := by decide +kernel

private theorem box1373_7_gram10_run : box1373_7_gram9_left.bind (run row1373Orientation.signs 29 0x31a661a5a174a354715454615470541064a861a840a7a186a0868075a065a17471838673a0637063612076a8a4878175a3657184875376536053) = box1373_7_gram10_run24 :=
  run_from_eq row1373Orientation.signs 8 21 0x31a661a5a174a354715454615470541064a861a840a7a186a0868075a065a17471838673a0637063612076a8a4878175a3657184875376536053 box1373_7_gram10_run0_eq (run_from_eq row1373Orientation.signs 8 13 0x31a661a5a174a354715454615470541064a861a840a7a186a0868075a065a17471838673a06370636120 box1373_7_gram10_run8_eq (run_from_eq row1373Orientation.signs 8 5 0x31a661a5a174a354715454615470541064a861a840a7a186a086 box1373_7_gram10_run16_eq (box1373_7_gram10_run24_eq)))

def box1373_7_gram10 : Tree 12 := .close 29 0x31a661a5a174a354715454615470541064a861a840a7a186a0868075a065a17471838673a0637063612076a8a4878175a3657184875376536053
private theorem box1373_7_gram10_checked : box1373_7_gram10.checkToFrom row1373Orientation.signs (fun _ => false) box1373_7_gram9_left = true :=
  Tree.checkToFrom_close_eq box1373_7_gram10_run (by decide +kernel)

private def box1373_7_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_7_gram9_right.bind (run row1373Orientation.signs 2 0xa4878753))).map Grid.toRows)
private def box1373_7_gram11_run0 : Option (Grid 12) := box1373_7_gram11_run0Rows.map Grid.ofRows
private theorem box1373_7_gram11_run0_eq : (box1373_7_gram9_right.bind (run row1373Orientation.signs 2 0xa4878753)) = box1373_7_gram11_run0 := by decide +kernel

private theorem box1373_7_gram11_run : box1373_7_gram9_right.bind (run row1373Orientation.signs 2 0xa4878753) = box1373_7_gram11_run0 :=
  box1373_7_gram11_run0_eq

def box1373_7_gram11 : Tree 12 := .close 2 0xa4878753
private theorem box1373_7_gram11_checked : box1373_7_gram11.checkToFrom row1373Orientation.signs (fun _ => false) box1373_7_gram9_right = true :=
  Tree.checkToFrom_close_eq box1373_7_gram11_run (by decide +kernel)

def box1373_7_gram9 : Tree 12 := .split 0 0x0 3 5 (-100036508173476) box1373_7_gram10 box1373_7_gram11
private theorem box1373_7_gram9_checked : box1373_7_gram9.checkToFrom row1373Orientation.signs (fun _ => false) box1373_7_gram8_left = true :=
  Tree.checkToFrom_split_eq box1373_7_gram9_run box1373_7_gram9_left_eq box1373_7_gram9_right_eq box1373_7_gram10_checked box1373_7_gram11_checked

private def box1373_7_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_7_gram8_right.bind (run row1373Orientation.signs 8 0x54a0a4705470a540541040a7a08680a5a074406380436043645140515470))).map Grid.toRows)
private def box1373_7_gram12_run0 : Option (Grid 12) := box1373_7_gram12_run0Rows.map Grid.ofRows
private theorem box1373_7_gram12_run0_eq : (box1373_7_gram8_right.bind (run row1373Orientation.signs 8 0x54a0a4705470a540541040a7a08680a5a074406380436043645140515470)) = box1373_7_gram12_run0 := by decide +kernel

private def box1373_7_gram12_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_7_gram12_run0.bind (run row1373Orientation.signs 7 0x54a0a4705470a540541040a7a086))).map Grid.toRows)
private def box1373_7_gram12_run8 : Option (Grid 12) := box1373_7_gram12_run8Rows.map Grid.ofRows
private theorem box1373_7_gram12_run8_eq : (box1373_7_gram12_run0.bind (run row1373Orientation.signs 7 0x54a0a4705470a540541040a7a086)) = box1373_7_gram12_run8 := by decide +kernel

private theorem box1373_7_gram12_run : box1373_7_gram8_right.bind (run row1373Orientation.signs 15 0x54a0a4705470a540541040a7a08680a5a074406380436043645140515470) = box1373_7_gram12_run8 :=
  run_from_eq row1373Orientation.signs 8 7 0x54a0a4705470a540541040a7a08680a5a074406380436043645140515470 box1373_7_gram12_run0_eq (box1373_7_gram12_run8_eq)

def box1373_7_gram12 : Tree 12 := .close 15 0x54a0a4705470a540541040a7a08680a5a074406380436043645140515470
private theorem box1373_7_gram12_checked : box1373_7_gram12.checkToFrom row1373Orientation.signs (fun _ => false) box1373_7_gram8_right = true :=
  Tree.checkToFrom_close_eq box1373_7_gram12_run (by decide +kernel)

def box1373_7_gram8 : Tree 12 := .split 25 0x406364516480612060a780a5a0515470a084406364a7a186a06364816430612076a861a8a487a365a1948753a45361536053 0 5 (90177863805016) box1373_7_gram9 box1373_7_gram12
private theorem box1373_7_gram8_checked : box1373_7_gram8.checkToFrom row1373Orientation.signs (fun _ => false) box1373_7_gram7_left = true :=
  Tree.checkToFrom_split_eq box1373_7_gram8_run box1373_7_gram8_left_eq box1373_7_gram8_right_eq box1373_7_gram9_checked box1373_7_gram12_checked

private def box1373_7_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_7_gram7_right.bind (run row1373Orientation.signs 2 0x80748753))).map Grid.toRows)
private def box1373_7_gram13_run0 : Option (Grid 12) := box1373_7_gram13_run0Rows.map Grid.ofRows
private theorem box1373_7_gram13_run0_eq : (box1373_7_gram7_right.bind (run row1373Orientation.signs 2 0x80748753)) = box1373_7_gram13_run0 := by decide +kernel

private theorem box1373_7_gram13_run : box1373_7_gram7_right.bind (run row1373Orientation.signs 2 0x80748753) = box1373_7_gram13_run0 :=
  box1373_7_gram13_run0_eq

def box1373_7_gram13 : Tree 12 := .close 2 0x80748753
private theorem box1373_7_gram13_checked : box1373_7_gram13.checkToFrom row1373Orientation.signs (fun _ => false) box1373_7_gram7_right = true :=
  Tree.checkToFrom_close_eq box1373_7_gram13_run (by decide +kernel)

def box1373_7_gram7 : Tree 12 := .split 0 0x0 3 5 (-79826282685792) box1373_7_gram8 box1373_7_gram13
private theorem box1373_7_gram7_checked : box1373_7_gram7.checkToFrom row1373Orientation.signs (fun _ => false) box1373_7_gram5_right = true :=
  Tree.checkToFrom_split_eq box1373_7_gram7_run box1373_7_gram7_left_eq box1373_7_gram7_right_eq box1373_7_gram8_checked box1373_7_gram13_checked

def box1373_7_gram5 : Tree 12 := .split 17 0xa084a072a28182a5a194a453a281a194538454738753a453a385a375538454835473 0 5 (67167443027604) box1373_7_gram6 box1373_7_gram7
private theorem box1373_7_gram5_checked : box1373_7_gram5.checkToFrom row1373Orientation.signs (fun _ => false) box1373_7_gram1_right = true :=
  Tree.checkToFrom_split_eq box1373_7_gram5_run box1373_7_gram5_left_eq box1373_7_gram5_right_eq box1373_7_gram6_checked box1373_7_gram7_checked

def box1373_7_gram1 : Tree 12 := .split 1 0x2150 3 5 (-120246733661160) box1373_7_gram2 box1373_7_gram5
private theorem box1373_7_gram1_checked : box1373_7_gram1.checkToFrom row1373Orientation.signs (fun _ => false) box1373_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box1373_7_gram1_run box1373_7_gram1_left_eq box1373_7_gram1_right_eq box1373_7_gram2_checked box1373_7_gram5_checked

private def box1373_7_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_7_gram0_right.bind (run row1373Orientation.signs 8 0xa08680a5a074a06360434051648064a950a8a48780a5a0846084605280514051504154708750))).map Grid.toRows)
private def box1373_7_gram14_run0 : Option (Grid 12) := box1373_7_gram14_run0Rows.map Grid.ofRows
private theorem box1373_7_gram14_run0_eq : (box1373_7_gram0_right.bind (run row1373Orientation.signs 8 0xa08680a5a074a06360434051648064a950a8a48780a5a0846084605280514051504154708750)) = box1373_7_gram14_run0 := by decide +kernel

private def box1373_7_gram14_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_7_gram14_run0.bind (run row1373Orientation.signs 8 0xa08680a5a074a06360434051648064a950a8a48780a5))).map Grid.toRows)
private def box1373_7_gram14_run8 : Option (Grid 12) := box1373_7_gram14_run8Rows.map Grid.ofRows
private theorem box1373_7_gram14_run8_eq : (box1373_7_gram14_run0.bind (run row1373Orientation.signs 8 0xa08680a5a074a06360434051648064a950a8a48780a5)) = box1373_7_gram14_run8 := by decide +kernel

private def box1373_7_gram14_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_7_gram14_run8.bind (run row1373Orientation.signs 3 0xa08680a5a074))).map Grid.toRows)
private def box1373_7_gram14_run16 : Option (Grid 12) := box1373_7_gram14_run16Rows.map Grid.ofRows
private theorem box1373_7_gram14_run16_eq : (box1373_7_gram14_run8.bind (run row1373Orientation.signs 3 0xa08680a5a074)) = box1373_7_gram14_run16 := by decide +kernel

private theorem box1373_7_gram14_run : box1373_7_gram0_right.bind (run row1373Orientation.signs 19 0xa08680a5a074a06360434051648064a950a8a48780a5a0846084605280514051504154708750) = box1373_7_gram14_run16 :=
  run_from_eq row1373Orientation.signs 8 11 0xa08680a5a074a06360434051648064a950a8a48780a5a0846084605280514051504154708750 box1373_7_gram14_run0_eq (run_from_eq row1373Orientation.signs 8 3 0xa08680a5a074a06360434051648064a950a8a48780a5 box1373_7_gram14_run8_eq (box1373_7_gram14_run16_eq))

def box1373_7_gram14 : Tree 12 := .close 19 0xa08680a5a074a06360434051648064a950a8a48780a5a0846084605280514051504154708750
private theorem box1373_7_gram14_checked : box1373_7_gram14.checkToFrom row1373Orientation.signs (fun _ => false) box1373_7_gram0_right = true :=
  Tree.checkToFrom_close_eq box1373_7_gram14_run (by decide +kernel)

def box1373_7_gram0 : Tree 12 := .split 42 0xa195a865a26582659184843180314031643064a996a895a865a896a5a8653184a49391439381843165a8958696a5a865a365538431849143a0729381843165a89586a86531849143658293814081843140313180 0 5 (113188284582429) box1373_7_gram1 box1373_7_gram14
private theorem box1373_7_gram0_checked : box1373_7_gram0.checkToFrom row1373Orientation.signs (fun _ => false) box1373_7_start = true :=
  Tree.checkToFrom_split_eq box1373_7_gram0_run box1373_7_gram0_left_eq box1373_7_gram0_right_eq box1373_7_gram1_checked box1373_7_gram14_checked

def box1373_7 : CoherenceTree 12 := .box box1373_7_gram0

theorem box1373_7_checked : box1373_7.withAngles row1373Pattern row1373Orientation.signs row1373Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row1373Pattern) (s := row1373Orientation.signs) (cuts := row1373Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box1373_7_gram0)
    box1373_7_start_eq box1373_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
