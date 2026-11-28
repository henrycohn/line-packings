module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box08.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box08.Bounds

/-! # Gram checks for row 17503 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_8_gram273_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram272_left.bind (run row17503Orientation.signs 1 0xa285))).map Grid.toRows)
private def box17503_8_gram273_run0 : Option (Grid 11) := box17503_8_gram273_run0Rows.map Grid.ofRows
private theorem box17503_8_gram273_run0_eq : (box17503_8_gram272_left.bind (run row17503Orientation.signs 1 0xa285)) = box17503_8_gram273_run0 := by decide +kernel

private theorem box17503_8_gram273_run : box17503_8_gram272_left.bind (run row17503Orientation.signs 1 0xa285) = box17503_8_gram273_run0 :=
  box17503_8_gram273_run0_eq

private def box17503_8_gram273_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram273_run0 0 0 1 8 (173611780115567) false).map Grid.toRows)
private def box17503_8_gram273_left : Option (Grid 11) := box17503_8_gram273_leftRows.map Grid.ofRows
private theorem box17503_8_gram273_left_eq : splitChild? row17503Orientation.signs box17503_8_gram273_run0 0 0 1 8 (173611780115567) false = box17503_8_gram273_left := by decide +kernel

private def box17503_8_gram273_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram273_run0 0 0 1 8 (173611780115567) true).map Grid.toRows)
private def box17503_8_gram273_right : Option (Grid 11) := box17503_8_gram273_rightRows.map Grid.ofRows
private theorem box17503_8_gram273_right_eq : splitChild? row17503Orientation.signs box17503_8_gram273_run0 0 0 1 8 (173611780115567) true = box17503_8_gram273_right := by decide +kernel

private def box17503_8_gram274_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram273_left.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_8_gram274_run0 : Option (Grid 11) := box17503_8_gram274_run0Rows.map Grid.ofRows
private theorem box17503_8_gram274_run0_eq : (box17503_8_gram273_left.bind (run row17503Orientation.signs 1 0x8031)) = box17503_8_gram274_run0 := by decide +kernel

private theorem box17503_8_gram274_run : box17503_8_gram273_left.bind (run row17503Orientation.signs 1 0x8031) = box17503_8_gram274_run0 :=
  box17503_8_gram274_run0_eq

private def box17503_8_gram274_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram274_run0 0 0 1 10 (84480884863232) false).map Grid.toRows)
private def box17503_8_gram274_left : Option (Grid 11) := box17503_8_gram274_leftRows.map Grid.ofRows
private theorem box17503_8_gram274_left_eq : splitChild? row17503Orientation.signs box17503_8_gram274_run0 0 0 1 10 (84480884863232) false = box17503_8_gram274_left := by decide +kernel

private def box17503_8_gram274_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram274_run0 0 0 1 10 (84480884863232) true).map Grid.toRows)
private def box17503_8_gram274_right : Option (Grid 11) := box17503_8_gram274_rightRows.map Grid.ofRows
private theorem box17503_8_gram274_right_eq : splitChild? row17503Orientation.signs box17503_8_gram274_run0 0 0 1 10 (84480884863232) true = box17503_8_gram274_right := by decide +kernel

private theorem box17503_8_gram275_run : box17503_8_gram274_left.bind (run row17503Orientation.signs 0 0x0) = box17503_8_gram274_left :=
  run_from_zero row17503Orientation.signs 0 box17503_8_gram274_left

private def box17503_8_gram275_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram274_left 0 0 8 10 (-134972278045934) false).map Grid.toRows)
private def box17503_8_gram275_left : Option (Grid 11) := box17503_8_gram275_leftRows.map Grid.ofRows
private theorem box17503_8_gram275_left_eq : splitChild? row17503Orientation.signs box17503_8_gram274_left 0 0 8 10 (-134972278045934) false = box17503_8_gram275_left := by decide +kernel

private def box17503_8_gram275_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram274_left 0 0 8 10 (-134972278045934) true).map Grid.toRows)
private def box17503_8_gram275_right : Option (Grid 11) := box17503_8_gram275_rightRows.map Grid.ofRows
private theorem box17503_8_gram275_right_eq : splitChild? row17503Orientation.signs box17503_8_gram274_left 0 0 8 10 (-134972278045934) true = box17503_8_gram275_right := by decide +kernel

private def box17503_8_gram276_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram275_left.bind (run row17503Orientation.signs 8 0xa041403190839381438191a882a5a28584a1))).map Grid.toRows)
private def box17503_8_gram276_run0 : Option (Grid 11) := box17503_8_gram276_run0Rows.map Grid.ofRows
private theorem box17503_8_gram276_run0_eq : (box17503_8_gram275_left.bind (run row17503Orientation.signs 8 0xa041403190839381438191a882a5a28584a1)) = box17503_8_gram276_run0 := by decide +kernel

private def box17503_8_gram276_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram276_run0.bind (run row17503Orientation.signs 1 0xa041))).map Grid.toRows)
private def box17503_8_gram276_run8 : Option (Grid 11) := box17503_8_gram276_run8Rows.map Grid.ofRows
private theorem box17503_8_gram276_run8_eq : (box17503_8_gram276_run0.bind (run row17503Orientation.signs 1 0xa041)) = box17503_8_gram276_run8 := by decide +kernel

private theorem box17503_8_gram276_run : box17503_8_gram275_left.bind (run row17503Orientation.signs 9 0xa041403190839381438191a882a5a28584a1) = box17503_8_gram276_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0xa041403190839381438191a882a5a28584a1 box17503_8_gram276_run0_eq (box17503_8_gram276_run8_eq)

private def box17503_8_gram276_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram276_run8 0 0 1 8 (161374410411196) false).map Grid.toRows)
private def box17503_8_gram276_left : Option (Grid 11) := box17503_8_gram276_leftRows.map Grid.ofRows
private theorem box17503_8_gram276_left_eq : splitChild? row17503Orientation.signs box17503_8_gram276_run8 0 0 1 8 (161374410411196) false = box17503_8_gram276_left := by decide +kernel

private def box17503_8_gram276_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram276_run8 0 0 1 8 (161374410411196) true).map Grid.toRows)
private def box17503_8_gram276_right : Option (Grid 11) := box17503_8_gram276_rightRows.map Grid.ofRows
private theorem box17503_8_gram276_right_eq : splitChild? row17503Orientation.signs box17503_8_gram276_run8 0 0 1 8 (161374410411196) true = box17503_8_gram276_right := by decide +kernel

private def box17503_8_gram277_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram276_left.bind (run row17503Orientation.signs 8 0x50a25092958292a1a271a25182312130321021a932a851a87296927672a5a2859543904397a175a154a192a1a25182a021a0a980512053a851a850a893849184908484a190a140a1a981a3814381a0818031))).map Grid.toRows)
private def box17503_8_gram277_run0 : Option (Grid 11) := box17503_8_gram277_run0Rows.map Grid.ofRows
private theorem box17503_8_gram277_run0_eq : (box17503_8_gram276_left.bind (run row17503Orientation.signs 8 0x50a25092958292a1a271a25182312130321021a932a851a87296927672a5a2859543904397a175a154a192a1a25182a021a0a980512053a851a850a893849184908484a190a140a1a981a3814381a0818031)) = box17503_8_gram277_run0 := by decide +kernel

private def box17503_8_gram277_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram277_run0.bind (run row17503Orientation.signs 8 0x50a25092958292a1a271a25182312130321021a932a851a87296927672a5a2859543904397a175a154a192a1a25182a021a0a980512053a851a850a8938491849084))).map Grid.toRows)
private def box17503_8_gram277_run8 : Option (Grid 11) := box17503_8_gram277_run8Rows.map Grid.ofRows
private theorem box17503_8_gram277_run8_eq : (box17503_8_gram277_run0.bind (run row17503Orientation.signs 8 0x50a25092958292a1a271a25182312130321021a932a851a87296927672a5a2859543904397a175a154a192a1a25182a021a0a980512053a851a850a8938491849084)) = box17503_8_gram277_run8 := by decide +kernel

private def box17503_8_gram277_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram277_run8.bind (run row17503Orientation.signs 8 0x50a25092958292a1a271a25182312130321021a932a851a87296927672a5a2859543904397a175a154a192a1a25182a021a0))).map Grid.toRows)
private def box17503_8_gram277_run16 : Option (Grid 11) := box17503_8_gram277_run16Rows.map Grid.ofRows
private theorem box17503_8_gram277_run16_eq : (box17503_8_gram277_run8.bind (run row17503Orientation.signs 8 0x50a25092958292a1a271a25182312130321021a932a851a87296927672a5a2859543904397a175a154a192a1a25182a021a0)) = box17503_8_gram277_run16 := by decide +kernel

private def box17503_8_gram277_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram277_run16.bind (run row17503Orientation.signs 8 0x50a25092958292a1a271a25182312130321021a932a851a87296927672a5a2859543))).map Grid.toRows)
private def box17503_8_gram277_run24 : Option (Grid 11) := box17503_8_gram277_run24Rows.map Grid.ofRows
private theorem box17503_8_gram277_run24_eq : (box17503_8_gram277_run16.bind (run row17503Orientation.signs 8 0x50a25092958292a1a271a25182312130321021a932a851a87296927672a5a2859543)) = box17503_8_gram277_run24 := by decide +kernel

private def box17503_8_gram277_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram277_run24.bind (run row17503Orientation.signs 8 0x50a25092958292a1a271a251823121303210))).map Grid.toRows)
private def box17503_8_gram277_run32 : Option (Grid 11) := box17503_8_gram277_run32Rows.map Grid.ofRows
private theorem box17503_8_gram277_run32_eq : (box17503_8_gram277_run24.bind (run row17503Orientation.signs 8 0x50a25092958292a1a271a251823121303210)) = box17503_8_gram277_run32 := by decide +kernel

private def box17503_8_gram277_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram277_run32.bind (run row17503Orientation.signs 1 0x50a2))).map Grid.toRows)
private def box17503_8_gram277_run40 : Option (Grid 11) := box17503_8_gram277_run40Rows.map Grid.ofRows
private theorem box17503_8_gram277_run40_eq : (box17503_8_gram277_run32.bind (run row17503Orientation.signs 1 0x50a2)) = box17503_8_gram277_run40 := by decide +kernel

private theorem box17503_8_gram277_run : box17503_8_gram276_left.bind (run row17503Orientation.signs 41 0x50a25092958292a1a271a25182312130321021a932a851a87296927672a5a2859543904397a175a154a192a1a25182a021a0a980512053a851a850a893849184908484a190a140a1a981a3814381a0818031) = box17503_8_gram277_run40 :=
  run_from_eq row17503Orientation.signs 8 33 0x50a25092958292a1a271a25182312130321021a932a851a87296927672a5a2859543904397a175a154a192a1a25182a021a0a980512053a851a850a893849184908484a190a140a1a981a3814381a0818031 box17503_8_gram277_run0_eq (run_from_eq row17503Orientation.signs 8 25 0x50a25092958292a1a271a25182312130321021a932a851a87296927672a5a2859543904397a175a154a192a1a25182a021a0a980512053a851a850a8938491849084 box17503_8_gram277_run8_eq (run_from_eq row17503Orientation.signs 8 17 0x50a25092958292a1a271a25182312130321021a932a851a87296927672a5a2859543904397a175a154a192a1a25182a021a0 box17503_8_gram277_run16_eq (run_from_eq row17503Orientation.signs 8 9 0x50a25092958292a1a271a25182312130321021a932a851a87296927672a5a2859543 box17503_8_gram277_run24_eq (run_from_eq row17503Orientation.signs 8 1 0x50a25092958292a1a271a251823121303210 box17503_8_gram277_run32_eq (box17503_8_gram277_run40_eq)))))

def box17503_8_gram277 : Tree 11 := .close 41 0x50a25092958292a1a271a25182312130321021a932a851a87296927672a5a2859543904397a175a154a192a1a25182a021a0a980512053a851a850a893849184908484a190a140a1a981a3814381a0818031
private theorem box17503_8_gram277_checked : box17503_8_gram277.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram276_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram277_run (by decide +kernel)

private def box17503_8_gram278_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram276_right.bind (run row17503Orientation.signs 8 0xa52121305120a210321021a932a8927672a1a25121a051a897a1a251a94121a0512091a851a850a8a381a0818031))).map Grid.toRows)
private def box17503_8_gram278_run0 : Option (Grid 11) := box17503_8_gram278_run0Rows.map Grid.ofRows
private theorem box17503_8_gram278_run0_eq : (box17503_8_gram276_right.bind (run row17503Orientation.signs 8 0xa52121305120a210321021a932a8927672a1a25121a051a897a1a251a94121a0512091a851a850a8a381a0818031)) = box17503_8_gram278_run0 := by decide +kernel

private def box17503_8_gram278_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram278_run0.bind (run row17503Orientation.signs 8 0xa52121305120a210321021a932a8927672a1a25121a051a897a1a251a941))).map Grid.toRows)
private def box17503_8_gram278_run8 : Option (Grid 11) := box17503_8_gram278_run8Rows.map Grid.ofRows
private theorem box17503_8_gram278_run8_eq : (box17503_8_gram278_run0.bind (run row17503Orientation.signs 8 0xa52121305120a210321021a932a8927672a1a25121a051a897a1a251a941)) = box17503_8_gram278_run8 := by decide +kernel

private def box17503_8_gram278_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram278_run8.bind (run row17503Orientation.signs 7 0xa52121305120a210321021a932a8))).map Grid.toRows)
private def box17503_8_gram278_run16 : Option (Grid 11) := box17503_8_gram278_run16Rows.map Grid.ofRows
private theorem box17503_8_gram278_run16_eq : (box17503_8_gram278_run8.bind (run row17503Orientation.signs 7 0xa52121305120a210321021a932a8)) = box17503_8_gram278_run16 := by decide +kernel

private theorem box17503_8_gram278_run : box17503_8_gram276_right.bind (run row17503Orientation.signs 23 0xa52121305120a210321021a932a8927672a1a25121a051a897a1a251a94121a0512091a851a850a8a381a0818031) = box17503_8_gram278_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0xa52121305120a210321021a932a8927672a1a25121a051a897a1a251a94121a0512091a851a850a8a381a0818031 box17503_8_gram278_run0_eq (run_from_eq row17503Orientation.signs 8 7 0xa52121305120a210321021a932a8927672a1a25121a051a897a1a251a941 box17503_8_gram278_run8_eq (box17503_8_gram278_run16_eq))

def box17503_8_gram278 : Tree 11 := .close 23 0xa52121305120a210321021a932a8927672a1a25121a051a897a1a251a94121a0512091a851a850a8a381a0818031
private theorem box17503_8_gram278_checked : box17503_8_gram278.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram276_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram278_run (by decide +kernel)

def box17503_8_gram276 : Tree 11 := .split 9 0xa041403190839381438191a882a5a28584a1 1 8 (161374410411196) box17503_8_gram277 box17503_8_gram278
private theorem box17503_8_gram276_checked : box17503_8_gram276.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram275_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram276_run box17503_8_gram276_left_eq box17503_8_gram276_right_eq box17503_8_gram277_checked box17503_8_gram278_checked

private def box17503_8_gram279_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram275_right.bind (run row17503Orientation.signs 3 0xa03153a8a381))).map Grid.toRows)
private def box17503_8_gram279_run0 : Option (Grid 11) := box17503_8_gram279_run0Rows.map Grid.ofRows
private theorem box17503_8_gram279_run0_eq : (box17503_8_gram275_right.bind (run row17503Orientation.signs 3 0xa03153a8a381)) = box17503_8_gram279_run0 := by decide +kernel

private theorem box17503_8_gram279_run : box17503_8_gram275_right.bind (run row17503Orientation.signs 3 0xa03153a8a381) = box17503_8_gram279_run0 :=
  box17503_8_gram279_run0_eq

private def box17503_8_gram279_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram279_run0 0 0 1 8 (161374410411196) false).map Grid.toRows)
private def box17503_8_gram279_left : Option (Grid 11) := box17503_8_gram279_leftRows.map Grid.ofRows
private theorem box17503_8_gram279_left_eq : splitChild? row17503Orientation.signs box17503_8_gram279_run0 0 0 1 8 (161374410411196) false = box17503_8_gram279_left := by decide +kernel

private def box17503_8_gram279_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram279_run0 0 0 1 8 (161374410411196) true).map Grid.toRows)
private def box17503_8_gram279_right : Option (Grid 11) := box17503_8_gram279_rightRows.map Grid.ofRows
private theorem box17503_8_gram279_right_eq : splitChild? row17503Orientation.signs box17503_8_gram279_run0 0 0 1 8 (161374410411196) true = box17503_8_gram279_right := by decide +kernel

private def box17503_8_gram280_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram279_left.bind (run row17503Orientation.signs 8 0xa21021a9927697a172a1a981a251215051a850a89184518384a1a0818031))).map Grid.toRows)
private def box17503_8_gram280_run0 : Option (Grid 11) := box17503_8_gram280_run0Rows.map Grid.ofRows
private theorem box17503_8_gram280_run0_eq : (box17503_8_gram279_left.bind (run row17503Orientation.signs 8 0xa21021a9927697a172a1a981a251215051a850a89184518384a1a0818031)) = box17503_8_gram280_run0 := by decide +kernel

private def box17503_8_gram280_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram280_run0.bind (run row17503Orientation.signs 7 0xa21021a9927697a172a1a981a251))).map Grid.toRows)
private def box17503_8_gram280_run8 : Option (Grid 11) := box17503_8_gram280_run8Rows.map Grid.ofRows
private theorem box17503_8_gram280_run8_eq : (box17503_8_gram280_run0.bind (run row17503Orientation.signs 7 0xa21021a9927697a172a1a981a251)) = box17503_8_gram280_run8 := by decide +kernel

private theorem box17503_8_gram280_run : box17503_8_gram279_left.bind (run row17503Orientation.signs 15 0xa21021a9927697a172a1a981a251215051a850a89184518384a1a0818031) = box17503_8_gram280_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0xa21021a9927697a172a1a981a251215051a850a89184518384a1a0818031 box17503_8_gram280_run0_eq (box17503_8_gram280_run8_eq)

def box17503_8_gram280 : Tree 11 := .close 15 0xa21021a9927697a172a1a981a251215051a850a89184518384a1a0818031
private theorem box17503_8_gram280_checked : box17503_8_gram280.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram279_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram280_run (by decide +kernel)

private def box17503_8_gram281_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram279_right.bind (run row17503Orientation.signs 8 0x9052953292a1502121a0321021a99276954397a154a172a1a251a98051a8908490a193814381904121a0512053a850a8918484a140a1a981a381a0818031))).map Grid.toRows)
private def box17503_8_gram281_run0 : Option (Grid 11) := box17503_8_gram281_run0Rows.map Grid.ofRows
private theorem box17503_8_gram281_run0_eq : (box17503_8_gram279_right.bind (run row17503Orientation.signs 8 0x9052953292a1502121a0321021a99276954397a154a172a1a251a98051a8908490a193814381904121a0512053a850a8918484a140a1a981a381a0818031)) = box17503_8_gram281_run0 := by decide +kernel

private def box17503_8_gram281_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram281_run0.bind (run row17503Orientation.signs 8 0x9052953292a1502121a0321021a99276954397a154a172a1a251a98051a8908490a193814381904121a0512053a8))).map Grid.toRows)
private def box17503_8_gram281_run8 : Option (Grid 11) := box17503_8_gram281_run8Rows.map Grid.ofRows
private theorem box17503_8_gram281_run8_eq : (box17503_8_gram281_run0.bind (run row17503Orientation.signs 8 0x9052953292a1502121a0321021a99276954397a154a172a1a251a98051a8908490a193814381904121a0512053a8)) = box17503_8_gram281_run8 := by decide +kernel

private def box17503_8_gram281_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram281_run8.bind (run row17503Orientation.signs 8 0x9052953292a1502121a0321021a99276954397a154a172a1a251a98051a8))).map Grid.toRows)
private def box17503_8_gram281_run16 : Option (Grid 11) := box17503_8_gram281_run16Rows.map Grid.ofRows
private theorem box17503_8_gram281_run16_eq : (box17503_8_gram281_run8.bind (run row17503Orientation.signs 8 0x9052953292a1502121a0321021a99276954397a154a172a1a251a98051a8)) = box17503_8_gram281_run16 := by decide +kernel

private def box17503_8_gram281_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram281_run16.bind (run row17503Orientation.signs 7 0x9052953292a1502121a0321021a9))).map Grid.toRows)
private def box17503_8_gram281_run24 : Option (Grid 11) := box17503_8_gram281_run24Rows.map Grid.ofRows
private theorem box17503_8_gram281_run24_eq : (box17503_8_gram281_run16.bind (run row17503Orientation.signs 7 0x9052953292a1502121a0321021a9)) = box17503_8_gram281_run24 := by decide +kernel

private theorem box17503_8_gram281_run : box17503_8_gram279_right.bind (run row17503Orientation.signs 31 0x9052953292a1502121a0321021a99276954397a154a172a1a251a98051a8908490a193814381904121a0512053a850a8918484a140a1a981a381a0818031) = box17503_8_gram281_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x9052953292a1502121a0321021a99276954397a154a172a1a251a98051a8908490a193814381904121a0512053a850a8918484a140a1a981a381a0818031 box17503_8_gram281_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x9052953292a1502121a0321021a99276954397a154a172a1a251a98051a8908490a193814381904121a0512053a8 box17503_8_gram281_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x9052953292a1502121a0321021a99276954397a154a172a1a251a98051a8 box17503_8_gram281_run16_eq (box17503_8_gram281_run24_eq)))

def box17503_8_gram281 : Tree 11 := .close 31 0x9052953292a1502121a0321021a99276954397a154a172a1a251a98051a8908490a193814381904121a0512053a850a8918484a140a1a981a381a0818031
private theorem box17503_8_gram281_checked : box17503_8_gram281.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram279_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram281_run (by decide +kernel)

def box17503_8_gram279 : Tree 11 := .split 3 0xa03153a8a381 1 8 (161374410411196) box17503_8_gram280 box17503_8_gram281
private theorem box17503_8_gram279_checked : box17503_8_gram279.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram275_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram279_run box17503_8_gram279_left_eq box17503_8_gram279_right_eq box17503_8_gram280_checked box17503_8_gram281_checked

def box17503_8_gram275 : Tree 11 := .split 0 0x0 8 10 (-134972278045934) box17503_8_gram276 box17503_8_gram279
private theorem box17503_8_gram275_checked : box17503_8_gram275.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram274_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram275_run box17503_8_gram275_left_eq box17503_8_gram275_right_eq box17503_8_gram276_checked box17503_8_gram279_checked

private def box17503_8_gram282_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram274_right.bind (run row17503Orientation.signs 2 0x91a451a4))).map Grid.toRows)
private def box17503_8_gram282_run0 : Option (Grid 11) := box17503_8_gram282_run0Rows.map Grid.ofRows
private theorem box17503_8_gram282_run0_eq : (box17503_8_gram274_right.bind (run row17503Orientation.signs 2 0x91a451a4)) = box17503_8_gram282_run0 := by decide +kernel

private theorem box17503_8_gram282_run : box17503_8_gram274_right.bind (run row17503Orientation.signs 2 0x91a451a4) = box17503_8_gram282_run0 :=
  box17503_8_gram282_run0_eq

private def box17503_8_gram282_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram282_run0 0 0 8 10 (-134972278045934) false).map Grid.toRows)
private def box17503_8_gram282_left : Option (Grid 11) := box17503_8_gram282_leftRows.map Grid.ofRows
private theorem box17503_8_gram282_left_eq : splitChild? row17503Orientation.signs box17503_8_gram282_run0 0 0 8 10 (-134972278045934) false = box17503_8_gram282_left := by decide +kernel

private def box17503_8_gram282_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram282_run0 0 0 8 10 (-134972278045934) true).map Grid.toRows)
private def box17503_8_gram282_right : Option (Grid 11) := box17503_8_gram282_rightRows.map Grid.ofRows
private theorem box17503_8_gram282_right_eq : splitChild? row17503Orientation.signs box17503_8_gram282_run0 0 0 8 10 (-134972278045934) true = box17503_8_gram282_right := by decide +kernel

private def box17503_8_gram283_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram282_left.bind (run row17503Orientation.signs 5 0xa94191a882a5a28584a1))).map Grid.toRows)
private def box17503_8_gram283_run0 : Option (Grid 11) := box17503_8_gram283_run0Rows.map Grid.ofRows
private theorem box17503_8_gram283_run0_eq : (box17503_8_gram282_left.bind (run row17503Orientation.signs 5 0xa94191a882a5a28584a1)) = box17503_8_gram283_run0 := by decide +kernel

private theorem box17503_8_gram283_run : box17503_8_gram282_left.bind (run row17503Orientation.signs 5 0xa94191a882a5a28584a1) = box17503_8_gram283_run0 :=
  box17503_8_gram283_run0_eq

private def box17503_8_gram283_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram283_run0 0 0 1 8 (161374410411196) false).map Grid.toRows)
private def box17503_8_gram283_left : Option (Grid 11) := box17503_8_gram283_leftRows.map Grid.ofRows
private theorem box17503_8_gram283_left_eq : splitChild? row17503Orientation.signs box17503_8_gram283_run0 0 0 1 8 (161374410411196) false = box17503_8_gram283_left := by decide +kernel

private def box17503_8_gram283_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram283_run0 0 0 1 8 (161374410411196) true).map Grid.toRows)
private def box17503_8_gram283_right : Option (Grid 11) := box17503_8_gram283_rightRows.map Grid.ofRows
private theorem box17503_8_gram283_right_eq : splitChild? row17503Orientation.signs box17503_8_gram283_run0 0 0 1 8 (161374410411196) true = box17503_8_gram283_right := by decide +kernel

private def box17503_8_gram284_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram283_left.bind (run row17503Orientation.signs 8 0x21a7219772969276a285976292a1a251725182312130321032a87296a28597a175a192a1a25182a021a051a85198954354a14381a081512053a851a850a8a08384a1a3819381a0818031))).map Grid.toRows)
private def box17503_8_gram284_run0 : Option (Grid 11) := box17503_8_gram284_run0Rows.map Grid.ofRows
private theorem box17503_8_gram284_run0_eq : (box17503_8_gram283_left.bind (run row17503Orientation.signs 8 0x21a7219772969276a285976292a1a251725182312130321032a87296a28597a175a192a1a25182a021a051a85198954354a14381a081512053a851a850a8a08384a1a3819381a0818031)) = box17503_8_gram284_run0 := by decide +kernel

private def box17503_8_gram284_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram284_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276a285976292a1a251725182312130321032a87296a28597a175a192a1a25182a021a051a85198954354a14381a081512053a8))).map Grid.toRows)
private def box17503_8_gram284_run8 : Option (Grid 11) := box17503_8_gram284_run8Rows.map Grid.ofRows
private theorem box17503_8_gram284_run8_eq : (box17503_8_gram284_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276a285976292a1a251725182312130321032a87296a28597a175a192a1a25182a021a051a85198954354a14381a081512053a8)) = box17503_8_gram284_run8 := by decide +kernel

private def box17503_8_gram284_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram284_run8.bind (run row17503Orientation.signs 8 0x21a7219772969276a285976292a1a251725182312130321032a87296a28597a175a192a1a25182a021a0))).map Grid.toRows)
private def box17503_8_gram284_run16 : Option (Grid 11) := box17503_8_gram284_run16Rows.map Grid.ofRows
private theorem box17503_8_gram284_run16_eq : (box17503_8_gram284_run8.bind (run row17503Orientation.signs 8 0x21a7219772969276a285976292a1a251725182312130321032a87296a28597a175a192a1a25182a021a0)) = box17503_8_gram284_run16 := by decide +kernel

private def box17503_8_gram284_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram284_run16.bind (run row17503Orientation.signs 8 0x21a7219772969276a285976292a1a251725182312130321032a8))).map Grid.toRows)
private def box17503_8_gram284_run24 : Option (Grid 11) := box17503_8_gram284_run24Rows.map Grid.ofRows
private theorem box17503_8_gram284_run24_eq : (box17503_8_gram284_run16.bind (run row17503Orientation.signs 8 0x21a7219772969276a285976292a1a251725182312130321032a8)) = box17503_8_gram284_run24 := by decide +kernel

private def box17503_8_gram284_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram284_run24.bind (run row17503Orientation.signs 5 0x21a7219772969276a285))).map Grid.toRows)
private def box17503_8_gram284_run32 : Option (Grid 11) := box17503_8_gram284_run32Rows.map Grid.ofRows
private theorem box17503_8_gram284_run32_eq : (box17503_8_gram284_run24.bind (run row17503Orientation.signs 5 0x21a7219772969276a285)) = box17503_8_gram284_run32 := by decide +kernel

private theorem box17503_8_gram284_run : box17503_8_gram283_left.bind (run row17503Orientation.signs 37 0x21a7219772969276a285976292a1a251725182312130321032a87296a28597a175a192a1a25182a021a051a85198954354a14381a081512053a851a850a8a08384a1a3819381a0818031) = box17503_8_gram284_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0x21a7219772969276a285976292a1a251725182312130321032a87296a28597a175a192a1a25182a021a051a85198954354a14381a081512053a851a850a8a08384a1a3819381a0818031 box17503_8_gram284_run0_eq (run_from_eq row17503Orientation.signs 8 21 0x21a7219772969276a285976292a1a251725182312130321032a87296a28597a175a192a1a25182a021a051a85198954354a14381a081512053a8 box17503_8_gram284_run8_eq (run_from_eq row17503Orientation.signs 8 13 0x21a7219772969276a285976292a1a251725182312130321032a87296a28597a175a192a1a25182a021a0 box17503_8_gram284_run16_eq (run_from_eq row17503Orientation.signs 8 5 0x21a7219772969276a285976292a1a251725182312130321032a8 box17503_8_gram284_run24_eq (box17503_8_gram284_run32_eq))))

def box17503_8_gram284 : Tree 11 := .close 37 0x21a7219772969276a285976292a1a251725182312130321032a87296a28597a175a192a1a25182a021a051a85198954354a14381a081512053a851a850a8a08384a1a3819381a0818031
private theorem box17503_8_gram284_checked : box17503_8_gram284.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram283_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram284_run (by decide +kernel)

private def box17503_8_gram285_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram283_right.bind (run row17503Orientation.signs 8 0x321021a932a821a77296927682a5a285824392a172a1a271321072964276a28592a172a1823121a07296a28592438243428032104276425342a1a2517251425121a0321051987296954375a154a192a1a25121a05198954354a1a2515198954354a121a05198954354a1a25121a053a8519864a7954374a154a1a341a0414031519871a4954397a174a154a193814381a94153a891a851a8748387a184a1a3814381a08184318031))).map Grid.toRows)
private def box17503_8_gram285_run0 : Option (Grid 11) := box17503_8_gram285_run0Rows.map Grid.ofRows
private theorem box17503_8_gram285_run0_eq : (box17503_8_gram283_right.bind (run row17503Orientation.signs 8 0x321021a932a821a77296927682a5a285824392a172a1a271321072964276a28592a172a1823121a07296a28592438243428032104276425342a1a2517251425121a0321051987296954375a154a192a1a25121a05198954354a1a2515198954354a121a05198954354a1a25121a053a8519864a7954374a154a1a341a0414031519871a4954397a174a154a193814381a94153a891a851a8748387a184a1a3814381a08184318031)) = box17503_8_gram285_run0 := by decide +kernel

private def box17503_8_gram285_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram285_run0.bind (run row17503Orientation.signs 8 0x321021a932a821a77296927682a5a285824392a172a1a271321072964276a28592a172a1823121a07296a28592438243428032104276425342a1a2517251425121a0321051987296954375a154a192a1a25121a05198954354a1a2515198954354a121a05198954354a1a25121a053a8519864a7954374a154a1a341a0414031519871a4954397a174a154a193814381a94153a891a851a8))).map Grid.toRows)
private def box17503_8_gram285_run8 : Option (Grid 11) := box17503_8_gram285_run8Rows.map Grid.ofRows
private theorem box17503_8_gram285_run8_eq : (box17503_8_gram285_run0.bind (run row17503Orientation.signs 8 0x321021a932a821a77296927682a5a285824392a172a1a271321072964276a28592a172a1823121a07296a28592438243428032104276425342a1a2517251425121a0321051987296954375a154a192a1a25121a05198954354a1a2515198954354a121a05198954354a1a25121a053a8519864a7954374a154a1a341a0414031519871a4954397a174a154a193814381a94153a891a851a8)) = box17503_8_gram285_run8 := by decide +kernel

private def box17503_8_gram285_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram285_run8.bind (run row17503Orientation.signs 8 0x321021a932a821a77296927682a5a285824392a172a1a271321072964276a28592a172a1823121a07296a28592438243428032104276425342a1a2517251425121a0321051987296954375a154a192a1a25121a05198954354a1a2515198954354a121a05198954354a1a25121a053a8519864a7954374a154a1a341a0414031519871a4954397a1))).map Grid.toRows)
private def box17503_8_gram285_run16 : Option (Grid 11) := box17503_8_gram285_run16Rows.map Grid.ofRows
private theorem box17503_8_gram285_run16_eq : (box17503_8_gram285_run8.bind (run row17503Orientation.signs 8 0x321021a932a821a77296927682a5a285824392a172a1a271321072964276a28592a172a1823121a07296a28592438243428032104276425342a1a2517251425121a0321051987296954375a154a192a1a25121a05198954354a1a2515198954354a121a05198954354a1a25121a053a8519864a7954374a154a1a341a0414031519871a4954397a1)) = box17503_8_gram285_run16 := by decide +kernel

private def box17503_8_gram285_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram285_run16.bind (run row17503Orientation.signs 8 0x321021a932a821a77296927682a5a285824392a172a1a271321072964276a28592a172a1823121a07296a28592438243428032104276425342a1a2517251425121a0321051987296954375a154a192a1a25121a05198954354a1a2515198954354a121a05198954354a1a25121a053a8519864a7954374a1))).map Grid.toRows)
private def box17503_8_gram285_run24 : Option (Grid 11) := box17503_8_gram285_run24Rows.map Grid.ofRows
private theorem box17503_8_gram285_run24_eq : (box17503_8_gram285_run16.bind (run row17503Orientation.signs 8 0x321021a932a821a77296927682a5a285824392a172a1a271321072964276a28592a172a1823121a07296a28592438243428032104276425342a1a2517251425121a0321051987296954375a154a192a1a25121a05198954354a1a2515198954354a121a05198954354a1a25121a053a8519864a7954374a1)) = box17503_8_gram285_run24 := by decide +kernel

private def box17503_8_gram285_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram285_run24.bind (run row17503Orientation.signs 8 0x321021a932a821a77296927682a5a285824392a172a1a271321072964276a28592a172a1823121a07296a28592438243428032104276425342a1a2517251425121a0321051987296954375a154a192a1a25121a05198954354a1a2515198954354a121a051989543))).map Grid.toRows)
private def box17503_8_gram285_run32 : Option (Grid 11) := box17503_8_gram285_run32Rows.map Grid.ofRows
private theorem box17503_8_gram285_run32_eq : (box17503_8_gram285_run24.bind (run row17503Orientation.signs 8 0x321021a932a821a77296927682a5a285824392a172a1a271321072964276a28592a172a1823121a07296a28592438243428032104276425342a1a2517251425121a0321051987296954375a154a192a1a25121a05198954354a1a2515198954354a121a051989543)) = box17503_8_gram285_run32 := by decide +kernel

private def box17503_8_gram285_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram285_run32.bind (run row17503Orientation.signs 8 0x321021a932a821a77296927682a5a285824392a172a1a271321072964276a28592a172a1823121a07296a28592438243428032104276425342a1a2517251425121a0321051987296954375a154a192a1a25121a051989543))).map Grid.toRows)
private def box17503_8_gram285_run40 : Option (Grid 11) := box17503_8_gram285_run40Rows.map Grid.ofRows
private theorem box17503_8_gram285_run40_eq : (box17503_8_gram285_run32.bind (run row17503Orientation.signs 8 0x321021a932a821a77296927682a5a285824392a172a1a271321072964276a28592a172a1823121a07296a28592438243428032104276425342a1a2517251425121a0321051987296954375a154a192a1a25121a051989543)) = box17503_8_gram285_run40 := by decide +kernel

private def box17503_8_gram285_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram285_run40.bind (run row17503Orientation.signs 8 0x321021a932a821a77296927682a5a285824392a172a1a271321072964276a28592a172a1823121a07296a28592438243428032104276425342a1a2517251425121a0321051987296))).map Grid.toRows)
private def box17503_8_gram285_run48 : Option (Grid 11) := box17503_8_gram285_run48Rows.map Grid.ofRows
private theorem box17503_8_gram285_run48_eq : (box17503_8_gram285_run40.bind (run row17503Orientation.signs 8 0x321021a932a821a77296927682a5a285824392a172a1a271321072964276a28592a172a1823121a07296a28592438243428032104276425342a1a2517251425121a0321051987296)) = box17503_8_gram285_run48 := by decide +kernel

private def box17503_8_gram285_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram285_run48.bind (run row17503Orientation.signs 8 0x321021a932a821a77296927682a5a285824392a172a1a271321072964276a28592a172a1823121a07296a285924382434280321042764253))).map Grid.toRows)
private def box17503_8_gram285_run56 : Option (Grid 11) := box17503_8_gram285_run56Rows.map Grid.ofRows
private theorem box17503_8_gram285_run56_eq : (box17503_8_gram285_run48.bind (run row17503Orientation.signs 8 0x321021a932a821a77296927682a5a285824392a172a1a271321072964276a28592a172a1823121a07296a285924382434280321042764253)) = box17503_8_gram285_run56 := by decide +kernel

private def box17503_8_gram285_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram285_run56.bind (run row17503Orientation.signs 8 0x321021a932a821a77296927682a5a285824392a172a1a271321072964276a28592a172a1823121a0))).map Grid.toRows)
private def box17503_8_gram285_run64 : Option (Grid 11) := box17503_8_gram285_run64Rows.map Grid.ofRows
private theorem box17503_8_gram285_run64_eq : (box17503_8_gram285_run56.bind (run row17503Orientation.signs 8 0x321021a932a821a77296927682a5a285824392a172a1a271321072964276a28592a172a1823121a0)) = box17503_8_gram285_run64 := by decide +kernel

private def box17503_8_gram285_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram285_run64.bind (run row17503Orientation.signs 8 0x321021a932a821a77296927682a5a285824392a172a1a271))).map Grid.toRows)
private def box17503_8_gram285_run72 : Option (Grid 11) := box17503_8_gram285_run72Rows.map Grid.ofRows
private theorem box17503_8_gram285_run72_eq : (box17503_8_gram285_run64.bind (run row17503Orientation.signs 8 0x321021a932a821a77296927682a5a285824392a172a1a271)) = box17503_8_gram285_run72 := by decide +kernel

private def box17503_8_gram285_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram285_run72.bind (run row17503Orientation.signs 4 0x321021a932a821a7))).map Grid.toRows)
private def box17503_8_gram285_run80 : Option (Grid 11) := box17503_8_gram285_run80Rows.map Grid.ofRows
private theorem box17503_8_gram285_run80_eq : (box17503_8_gram285_run72.bind (run row17503Orientation.signs 4 0x321021a932a821a7)) = box17503_8_gram285_run80 := by decide +kernel

private theorem box17503_8_gram285_run : box17503_8_gram283_right.bind (run row17503Orientation.signs 84 0x321021a932a821a77296927682a5a285824392a172a1a271321072964276a28592a172a1823121a07296a28592438243428032104276425342a1a2517251425121a0321051987296954375a154a192a1a25121a05198954354a1a2515198954354a121a05198954354a1a25121a053a8519864a7954374a154a1a341a0414031519871a4954397a174a154a193814381a94153a891a851a8748387a184a1a3814381a08184318031) = box17503_8_gram285_run80 :=
  run_from_eq row17503Orientation.signs 8 76 0x321021a932a821a77296927682a5a285824392a172a1a271321072964276a28592a172a1823121a07296a28592438243428032104276425342a1a2517251425121a0321051987296954375a154a192a1a25121a05198954354a1a2515198954354a121a05198954354a1a25121a053a8519864a7954374a154a1a341a0414031519871a4954397a174a154a193814381a94153a891a851a8748387a184a1a3814381a08184318031 box17503_8_gram285_run0_eq (run_from_eq row17503Orientation.signs 8 68 0x321021a932a821a77296927682a5a285824392a172a1a271321072964276a28592a172a1823121a07296a28592438243428032104276425342a1a2517251425121a0321051987296954375a154a192a1a25121a05198954354a1a2515198954354a121a05198954354a1a25121a053a8519864a7954374a154a1a341a0414031519871a4954397a174a154a193814381a94153a891a851a8 box17503_8_gram285_run8_eq (run_from_eq row17503Orientation.signs 8 60 0x321021a932a821a77296927682a5a285824392a172a1a271321072964276a28592a172a1823121a07296a28592438243428032104276425342a1a2517251425121a0321051987296954375a154a192a1a25121a05198954354a1a2515198954354a121a05198954354a1a25121a053a8519864a7954374a154a1a341a0414031519871a4954397a1 box17503_8_gram285_run16_eq (run_from_eq row17503Orientation.signs 8 52 0x321021a932a821a77296927682a5a285824392a172a1a271321072964276a28592a172a1823121a07296a28592438243428032104276425342a1a2517251425121a0321051987296954375a154a192a1a25121a05198954354a1a2515198954354a121a05198954354a1a25121a053a8519864a7954374a1 box17503_8_gram285_run24_eq (run_from_eq row17503Orientation.signs 8 44 0x321021a932a821a77296927682a5a285824392a172a1a271321072964276a28592a172a1823121a07296a28592438243428032104276425342a1a2517251425121a0321051987296954375a154a192a1a25121a05198954354a1a2515198954354a121a051989543 box17503_8_gram285_run32_eq (run_from_eq row17503Orientation.signs 8 36 0x321021a932a821a77296927682a5a285824392a172a1a271321072964276a28592a172a1823121a07296a28592438243428032104276425342a1a2517251425121a0321051987296954375a154a192a1a25121a051989543 box17503_8_gram285_run40_eq (run_from_eq row17503Orientation.signs 8 28 0x321021a932a821a77296927682a5a285824392a172a1a271321072964276a28592a172a1823121a07296a28592438243428032104276425342a1a2517251425121a0321051987296 box17503_8_gram285_run48_eq (run_from_eq row17503Orientation.signs 8 20 0x321021a932a821a77296927682a5a285824392a172a1a271321072964276a28592a172a1823121a07296a285924382434280321042764253 box17503_8_gram285_run56_eq (run_from_eq row17503Orientation.signs 8 12 0x321021a932a821a77296927682a5a285824392a172a1a271321072964276a28592a172a1823121a0 box17503_8_gram285_run64_eq (run_from_eq row17503Orientation.signs 8 4 0x321021a932a821a77296927682a5a285824392a172a1a271 box17503_8_gram285_run72_eq (box17503_8_gram285_run80_eq))))))))))

def box17503_8_gram285 : Tree 11 := .close 84 0x321021a932a821a77296927682a5a285824392a172a1a271321072964276a28592a172a1823121a07296a28592438243428032104276425342a1a2517251425121a0321051987296954375a154a192a1a25121a05198954354a1a2515198954354a121a05198954354a1a25121a053a8519864a7954374a154a1a341a0414031519871a4954397a174a154a193814381a94153a891a851a8748387a184a1a3814381a08184318031
private theorem box17503_8_gram285_checked : box17503_8_gram285.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram283_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram285_run (by decide +kernel)

def box17503_8_gram283 : Tree 11 := .split 5 0xa94191a882a5a28584a1 1 8 (161374410411196) box17503_8_gram284 box17503_8_gram285
private theorem box17503_8_gram283_checked : box17503_8_gram283.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram282_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram283_run box17503_8_gram283_left_eq box17503_8_gram283_right_eq box17503_8_gram284_checked box17503_8_gram285_checked

private def box17503_8_gram286_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram282_right.bind (run row17503Orientation.signs 4 0xa0414031438184a1))).map Grid.toRows)
private def box17503_8_gram286_run0 : Option (Grid 11) := box17503_8_gram286_run0Rows.map Grid.ofRows
private theorem box17503_8_gram286_run0_eq : (box17503_8_gram282_right.bind (run row17503Orientation.signs 4 0xa0414031438184a1)) = box17503_8_gram286_run0 := by decide +kernel

private theorem box17503_8_gram286_run : box17503_8_gram282_right.bind (run row17503Orientation.signs 4 0xa0414031438184a1) = box17503_8_gram286_run0 :=
  box17503_8_gram286_run0_eq

private def box17503_8_gram286_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram286_run0 0 0 1 8 (161374410411196) false).map Grid.toRows)
private def box17503_8_gram286_left : Option (Grid 11) := box17503_8_gram286_leftRows.map Grid.ofRows
private theorem box17503_8_gram286_left_eq : splitChild? row17503Orientation.signs box17503_8_gram286_run0 0 0 1 8 (161374410411196) false = box17503_8_gram286_left := by decide +kernel

private def box17503_8_gram286_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram286_run0 0 0 1 8 (161374410411196) true).map Grid.toRows)
private def box17503_8_gram286_right : Option (Grid 11) := box17503_8_gram286_rightRows.map Grid.ofRows
private theorem box17503_8_gram286_right_eq : splitChild? row17503Orientation.signs box17503_8_gram286_run0 0 0 1 8 (161374410411196) true = box17503_8_gram286_right := by decide +kernel

private def box17503_8_gram287_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram286_left.bind (run row17503Orientation.signs 8 0x927697a192a172a121a0a980a285908490a1a9814081903182a09384918484a1a0818031))).map Grid.toRows)
private def box17503_8_gram287_run0 : Option (Grid 11) := box17503_8_gram287_run0Rows.map Grid.ofRows
private theorem box17503_8_gram287_run0_eq : (box17503_8_gram286_left.bind (run row17503Orientation.signs 8 0x927697a192a172a121a0a980a285908490a1a9814081903182a09384918484a1a0818031)) = box17503_8_gram287_run0 := by decide +kernel

private def box17503_8_gram287_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram287_run0.bind (run row17503Orientation.signs 8 0x927697a192a172a121a0a980a285908490a1a981))).map Grid.toRows)
private def box17503_8_gram287_run8 : Option (Grid 11) := box17503_8_gram287_run8Rows.map Grid.ofRows
private theorem box17503_8_gram287_run8_eq : (box17503_8_gram287_run0.bind (run row17503Orientation.signs 8 0x927697a192a172a121a0a980a285908490a1a981)) = box17503_8_gram287_run8 := by decide +kernel

private def box17503_8_gram287_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram287_run8.bind (run row17503Orientation.signs 2 0x927697a1))).map Grid.toRows)
private def box17503_8_gram287_run16 : Option (Grid 11) := box17503_8_gram287_run16Rows.map Grid.ofRows
private theorem box17503_8_gram287_run16_eq : (box17503_8_gram287_run8.bind (run row17503Orientation.signs 2 0x927697a1)) = box17503_8_gram287_run16 := by decide +kernel

private theorem box17503_8_gram287_run : box17503_8_gram286_left.bind (run row17503Orientation.signs 18 0x927697a192a172a121a0a980a285908490a1a9814081903182a09384918484a1a0818031) = box17503_8_gram287_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x927697a192a172a121a0a980a285908490a1a9814081903182a09384918484a1a0818031 box17503_8_gram287_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x927697a192a172a121a0a980a285908490a1a981 box17503_8_gram287_run8_eq (box17503_8_gram287_run16_eq))

def box17503_8_gram287 : Tree 11 := .close 18 0x927697a192a172a121a0a980a285908490a1a9814081903182a09384918484a1a0818031
private theorem box17503_8_gram287_checked : box17503_8_gram287.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram286_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram287_run (by decide +kernel)

private def box17503_8_gram288_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram286_right.bind (run row17503Orientation.signs 8 0xa25121305120a210321021a932a89276a251725182a021a082a575a1a25151a897a1a94121a0512091a850a8a381a0818031))).map Grid.toRows)
private def box17503_8_gram288_run0 : Option (Grid 11) := box17503_8_gram288_run0Rows.map Grid.ofRows
private theorem box17503_8_gram288_run0_eq : (box17503_8_gram286_right.bind (run row17503Orientation.signs 8 0xa25121305120a210321021a932a89276a251725182a021a082a575a1a25151a897a1a94121a0512091a850a8a381a0818031)) = box17503_8_gram288_run0 := by decide +kernel

private def box17503_8_gram288_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram288_run0.bind (run row17503Orientation.signs 8 0xa25121305120a210321021a932a89276a251725182a021a082a575a1a25151a897a1))).map Grid.toRows)
private def box17503_8_gram288_run8 : Option (Grid 11) := box17503_8_gram288_run8Rows.map Grid.ofRows
private theorem box17503_8_gram288_run8_eq : (box17503_8_gram288_run0.bind (run row17503Orientation.signs 8 0xa25121305120a210321021a932a89276a251725182a021a082a575a1a25151a897a1)) = box17503_8_gram288_run8 := by decide +kernel

private def box17503_8_gram288_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram288_run8.bind (run row17503Orientation.signs 8 0xa25121305120a210321021a932a89276a251))).map Grid.toRows)
private def box17503_8_gram288_run16 : Option (Grid 11) := box17503_8_gram288_run16Rows.map Grid.ofRows
private theorem box17503_8_gram288_run16_eq : (box17503_8_gram288_run8.bind (run row17503Orientation.signs 8 0xa25121305120a210321021a932a89276a251)) = box17503_8_gram288_run16 := by decide +kernel

private def box17503_8_gram288_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram288_run16.bind (run row17503Orientation.signs 1 0xa251))).map Grid.toRows)
private def box17503_8_gram288_run24 : Option (Grid 11) := box17503_8_gram288_run24Rows.map Grid.ofRows
private theorem box17503_8_gram288_run24_eq : (box17503_8_gram288_run16.bind (run row17503Orientation.signs 1 0xa251)) = box17503_8_gram288_run24 := by decide +kernel

private theorem box17503_8_gram288_run : box17503_8_gram286_right.bind (run row17503Orientation.signs 25 0xa25121305120a210321021a932a89276a251725182a021a082a575a1a25151a897a1a94121a0512091a850a8a381a0818031) = box17503_8_gram288_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0xa25121305120a210321021a932a89276a251725182a021a082a575a1a25151a897a1a94121a0512091a850a8a381a0818031 box17503_8_gram288_run0_eq (run_from_eq row17503Orientation.signs 8 9 0xa25121305120a210321021a932a89276a251725182a021a082a575a1a25151a897a1 box17503_8_gram288_run8_eq (run_from_eq row17503Orientation.signs 8 1 0xa25121305120a210321021a932a89276a251 box17503_8_gram288_run16_eq (box17503_8_gram288_run24_eq)))

def box17503_8_gram288 : Tree 11 := .close 25 0xa25121305120a210321021a932a89276a251725182a021a082a575a1a25151a897a1a94121a0512091a850a8a381a0818031
private theorem box17503_8_gram288_checked : box17503_8_gram288.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram286_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram288_run (by decide +kernel)

def box17503_8_gram286 : Tree 11 := .split 4 0xa0414031438184a1 1 8 (161374410411196) box17503_8_gram287 box17503_8_gram288
private theorem box17503_8_gram286_checked : box17503_8_gram286.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram282_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram286_run box17503_8_gram286_left_eq box17503_8_gram286_right_eq box17503_8_gram287_checked box17503_8_gram288_checked

def box17503_8_gram282 : Tree 11 := .split 2 0x91a451a4 8 10 (-134972278045934) box17503_8_gram283 box17503_8_gram286
private theorem box17503_8_gram282_checked : box17503_8_gram282.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram274_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram282_run box17503_8_gram282_left_eq box17503_8_gram282_right_eq box17503_8_gram283_checked box17503_8_gram286_checked

def box17503_8_gram274 : Tree 11 := .split 1 0x8031 1 10 (84480884863232) box17503_8_gram275 box17503_8_gram282
private theorem box17503_8_gram274_checked : box17503_8_gram274.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram273_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram274_run box17503_8_gram274_left_eq box17503_8_gram274_right_eq box17503_8_gram275_checked box17503_8_gram282_checked

private def box17503_8_gram289_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram273_right.bind (run row17503Orientation.signs 1 0x8431))).map Grid.toRows)
private def box17503_8_gram289_run0 : Option (Grid 11) := box17503_8_gram289_run0Rows.map Grid.ofRows
private theorem box17503_8_gram289_run0_eq : (box17503_8_gram273_right.bind (run row17503Orientation.signs 1 0x8431)) = box17503_8_gram289_run0 := by decide +kernel

private theorem box17503_8_gram289_run : box17503_8_gram273_right.bind (run row17503Orientation.signs 1 0x8431) = box17503_8_gram289_run0 :=
  box17503_8_gram289_run0_eq

private def box17503_8_gram289_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram289_run0 0 0 1 10 (84480884863232) false).map Grid.toRows)
private def box17503_8_gram289_left : Option (Grid 11) := box17503_8_gram289_leftRows.map Grid.ofRows
private theorem box17503_8_gram289_left_eq : splitChild? row17503Orientation.signs box17503_8_gram289_run0 0 0 1 10 (84480884863232) false = box17503_8_gram289_left := by decide +kernel

private def box17503_8_gram289_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram289_run0 0 0 1 10 (84480884863232) true).map Grid.toRows)
private def box17503_8_gram289_right : Option (Grid 11) := box17503_8_gram289_rightRows.map Grid.ofRows
private theorem box17503_8_gram289_right_eq : splitChild? row17503Orientation.signs box17503_8_gram289_run0 0 0 1 10 (84480884863232) true = box17503_8_gram289_right := by decide +kernel

private def box17503_8_gram290_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram289_left.bind (run row17503Orientation.signs 4 0xa0414031438184a1))).map Grid.toRows)
private def box17503_8_gram290_run0 : Option (Grid 11) := box17503_8_gram290_run0Rows.map Grid.ofRows
private theorem box17503_8_gram290_run0_eq : (box17503_8_gram289_left.bind (run row17503Orientation.signs 4 0xa0414031438184a1)) = box17503_8_gram290_run0 := by decide +kernel

private theorem box17503_8_gram290_run : box17503_8_gram289_left.bind (run row17503Orientation.signs 4 0xa0414031438184a1) = box17503_8_gram290_run0 :=
  box17503_8_gram290_run0_eq

private def box17503_8_gram290_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram290_run0 0 0 8 10 (-134972278045934) false).map Grid.toRows)
private def box17503_8_gram290_left : Option (Grid 11) := box17503_8_gram290_leftRows.map Grid.ofRows
private theorem box17503_8_gram290_left_eq : splitChild? row17503Orientation.signs box17503_8_gram290_run0 0 0 8 10 (-134972278045934) false = box17503_8_gram290_left := by decide +kernel

private def box17503_8_gram290_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram290_run0 0 0 8 10 (-134972278045934) true).map Grid.toRows)
private def box17503_8_gram290_right : Option (Grid 11) := box17503_8_gram290_rightRows.map Grid.ofRows
private theorem box17503_8_gram290_right_eq : splitChild? row17503Orientation.signs box17503_8_gram290_run0 0 0 8 10 (-134972278045934) true = box17503_8_gram290_right := by decide +kernel

private def box17503_8_gram291_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram290_left.bind (run row17503Orientation.signs 8 0x3210729692a121a0a041403197a14381a94191a8a28584a1a081))).map Grid.toRows)
private def box17503_8_gram291_run0 : Option (Grid 11) := box17503_8_gram291_run0Rows.map Grid.ofRows
private theorem box17503_8_gram291_run0_eq : (box17503_8_gram290_left.bind (run row17503Orientation.signs 8 0x3210729692a121a0a041403197a14381a94191a8a28584a1a081)) = box17503_8_gram291_run0 := by decide +kernel

private def box17503_8_gram291_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram291_run0.bind (run row17503Orientation.signs 5 0x3210729692a121a0a041))).map Grid.toRows)
private def box17503_8_gram291_run8 : Option (Grid 11) := box17503_8_gram291_run8Rows.map Grid.ofRows
private theorem box17503_8_gram291_run8_eq : (box17503_8_gram291_run0.bind (run row17503Orientation.signs 5 0x3210729692a121a0a041)) = box17503_8_gram291_run8 := by decide +kernel

private theorem box17503_8_gram291_run : box17503_8_gram290_left.bind (run row17503Orientation.signs 13 0x3210729692a121a0a041403197a14381a94191a8a28584a1a081) = box17503_8_gram291_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x3210729692a121a0a041403197a14381a94191a8a28584a1a081 box17503_8_gram291_run0_eq (box17503_8_gram291_run8_eq)

private def box17503_8_gram291_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram291_run8 0 0 1 8 (185849149819938) false).map Grid.toRows)
private def box17503_8_gram291_left : Option (Grid 11) := box17503_8_gram291_leftRows.map Grid.ofRows
private theorem box17503_8_gram291_left_eq : splitChild? row17503Orientation.signs box17503_8_gram291_run8 0 0 1 8 (185849149819938) false = box17503_8_gram291_left := by decide +kernel

private def box17503_8_gram291_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram291_run8 0 0 1 8 (185849149819938) true).map Grid.toRows)
private def box17503_8_gram291_right : Option (Grid 11) := box17503_8_gram291_rightRows.map Grid.ofRows
private theorem box17503_8_gram291_right_eq : splitChild? row17503Orientation.signs box17503_8_gram291_run8 0 0 1 8 (185849149819938) true = box17503_8_gram291_right := by decide +kernel

private def box17503_8_gram292_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram291_left.bind (run row17503Orientation.signs 8 0x927692a172a12130321032a882a5a285a271a341823121a0a285a3814381a08182318031))).map Grid.toRows)
private def box17503_8_gram292_run0 : Option (Grid 11) := box17503_8_gram292_run0Rows.map Grid.ofRows
private theorem box17503_8_gram292_run0_eq : (box17503_8_gram291_left.bind (run row17503Orientation.signs 8 0x927692a172a12130321032a882a5a285a271a341823121a0a285a3814381a08182318031)) = box17503_8_gram292_run0 := by decide +kernel

private def box17503_8_gram292_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram292_run0.bind (run row17503Orientation.signs 8 0x927692a172a12130321032a882a5a285a271a341))).map Grid.toRows)
private def box17503_8_gram292_run8 : Option (Grid 11) := box17503_8_gram292_run8Rows.map Grid.ofRows
private theorem box17503_8_gram292_run8_eq : (box17503_8_gram292_run0.bind (run row17503Orientation.signs 8 0x927692a172a12130321032a882a5a285a271a341)) = box17503_8_gram292_run8 := by decide +kernel

private def box17503_8_gram292_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram292_run8.bind (run row17503Orientation.signs 2 0x927692a1))).map Grid.toRows)
private def box17503_8_gram292_run16 : Option (Grid 11) := box17503_8_gram292_run16Rows.map Grid.ofRows
private theorem box17503_8_gram292_run16_eq : (box17503_8_gram292_run8.bind (run row17503Orientation.signs 2 0x927692a1)) = box17503_8_gram292_run16 := by decide +kernel

private theorem box17503_8_gram292_run : box17503_8_gram291_left.bind (run row17503Orientation.signs 18 0x927692a172a12130321032a882a5a285a271a341823121a0a285a3814381a08182318031) = box17503_8_gram292_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x927692a172a12130321032a882a5a285a271a341823121a0a285a3814381a08182318031 box17503_8_gram292_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x927692a172a12130321032a882a5a285a271a341 box17503_8_gram292_run8_eq (box17503_8_gram292_run16_eq))

def box17503_8_gram292 : Tree 11 := .close 18 0x927692a172a12130321032a882a5a285a271a341823121a0a285a3814381a08182318031
private theorem box17503_8_gram292_checked : box17503_8_gram292.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram291_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram292_run (by decide +kernel)

private def box17503_8_gram293_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram291_right.bind (run row17503Orientation.signs 8 0x927697a192a172a1a25121a05120a21051a850a8918484a1a08184318031))).map Grid.toRows)
private def box17503_8_gram293_run0 : Option (Grid 11) := box17503_8_gram293_run0Rows.map Grid.ofRows
private theorem box17503_8_gram293_run0_eq : (box17503_8_gram291_right.bind (run row17503Orientation.signs 8 0x927697a192a172a1a25121a05120a21051a850a8918484a1a08184318031)) = box17503_8_gram293_run0 := by decide +kernel

private def box17503_8_gram293_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram293_run0.bind (run row17503Orientation.signs 7 0x927697a192a172a1a25121a05120))).map Grid.toRows)
private def box17503_8_gram293_run8 : Option (Grid 11) := box17503_8_gram293_run8Rows.map Grid.ofRows
private theorem box17503_8_gram293_run8_eq : (box17503_8_gram293_run0.bind (run row17503Orientation.signs 7 0x927697a192a172a1a25121a05120)) = box17503_8_gram293_run8 := by decide +kernel

private theorem box17503_8_gram293_run : box17503_8_gram291_right.bind (run row17503Orientation.signs 15 0x927697a192a172a1a25121a05120a21051a850a8918484a1a08184318031) = box17503_8_gram293_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x927697a192a172a1a25121a05120a21051a850a8918484a1a08184318031 box17503_8_gram293_run0_eq (box17503_8_gram293_run8_eq)

def box17503_8_gram293 : Tree 11 := .close 15 0x927697a192a172a1a25121a05120a21051a850a8918484a1a08184318031
private theorem box17503_8_gram293_checked : box17503_8_gram293.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram291_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram293_run (by decide +kernel)

def box17503_8_gram291 : Tree 11 := .split 13 0x3210729692a121a0a041403197a14381a94191a8a28584a1a081 1 8 (185849149819938) box17503_8_gram292 box17503_8_gram293
private theorem box17503_8_gram291_checked : box17503_8_gram291.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram290_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram291_run box17503_8_gram291_left_eq box17503_8_gram291_right_eq box17503_8_gram292_checked box17503_8_gram293_checked

private def box17503_8_gram294_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram290_right.bind (run row17503Orientation.signs 3 0x97a1a94191a8))).map Grid.toRows)
private def box17503_8_gram294_run0 : Option (Grid 11) := box17503_8_gram294_run0Rows.map Grid.ofRows
private theorem box17503_8_gram294_run0_eq : (box17503_8_gram290_right.bind (run row17503Orientation.signs 3 0x97a1a94191a8)) = box17503_8_gram294_run0 := by decide +kernel

private theorem box17503_8_gram294_run : box17503_8_gram290_right.bind (run row17503Orientation.signs 3 0x97a1a94191a8) = box17503_8_gram294_run0 :=
  box17503_8_gram294_run0_eq

private def box17503_8_gram294_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram294_run0 0 0 1 8 (185849149819938) false).map Grid.toRows)
private def box17503_8_gram294_left : Option (Grid 11) := box17503_8_gram294_leftRows.map Grid.ofRows
private theorem box17503_8_gram294_left_eq : splitChild? row17503Orientation.signs box17503_8_gram294_run0 0 0 1 8 (185849149819938) false = box17503_8_gram294_left := by decide +kernel

private def box17503_8_gram294_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram294_run0 0 0 1 8 (185849149819938) true).map Grid.toRows)
private def box17503_8_gram294_right : Option (Grid 11) := box17503_8_gram294_rightRows.map Grid.ofRows
private theorem box17503_8_gram294_right_eq : splitChild? row17503Orientation.signs box17503_8_gram294_run0 0 0 1 8 (185849149819938) true = box17503_8_gram294_right := by decide +kernel

private def box17503_8_gram295_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram294_left.bind (run row17503Orientation.signs 8 0xa21021a99276a251725121a075a1a25151a821a0512050a8a0818031))).map Grid.toRows)
private def box17503_8_gram295_run0 : Option (Grid 11) := box17503_8_gram295_run0Rows.map Grid.ofRows
private theorem box17503_8_gram295_run0_eq : (box17503_8_gram294_left.bind (run row17503Orientation.signs 8 0xa21021a99276a251725121a075a1a25151a821a0512050a8a0818031)) = box17503_8_gram295_run0 := by decide +kernel

private def box17503_8_gram295_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram295_run0.bind (run row17503Orientation.signs 6 0xa21021a99276a251725121a0))).map Grid.toRows)
private def box17503_8_gram295_run8 : Option (Grid 11) := box17503_8_gram295_run8Rows.map Grid.ofRows
private theorem box17503_8_gram295_run8_eq : (box17503_8_gram295_run0.bind (run row17503Orientation.signs 6 0xa21021a99276a251725121a0)) = box17503_8_gram295_run8 := by decide +kernel

private theorem box17503_8_gram295_run : box17503_8_gram294_left.bind (run row17503Orientation.signs 14 0xa21021a99276a251725121a075a1a25151a821a0512050a8a0818031) = box17503_8_gram295_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0xa21021a99276a251725121a075a1a25151a821a0512050a8a0818031 box17503_8_gram295_run0_eq (box17503_8_gram295_run8_eq)

def box17503_8_gram295 : Tree 11 := .close 14 0xa21021a99276a251725121a075a1a25151a821a0512050a8a0818031
private theorem box17503_8_gram295_checked : box17503_8_gram295.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram294_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram295_run (by decide +kernel)

private def box17503_8_gram296_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram294_right.bind (run row17503Orientation.signs 8 0x21a772969276a28592a172a1a271a251823121a0321051987296954397a154a192a1a251a941a041403121a0512053a891a851a850a89384918484a14381a08184318031))).map Grid.toRows)
private def box17503_8_gram296_run0 : Option (Grid 11) := box17503_8_gram296_run0Rows.map Grid.ofRows
private theorem box17503_8_gram296_run0_eq : (box17503_8_gram294_right.bind (run row17503Orientation.signs 8 0x21a772969276a28592a172a1a271a251823121a0321051987296954397a154a192a1a251a941a041403121a0512053a891a851a850a89384918484a14381a08184318031)) = box17503_8_gram296_run0 := by decide +kernel

private def box17503_8_gram296_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram296_run0.bind (run row17503Orientation.signs 8 0x21a772969276a28592a172a1a271a251823121a0321051987296954397a154a192a1a251a941a041403121a0512053a891a851a8))).map Grid.toRows)
private def box17503_8_gram296_run8 : Option (Grid 11) := box17503_8_gram296_run8Rows.map Grid.ofRows
private theorem box17503_8_gram296_run8_eq : (box17503_8_gram296_run0.bind (run row17503Orientation.signs 8 0x21a772969276a28592a172a1a271a251823121a0321051987296954397a154a192a1a251a941a041403121a0512053a891a851a8)) = box17503_8_gram296_run8 := by decide +kernel

private def box17503_8_gram296_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram296_run8.bind (run row17503Orientation.signs 8 0x21a772969276a28592a172a1a271a251823121a0321051987296954397a154a192a1a251))).map Grid.toRows)
private def box17503_8_gram296_run16 : Option (Grid 11) := box17503_8_gram296_run16Rows.map Grid.ofRows
private theorem box17503_8_gram296_run16_eq : (box17503_8_gram296_run8.bind (run row17503Orientation.signs 8 0x21a772969276a28592a172a1a271a251823121a0321051987296954397a154a192a1a251)) = box17503_8_gram296_run16 := by decide +kernel

private def box17503_8_gram296_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram296_run16.bind (run row17503Orientation.signs 8 0x21a772969276a28592a172a1a271a251823121a0))).map Grid.toRows)
private def box17503_8_gram296_run24 : Option (Grid 11) := box17503_8_gram296_run24Rows.map Grid.ofRows
private theorem box17503_8_gram296_run24_eq : (box17503_8_gram296_run16.bind (run row17503Orientation.signs 8 0x21a772969276a28592a172a1a271a251823121a0)) = box17503_8_gram296_run24 := by decide +kernel

private def box17503_8_gram296_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram296_run24.bind (run row17503Orientation.signs 2 0x21a77296))).map Grid.toRows)
private def box17503_8_gram296_run32 : Option (Grid 11) := box17503_8_gram296_run32Rows.map Grid.ofRows
private theorem box17503_8_gram296_run32_eq : (box17503_8_gram296_run24.bind (run row17503Orientation.signs 2 0x21a77296)) = box17503_8_gram296_run32 := by decide +kernel

private theorem box17503_8_gram296_run : box17503_8_gram294_right.bind (run row17503Orientation.signs 34 0x21a772969276a28592a172a1a271a251823121a0321051987296954397a154a192a1a251a941a041403121a0512053a891a851a850a89384918484a14381a08184318031) = box17503_8_gram296_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0x21a772969276a28592a172a1a271a251823121a0321051987296954397a154a192a1a251a941a041403121a0512053a891a851a850a89384918484a14381a08184318031 box17503_8_gram296_run0_eq (run_from_eq row17503Orientation.signs 8 18 0x21a772969276a28592a172a1a271a251823121a0321051987296954397a154a192a1a251a941a041403121a0512053a891a851a8 box17503_8_gram296_run8_eq (run_from_eq row17503Orientation.signs 8 10 0x21a772969276a28592a172a1a271a251823121a0321051987296954397a154a192a1a251 box17503_8_gram296_run16_eq (run_from_eq row17503Orientation.signs 8 2 0x21a772969276a28592a172a1a271a251823121a0 box17503_8_gram296_run24_eq (box17503_8_gram296_run32_eq))))

def box17503_8_gram296 : Tree 11 := .close 34 0x21a772969276a28592a172a1a271a251823121a0321051987296954397a154a192a1a251a941a041403121a0512053a891a851a850a89384918484a14381a08184318031
private theorem box17503_8_gram296_checked : box17503_8_gram296.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram294_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram296_run (by decide +kernel)

def box17503_8_gram294 : Tree 11 := .split 3 0x97a1a94191a8 1 8 (185849149819938) box17503_8_gram295 box17503_8_gram296
private theorem box17503_8_gram294_checked : box17503_8_gram294.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram290_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram294_run box17503_8_gram294_left_eq box17503_8_gram294_right_eq box17503_8_gram295_checked box17503_8_gram296_checked

def box17503_8_gram290 : Tree 11 := .split 4 0xa0414031438184a1 8 10 (-134972278045934) box17503_8_gram291 box17503_8_gram294
private theorem box17503_8_gram290_checked : box17503_8_gram290.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram289_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram290_run box17503_8_gram290_left_eq box17503_8_gram290_right_eq box17503_8_gram291_checked box17503_8_gram294_checked

private def box17503_8_gram297_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram289_right.bind (run row17503Orientation.signs 8 0x321021a0a310a341a041403197a14381a94191a891a451a484a1a081))).map Grid.toRows)
private def box17503_8_gram297_run0 : Option (Grid 11) := box17503_8_gram297_run0Rows.map Grid.ofRows
private theorem box17503_8_gram297_run0_eq : (box17503_8_gram289_right.bind (run row17503Orientation.signs 8 0x321021a0a310a341a041403197a14381a94191a891a451a484a1a081)) = box17503_8_gram297_run0 := by decide +kernel

private def box17503_8_gram297_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram297_run0.bind (run row17503Orientation.signs 6 0x321021a0a310a341a0414031))).map Grid.toRows)
private def box17503_8_gram297_run8 : Option (Grid 11) := box17503_8_gram297_run8Rows.map Grid.ofRows
private theorem box17503_8_gram297_run8_eq : (box17503_8_gram297_run0.bind (run row17503Orientation.signs 6 0x321021a0a310a341a0414031)) = box17503_8_gram297_run8 := by decide +kernel

private theorem box17503_8_gram297_run : box17503_8_gram289_right.bind (run row17503Orientation.signs 14 0x321021a0a310a341a041403197a14381a94191a891a451a484a1a081) = box17503_8_gram297_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x321021a0a310a341a041403197a14381a94191a891a451a484a1a081 box17503_8_gram297_run0_eq (box17503_8_gram297_run8_eq)

private def box17503_8_gram297_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram297_run8 0 0 8 10 (-134972278045934) false).map Grid.toRows)
private def box17503_8_gram297_left : Option (Grid 11) := box17503_8_gram297_leftRows.map Grid.ofRows
private theorem box17503_8_gram297_left_eq : splitChild? row17503Orientation.signs box17503_8_gram297_run8 0 0 8 10 (-134972278045934) false = box17503_8_gram297_left := by decide +kernel

private def box17503_8_gram297_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram297_run8 0 0 8 10 (-134972278045934) true).map Grid.toRows)
private def box17503_8_gram297_right : Option (Grid 11) := box17503_8_gram297_rightRows.map Grid.ofRows
private theorem box17503_8_gram297_right_eq : splitChild? row17503Orientation.signs box17503_8_gram297_run8 0 0 8 10 (-134972278045934) true = box17503_8_gram297_right := by decide +kernel

private def box17503_8_gram298_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram297_left.bind (run row17503Orientation.signs 8 0x53a85198954354a1a341a0414031321053a85198954354a193814381a94121a0a31053a891a851a8a28584a1a381a081))).map Grid.toRows)
private def box17503_8_gram298_run0 : Option (Grid 11) := box17503_8_gram298_run0Rows.map Grid.ofRows
private theorem box17503_8_gram298_run0_eq : (box17503_8_gram297_left.bind (run row17503Orientation.signs 8 0x53a85198954354a1a341a0414031321053a85198954354a193814381a94121a0a31053a891a851a8a28584a1a381a081)) = box17503_8_gram298_run0 := by decide +kernel

private def box17503_8_gram298_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram298_run0.bind (run row17503Orientation.signs 8 0x53a85198954354a1a341a0414031321053a85198954354a193814381a94121a0))).map Grid.toRows)
private def box17503_8_gram298_run8 : Option (Grid 11) := box17503_8_gram298_run8Rows.map Grid.ofRows
private theorem box17503_8_gram298_run8_eq : (box17503_8_gram298_run0.bind (run row17503Orientation.signs 8 0x53a85198954354a1a341a0414031321053a85198954354a193814381a94121a0)) = box17503_8_gram298_run8 := by decide +kernel

private def box17503_8_gram298_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram298_run8.bind (run row17503Orientation.signs 8 0x53a85198954354a1a341a04140313210))).map Grid.toRows)
private def box17503_8_gram298_run16 : Option (Grid 11) := box17503_8_gram298_run16Rows.map Grid.ofRows
private theorem box17503_8_gram298_run16_eq : (box17503_8_gram298_run8.bind (run row17503Orientation.signs 8 0x53a85198954354a1a341a04140313210)) = box17503_8_gram298_run16 := by decide +kernel

private theorem box17503_8_gram298_run : box17503_8_gram297_left.bind (run row17503Orientation.signs 24 0x53a85198954354a1a341a0414031321053a85198954354a193814381a94121a0a31053a891a851a8a28584a1a381a081) = box17503_8_gram298_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x53a85198954354a1a341a0414031321053a85198954354a193814381a94121a0a31053a891a851a8a28584a1a381a081 box17503_8_gram298_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x53a85198954354a1a341a0414031321053a85198954354a193814381a94121a0 box17503_8_gram298_run8_eq (box17503_8_gram298_run16_eq))

private def box17503_8_gram298_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram298_run16 0 0 1 8 (185849149819938) false).map Grid.toRows)
private def box17503_8_gram298_left : Option (Grid 11) := box17503_8_gram298_leftRows.map Grid.ofRows
private theorem box17503_8_gram298_left_eq : splitChild? row17503Orientation.signs box17503_8_gram298_run16 0 0 1 8 (185849149819938) false = box17503_8_gram298_left := by decide +kernel

private def box17503_8_gram298_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram298_run16 0 0 1 8 (185849149819938) true).map Grid.toRows)
private def box17503_8_gram298_right : Option (Grid 11) := box17503_8_gram298_rightRows.map Grid.ofRows
private theorem box17503_8_gram298_right_eq : splitChild? row17503Orientation.signs box17503_8_gram298_run16 0 0 1 8 (185849149819938) true = box17503_8_gram298_right := by decide +kernel

private def box17503_8_gram299_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram298_left.bind (run row17503Orientation.signs 8 0x217672a5a285619464536592637275a154a192a13281a271a2517251823175212130321053a832a85198729682a5a28597a175a192a14381a251a341823121a0a21095a851a851987183954387a184a154a1a38193814381a0818031))).map Grid.toRows)
private def box17503_8_gram299_run0 : Option (Grid 11) := box17503_8_gram299_run0Rows.map Grid.ofRows
private theorem box17503_8_gram299_run0_eq : (box17503_8_gram298_left.bind (run row17503Orientation.signs 8 0x217672a5a285619464536592637275a154a192a13281a271a2517251823175212130321053a832a85198729682a5a28597a175a192a14381a251a341823121a0a21095a851a851987183954387a184a154a1a38193814381a0818031)) = box17503_8_gram299_run0 := by decide +kernel

private def box17503_8_gram299_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram299_run0.bind (run row17503Orientation.signs 8 0x217672a5a285619464536592637275a154a192a13281a271a2517251823175212130321053a832a85198729682a5a28597a175a192a14381a251a341823121a0a21095a851a8519871839543))).map Grid.toRows)
private def box17503_8_gram299_run8 : Option (Grid 11) := box17503_8_gram299_run8Rows.map Grid.ofRows
private theorem box17503_8_gram299_run8_eq : (box17503_8_gram299_run0.bind (run row17503Orientation.signs 8 0x217672a5a285619464536592637275a154a192a13281a271a2517251823175212130321053a832a85198729682a5a28597a175a192a14381a251a341823121a0a21095a851a8519871839543)) = box17503_8_gram299_run8 := by decide +kernel

private def box17503_8_gram299_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram299_run8.bind (run row17503Orientation.signs 8 0x217672a5a285619464536592637275a154a192a13281a271a2517251823175212130321053a832a85198729682a5a28597a175a192a14381a251a341))).map Grid.toRows)
private def box17503_8_gram299_run16 : Option (Grid 11) := box17503_8_gram299_run16Rows.map Grid.ofRows
private theorem box17503_8_gram299_run16_eq : (box17503_8_gram299_run8.bind (run row17503Orientation.signs 8 0x217672a5a285619464536592637275a154a192a13281a271a2517251823175212130321053a832a85198729682a5a28597a175a192a14381a251a341)) = box17503_8_gram299_run16 := by decide +kernel

private def box17503_8_gram299_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram299_run16.bind (run row17503Orientation.signs 8 0x217672a5a285619464536592637275a154a192a13281a271a2517251823175212130321053a832a851987296))).map Grid.toRows)
private def box17503_8_gram299_run24 : Option (Grid 11) := box17503_8_gram299_run24Rows.map Grid.ofRows
private theorem box17503_8_gram299_run24_eq : (box17503_8_gram299_run16.bind (run row17503Orientation.signs 8 0x217672a5a285619464536592637275a154a192a13281a271a2517251823175212130321053a832a851987296)) = box17503_8_gram299_run24 := by decide +kernel

private def box17503_8_gram299_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram299_run24.bind (run row17503Orientation.signs 8 0x217672a5a285619464536592637275a154a192a13281a271a2517251))).map Grid.toRows)
private def box17503_8_gram299_run32 : Option (Grid 11) := box17503_8_gram299_run32Rows.map Grid.ofRows
private theorem box17503_8_gram299_run32_eq : (box17503_8_gram299_run24.bind (run row17503Orientation.signs 8 0x217672a5a285619464536592637275a154a192a13281a271a2517251)) = box17503_8_gram299_run32 := by decide +kernel

private def box17503_8_gram299_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram299_run32.bind (run row17503Orientation.signs 6 0x217672a5a285619464536592))).map Grid.toRows)
private def box17503_8_gram299_run40 : Option (Grid 11) := box17503_8_gram299_run40Rows.map Grid.ofRows
private theorem box17503_8_gram299_run40_eq : (box17503_8_gram299_run32.bind (run row17503Orientation.signs 6 0x217672a5a285619464536592)) = box17503_8_gram299_run40 := by decide +kernel

private theorem box17503_8_gram299_run : box17503_8_gram298_left.bind (run row17503Orientation.signs 46 0x217672a5a285619464536592637275a154a192a13281a271a2517251823175212130321053a832a85198729682a5a28597a175a192a14381a251a341823121a0a21095a851a851987183954387a184a154a1a38193814381a0818031) = box17503_8_gram299_run40 :=
  run_from_eq row17503Orientation.signs 8 38 0x217672a5a285619464536592637275a154a192a13281a271a2517251823175212130321053a832a85198729682a5a28597a175a192a14381a251a341823121a0a21095a851a851987183954387a184a154a1a38193814381a0818031 box17503_8_gram299_run0_eq (run_from_eq row17503Orientation.signs 8 30 0x217672a5a285619464536592637275a154a192a13281a271a2517251823175212130321053a832a85198729682a5a28597a175a192a14381a251a341823121a0a21095a851a8519871839543 box17503_8_gram299_run8_eq (run_from_eq row17503Orientation.signs 8 22 0x217672a5a285619464536592637275a154a192a13281a271a2517251823175212130321053a832a85198729682a5a28597a175a192a14381a251a341 box17503_8_gram299_run16_eq (run_from_eq row17503Orientation.signs 8 14 0x217672a5a285619464536592637275a154a192a13281a271a2517251823175212130321053a832a851987296 box17503_8_gram299_run24_eq (run_from_eq row17503Orientation.signs 8 6 0x217672a5a285619464536592637275a154a192a13281a271a2517251 box17503_8_gram299_run32_eq (box17503_8_gram299_run40_eq)))))

def box17503_8_gram299 : Tree 11 := .close 46 0x217672a5a285619464536592637275a154a192a13281a271a2517251823175212130321053a832a85198729682a5a28597a175a192a14381a251a341823121a0a21095a851a851987183954387a184a154a1a38193814381a0818031
private theorem box17503_8_gram299_checked : box17503_8_gram299.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram298_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram299_run (by decide +kernel)

private def box17503_8_gram300_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram298_right.bind (run row17503Orientation.signs 2 0x41a88431))).map Grid.toRows)
private def box17503_8_gram300_run0 : Option (Grid 11) := box17503_8_gram300_run0Rows.map Grid.ofRows
private theorem box17503_8_gram300_run0_eq : (box17503_8_gram298_right.bind (run row17503Orientation.signs 2 0x41a88431)) = box17503_8_gram300_run0 := by decide +kernel

private theorem box17503_8_gram300_run : box17503_8_gram298_right.bind (run row17503Orientation.signs 2 0x41a88431) = box17503_8_gram300_run0 :=
  box17503_8_gram300_run0_eq

def box17503_8_gram300 : Tree 11 := .close 2 0x41a88431
private theorem box17503_8_gram300_checked : box17503_8_gram300.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram298_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram300_run (by decide +kernel)

def box17503_8_gram298 : Tree 11 := .split 24 0x53a85198954354a1a341a0414031321053a85198954354a193814381a94121a0a31053a891a851a8a28584a1a381a081 1 8 (185849149819938) box17503_8_gram299 box17503_8_gram300
private theorem box17503_8_gram298_checked : box17503_8_gram298.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram297_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram298_run box17503_8_gram298_left_eq box17503_8_gram298_right_eq box17503_8_gram299_checked box17503_8_gram300_checked

private def box17503_8_gram301_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram297_right.bind (run row17503Orientation.signs 5 0x54a1a94153a891a851a8))).map Grid.toRows)
private def box17503_8_gram301_run0 : Option (Grid 11) := box17503_8_gram301_run0Rows.map Grid.ofRows
private theorem box17503_8_gram301_run0_eq : (box17503_8_gram297_right.bind (run row17503Orientation.signs 5 0x54a1a94153a891a851a8)) = box17503_8_gram301_run0 := by decide +kernel

private theorem box17503_8_gram301_run : box17503_8_gram297_right.bind (run row17503Orientation.signs 5 0x54a1a94153a891a851a8) = box17503_8_gram301_run0 :=
  box17503_8_gram301_run0_eq

private def box17503_8_gram301_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram301_run0 0 0 1 8 (185849149819938) false).map Grid.toRows)
private def box17503_8_gram301_left : Option (Grid 11) := box17503_8_gram301_leftRows.map Grid.ofRows
private theorem box17503_8_gram301_left_eq : splitChild? row17503Orientation.signs box17503_8_gram301_run0 0 0 1 8 (185849149819938) false = box17503_8_gram301_left := by decide +kernel

private def box17503_8_gram301_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram301_run0 0 0 1 8 (185849149819938) true).map Grid.toRows)
private def box17503_8_gram301_right : Option (Grid 11) := box17503_8_gram301_rightRows.map Grid.ofRows
private theorem box17503_8_gram301_right_eq : splitChild? row17503Orientation.signs box17503_8_gram301_run0 0 0 1 8 (185849149819938) true = box17503_8_gram301_right := by decide +kernel

private def box17503_8_gram302_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram301_left.bind (run row17503Orientation.signs 8 0x21a932a87296927682a5a285824392a172a142a1a27121a0321072964276a285824392a142a121a0321072964276a285824392a142a121a0321072964276a28592a17251823121a032107296a28592a1823121a03210a285823121a03210a285823121a03210a25121a064a775a174a1a251425121a0519871a4954374a154a1a251a341a041403121a053a851987453954375a154a14381a341a041403153a851a85198954384a1a38193814381a0818031))).map Grid.toRows)
private def box17503_8_gram302_run0 : Option (Grid 11) := box17503_8_gram302_run0Rows.map Grid.ofRows
private theorem box17503_8_gram302_run0_eq : (box17503_8_gram301_left.bind (run row17503Orientation.signs 8 0x21a932a87296927682a5a285824392a172a142a1a27121a0321072964276a285824392a142a121a0321072964276a285824392a142a121a0321072964276a28592a17251823121a032107296a28592a1823121a03210a285823121a03210a285823121a03210a25121a064a775a174a1a251425121a0519871a4954374a154a1a251a341a041403121a053a851987453954375a154a14381a341a041403153a851a85198954384a1a38193814381a0818031)) = box17503_8_gram302_run0 := by decide +kernel

private def box17503_8_gram302_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram302_run0.bind (run row17503Orientation.signs 8 0x21a932a87296927682a5a285824392a172a142a1a27121a0321072964276a285824392a142a121a0321072964276a285824392a142a121a0321072964276a28592a17251823121a032107296a28592a1823121a03210a285823121a03210a285823121a03210a25121a064a775a174a1a251425121a0519871a4954374a154a1a251a341a041403121a053a851987453954375a154a14381a341a041403153a851a8))).map Grid.toRows)
private def box17503_8_gram302_run8 : Option (Grid 11) := box17503_8_gram302_run8Rows.map Grid.ofRows
private theorem box17503_8_gram302_run8_eq : (box17503_8_gram302_run0.bind (run row17503Orientation.signs 8 0x21a932a87296927682a5a285824392a172a142a1a27121a0321072964276a285824392a142a121a0321072964276a285824392a142a121a0321072964276a28592a17251823121a032107296a28592a1823121a03210a285823121a03210a285823121a03210a25121a064a775a174a1a251425121a0519871a4954374a154a1a251a341a041403121a053a851987453954375a154a14381a341a041403153a851a8)) = box17503_8_gram302_run8 := by decide +kernel

private def box17503_8_gram302_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram302_run8.bind (run row17503Orientation.signs 8 0x21a932a87296927682a5a285824392a172a142a1a27121a0321072964276a285824392a142a121a0321072964276a285824392a142a121a0321072964276a28592a17251823121a032107296a28592a1823121a03210a285823121a03210a285823121a03210a25121a064a775a174a1a251425121a0519871a4954374a154a1a251a341a041403121a053a8519874539543))).map Grid.toRows)
private def box17503_8_gram302_run16 : Option (Grid 11) := box17503_8_gram302_run16Rows.map Grid.ofRows
private theorem box17503_8_gram302_run16_eq : (box17503_8_gram302_run8.bind (run row17503Orientation.signs 8 0x21a932a87296927682a5a285824392a172a142a1a27121a0321072964276a285824392a142a121a0321072964276a285824392a142a121a0321072964276a28592a17251823121a032107296a28592a1823121a03210a285823121a03210a285823121a03210a25121a064a775a174a1a251425121a0519871a4954374a154a1a251a341a041403121a053a8519874539543)) = box17503_8_gram302_run16 := by decide +kernel

private def box17503_8_gram302_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram302_run16.bind (run row17503Orientation.signs 8 0x21a932a87296927682a5a285824392a172a142a1a27121a0321072964276a285824392a142a121a0321072964276a285824392a142a121a0321072964276a28592a17251823121a032107296a28592a1823121a03210a285823121a03210a285823121a03210a25121a064a775a174a1a251425121a0519871a4954374a154a1a251))).map Grid.toRows)
private def box17503_8_gram302_run24 : Option (Grid 11) := box17503_8_gram302_run24Rows.map Grid.ofRows
private theorem box17503_8_gram302_run24_eq : (box17503_8_gram302_run16.bind (run row17503Orientation.signs 8 0x21a932a87296927682a5a285824392a172a142a1a27121a0321072964276a285824392a142a121a0321072964276a285824392a142a121a0321072964276a28592a17251823121a032107296a28592a1823121a03210a285823121a03210a285823121a03210a25121a064a775a174a1a251425121a0519871a4954374a154a1a251)) = box17503_8_gram302_run24 := by decide +kernel

private def box17503_8_gram302_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram302_run24.bind (run row17503Orientation.signs 8 0x21a932a87296927682a5a285824392a172a142a1a27121a0321072964276a285824392a142a121a0321072964276a285824392a142a121a0321072964276a28592a17251823121a032107296a28592a1823121a03210a285823121a03210a285823121a03210a25121a064a775a174a1a251))).map Grid.toRows)
private def box17503_8_gram302_run32 : Option (Grid 11) := box17503_8_gram302_run32Rows.map Grid.ofRows
private theorem box17503_8_gram302_run32_eq : (box17503_8_gram302_run24.bind (run row17503Orientation.signs 8 0x21a932a87296927682a5a285824392a172a142a1a27121a0321072964276a285824392a142a121a0321072964276a285824392a142a121a0321072964276a28592a17251823121a032107296a28592a1823121a03210a285823121a03210a285823121a03210a25121a064a775a174a1a251)) = box17503_8_gram302_run32 := by decide +kernel

private def box17503_8_gram302_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram302_run32.bind (run row17503Orientation.signs 8 0x21a932a87296927682a5a285824392a172a142a1a27121a0321072964276a285824392a142a121a0321072964276a285824392a142a121a0321072964276a28592a17251823121a032107296a28592a1823121a03210a285823121a03210a2858231))).map Grid.toRows)
private def box17503_8_gram302_run40 : Option (Grid 11) := box17503_8_gram302_run40Rows.map Grid.ofRows
private theorem box17503_8_gram302_run40_eq : (box17503_8_gram302_run32.bind (run row17503Orientation.signs 8 0x21a932a87296927682a5a285824392a172a142a1a27121a0321072964276a285824392a142a121a0321072964276a285824392a142a121a0321072964276a28592a17251823121a032107296a28592a1823121a03210a285823121a03210a2858231)) = box17503_8_gram302_run40 := by decide +kernel

private def box17503_8_gram302_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram302_run40.bind (run row17503Orientation.signs 8 0x21a932a87296927682a5a285824392a172a142a1a27121a0321072964276a285824392a142a121a0321072964276a285824392a142a121a0321072964276a28592a17251823121a032107296a28592a18231))).map Grid.toRows)
private def box17503_8_gram302_run48 : Option (Grid 11) := box17503_8_gram302_run48Rows.map Grid.ofRows
private theorem box17503_8_gram302_run48_eq : (box17503_8_gram302_run40.bind (run row17503Orientation.signs 8 0x21a932a87296927682a5a285824392a172a142a1a27121a0321072964276a285824392a142a121a0321072964276a285824392a142a121a0321072964276a28592a17251823121a032107296a28592a18231)) = box17503_8_gram302_run48 := by decide +kernel

private def box17503_8_gram302_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram302_run48.bind (run row17503Orientation.signs 8 0x21a932a87296927682a5a285824392a172a142a1a27121a0321072964276a285824392a142a121a0321072964276a285824392a142a121a0321072964276a28592a1))).map Grid.toRows)
private def box17503_8_gram302_run56 : Option (Grid 11) := box17503_8_gram302_run56Rows.map Grid.ofRows
private theorem box17503_8_gram302_run56_eq : (box17503_8_gram302_run48.bind (run row17503Orientation.signs 8 0x21a932a87296927682a5a285824392a172a142a1a27121a0321072964276a285824392a142a121a0321072964276a285824392a142a121a0321072964276a28592a1)) = box17503_8_gram302_run56 := by decide +kernel

private def box17503_8_gram302_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram302_run56.bind (run row17503Orientation.signs 8 0x21a932a87296927682a5a285824392a172a142a1a27121a0321072964276a285824392a142a121a0321072964276a2858243))).map Grid.toRows)
private def box17503_8_gram302_run64 : Option (Grid 11) := box17503_8_gram302_run64Rows.map Grid.ofRows
private theorem box17503_8_gram302_run64_eq : (box17503_8_gram302_run56.bind (run row17503Orientation.signs 8 0x21a932a87296927682a5a285824392a172a142a1a27121a0321072964276a285824392a142a121a0321072964276a2858243)) = box17503_8_gram302_run64 := by decide +kernel

private def box17503_8_gram302_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram302_run64.bind (run row17503Orientation.signs 8 0x21a932a87296927682a5a285824392a172a142a1a27121a0321072964276a2858243))).map Grid.toRows)
private def box17503_8_gram302_run72 : Option (Grid 11) := box17503_8_gram302_run72Rows.map Grid.ofRows
private theorem box17503_8_gram302_run72_eq : (box17503_8_gram302_run64.bind (run row17503Orientation.signs 8 0x21a932a87296927682a5a285824392a172a142a1a27121a0321072964276a2858243)) = box17503_8_gram302_run72 := by decide +kernel

private def box17503_8_gram302_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram302_run72.bind (run row17503Orientation.signs 8 0x21a932a87296927682a5a285824392a172a1))).map Grid.toRows)
private def box17503_8_gram302_run80 : Option (Grid 11) := box17503_8_gram302_run80Rows.map Grid.ofRows
private theorem box17503_8_gram302_run80_eq : (box17503_8_gram302_run72.bind (run row17503Orientation.signs 8 0x21a932a87296927682a5a285824392a172a1)) = box17503_8_gram302_run80 := by decide +kernel

private def box17503_8_gram302_run88Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram302_run80.bind (run row17503Orientation.signs 1 0x21a9))).map Grid.toRows)
private def box17503_8_gram302_run88 : Option (Grid 11) := box17503_8_gram302_run88Rows.map Grid.ofRows
private theorem box17503_8_gram302_run88_eq : (box17503_8_gram302_run80.bind (run row17503Orientation.signs 1 0x21a9)) = box17503_8_gram302_run88 := by decide +kernel

private theorem box17503_8_gram302_run : box17503_8_gram301_left.bind (run row17503Orientation.signs 89 0x21a932a87296927682a5a285824392a172a142a1a27121a0321072964276a285824392a142a121a0321072964276a285824392a142a121a0321072964276a28592a17251823121a032107296a28592a1823121a03210a285823121a03210a285823121a03210a25121a064a775a174a1a251425121a0519871a4954374a154a1a251a341a041403121a053a851987453954375a154a14381a341a041403153a851a85198954384a1a38193814381a0818031) = box17503_8_gram302_run88 :=
  run_from_eq row17503Orientation.signs 8 81 0x21a932a87296927682a5a285824392a172a142a1a27121a0321072964276a285824392a142a121a0321072964276a285824392a142a121a0321072964276a28592a17251823121a032107296a28592a1823121a03210a285823121a03210a285823121a03210a25121a064a775a174a1a251425121a0519871a4954374a154a1a251a341a041403121a053a851987453954375a154a14381a341a041403153a851a85198954384a1a38193814381a0818031 box17503_8_gram302_run0_eq (run_from_eq row17503Orientation.signs 8 73 0x21a932a87296927682a5a285824392a172a142a1a27121a0321072964276a285824392a142a121a0321072964276a285824392a142a121a0321072964276a28592a17251823121a032107296a28592a1823121a03210a285823121a03210a285823121a03210a25121a064a775a174a1a251425121a0519871a4954374a154a1a251a341a041403121a053a851987453954375a154a14381a341a041403153a851a8 box17503_8_gram302_run8_eq (run_from_eq row17503Orientation.signs 8 65 0x21a932a87296927682a5a285824392a172a142a1a27121a0321072964276a285824392a142a121a0321072964276a285824392a142a121a0321072964276a28592a17251823121a032107296a28592a1823121a03210a285823121a03210a285823121a03210a25121a064a775a174a1a251425121a0519871a4954374a154a1a251a341a041403121a053a8519874539543 box17503_8_gram302_run16_eq (run_from_eq row17503Orientation.signs 8 57 0x21a932a87296927682a5a285824392a172a142a1a27121a0321072964276a285824392a142a121a0321072964276a285824392a142a121a0321072964276a28592a17251823121a032107296a28592a1823121a03210a285823121a03210a285823121a03210a25121a064a775a174a1a251425121a0519871a4954374a154a1a251 box17503_8_gram302_run24_eq (run_from_eq row17503Orientation.signs 8 49 0x21a932a87296927682a5a285824392a172a142a1a27121a0321072964276a285824392a142a121a0321072964276a285824392a142a121a0321072964276a28592a17251823121a032107296a28592a1823121a03210a285823121a03210a285823121a03210a25121a064a775a174a1a251 box17503_8_gram302_run32_eq (run_from_eq row17503Orientation.signs 8 41 0x21a932a87296927682a5a285824392a172a142a1a27121a0321072964276a285824392a142a121a0321072964276a285824392a142a121a0321072964276a28592a17251823121a032107296a28592a1823121a03210a285823121a03210a2858231 box17503_8_gram302_run40_eq (run_from_eq row17503Orientation.signs 8 33 0x21a932a87296927682a5a285824392a172a142a1a27121a0321072964276a285824392a142a121a0321072964276a285824392a142a121a0321072964276a28592a17251823121a032107296a28592a18231 box17503_8_gram302_run48_eq (run_from_eq row17503Orientation.signs 8 25 0x21a932a87296927682a5a285824392a172a142a1a27121a0321072964276a285824392a142a121a0321072964276a285824392a142a121a0321072964276a28592a1 box17503_8_gram302_run56_eq (run_from_eq row17503Orientation.signs 8 17 0x21a932a87296927682a5a285824392a172a142a1a27121a0321072964276a285824392a142a121a0321072964276a2858243 box17503_8_gram302_run64_eq (run_from_eq row17503Orientation.signs 8 9 0x21a932a87296927682a5a285824392a172a142a1a27121a0321072964276a2858243 box17503_8_gram302_run72_eq (run_from_eq row17503Orientation.signs 8 1 0x21a932a87296927682a5a285824392a172a1 box17503_8_gram302_run80_eq (box17503_8_gram302_run88_eq)))))))))))

private def box17503_8_gram302_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram302_run88 0 0 1 10 (90792309011070) false).map Grid.toRows)
private def box17503_8_gram302_left : Option (Grid 11) := box17503_8_gram302_leftRows.map Grid.ofRows
private theorem box17503_8_gram302_left_eq : splitChild? row17503Orientation.signs box17503_8_gram302_run88 0 0 1 10 (90792309011070) false = box17503_8_gram302_left := by decide +kernel

private def box17503_8_gram302_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram302_run88 0 0 1 10 (90792309011070) true).map Grid.toRows)
private def box17503_8_gram302_right : Option (Grid 11) := box17503_8_gram302_rightRows.map Grid.ofRows
private theorem box17503_8_gram302_right_eq : splitChild? row17503Orientation.signs box17503_8_gram302_run88 0 0 1 10 (90792309011070) true = box17503_8_gram302_right := by decide +kernel

private def box17503_8_gram303_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram302_left.bind (run row17503Orientation.signs 8 0xa9739372976292a172a1a271a251a32121303210))).map Grid.toRows)
private def box17503_8_gram303_run0 : Option (Grid 11) := box17503_8_gram303_run0Rows.map Grid.ofRows
private theorem box17503_8_gram303_run0_eq : (box17503_8_gram302_left.bind (run row17503Orientation.signs 8 0xa9739372976292a172a1a271a251a32121303210)) = box17503_8_gram303_run0 := by decide +kernel

private def box17503_8_gram303_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram303_run0.bind (run row17503Orientation.signs 2 0xa9739372))).map Grid.toRows)
private def box17503_8_gram303_run8 : Option (Grid 11) := box17503_8_gram303_run8Rows.map Grid.ofRows
private theorem box17503_8_gram303_run8_eq : (box17503_8_gram303_run0.bind (run row17503Orientation.signs 2 0xa9739372)) = box17503_8_gram303_run8 := by decide +kernel

private theorem box17503_8_gram303_run : box17503_8_gram302_left.bind (run row17503Orientation.signs 10 0xa9739372976292a172a1a271a251a32121303210) = box17503_8_gram303_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0xa9739372976292a172a1a271a251a32121303210 box17503_8_gram303_run0_eq (box17503_8_gram303_run8_eq)

def box17503_8_gram303 : Tree 11 := .close 10 0xa9739372976292a172a1a271a251a32121303210
private theorem box17503_8_gram303_checked : box17503_8_gram303.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram302_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram303_run (by decide +kernel)

private def box17503_8_gram304_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram302_right.bind (run row17503Orientation.signs 8 0x32646354325442936453659243929582637292a172a142a1823121303210))).map Grid.toRows)
private def box17503_8_gram304_run0 : Option (Grid 11) := box17503_8_gram304_run0Rows.map Grid.ofRows
private theorem box17503_8_gram304_run0_eq : (box17503_8_gram302_right.bind (run row17503Orientation.signs 8 0x32646354325442936453659243929582637292a172a142a1823121303210)) = box17503_8_gram304_run0 := by decide +kernel

private def box17503_8_gram304_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram304_run0.bind (run row17503Orientation.signs 7 0x3264635432544293645365924392))).map Grid.toRows)
private def box17503_8_gram304_run8 : Option (Grid 11) := box17503_8_gram304_run8Rows.map Grid.ofRows
private theorem box17503_8_gram304_run8_eq : (box17503_8_gram304_run0.bind (run row17503Orientation.signs 7 0x3264635432544293645365924392)) = box17503_8_gram304_run8 := by decide +kernel

private theorem box17503_8_gram304_run : box17503_8_gram302_right.bind (run row17503Orientation.signs 15 0x32646354325442936453659243929582637292a172a142a1823121303210) = box17503_8_gram304_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x32646354325442936453659243929582637292a172a142a1823121303210 box17503_8_gram304_run0_eq (box17503_8_gram304_run8_eq)

def box17503_8_gram304 : Tree 11 := .close 15 0x32646354325442936453659243929582637292a172a142a1823121303210
private theorem box17503_8_gram304_checked : box17503_8_gram304.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram302_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram304_run (by decide +kernel)

def box17503_8_gram302 : Tree 11 := .split 89 0x21a932a87296927682a5a285824392a172a142a1a27121a0321072964276a285824392a142a121a0321072964276a285824392a142a121a0321072964276a28592a17251823121a032107296a28592a1823121a03210a285823121a03210a285823121a03210a25121a064a775a174a1a251425121a0519871a4954374a154a1a251a341a041403121a053a851987453954375a154a14381a341a041403153a851a85198954384a1a38193814381a0818031 1 10 (90792309011070) box17503_8_gram303 box17503_8_gram304
private theorem box17503_8_gram302_checked : box17503_8_gram302.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram301_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram302_run box17503_8_gram302_left_eq box17503_8_gram302_right_eq box17503_8_gram303_checked box17503_8_gram304_checked

private def box17503_8_gram305_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram301_right.bind (run row17503Orientation.signs 8 0x8132328082302130321032a882a5a285a341823121a0a210a3814381a08184318031))).map Grid.toRows)
private def box17503_8_gram305_run0 : Option (Grid 11) := box17503_8_gram305_run0Rows.map Grid.ofRows
private theorem box17503_8_gram305_run0_eq : (box17503_8_gram301_right.bind (run row17503Orientation.signs 8 0x8132328082302130321032a882a5a285a341823121a0a210a3814381a08184318031)) = box17503_8_gram305_run0 := by decide +kernel

private def box17503_8_gram305_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram305_run0.bind (run row17503Orientation.signs 8 0x8132328082302130321032a882a5a285a341))).map Grid.toRows)
private def box17503_8_gram305_run8 : Option (Grid 11) := box17503_8_gram305_run8Rows.map Grid.ofRows
private theorem box17503_8_gram305_run8_eq : (box17503_8_gram305_run0.bind (run row17503Orientation.signs 8 0x8132328082302130321032a882a5a285a341)) = box17503_8_gram305_run8 := by decide +kernel

private def box17503_8_gram305_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram305_run8.bind (run row17503Orientation.signs 1 0x8132))).map Grid.toRows)
private def box17503_8_gram305_run16 : Option (Grid 11) := box17503_8_gram305_run16Rows.map Grid.ofRows
private theorem box17503_8_gram305_run16_eq : (box17503_8_gram305_run8.bind (run row17503Orientation.signs 1 0x8132)) = box17503_8_gram305_run16 := by decide +kernel

private theorem box17503_8_gram305_run : box17503_8_gram301_right.bind (run row17503Orientation.signs 17 0x8132328082302130321032a882a5a285a341823121a0a210a3814381a08184318031) = box17503_8_gram305_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x8132328082302130321032a882a5a285a341823121a0a210a3814381a08184318031 box17503_8_gram305_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x8132328082302130321032a882a5a285a341 box17503_8_gram305_run8_eq (box17503_8_gram305_run16_eq))

def box17503_8_gram305 : Tree 11 := .close 17 0x8132328082302130321032a882a5a285a341823121a0a210a3814381a08184318031
private theorem box17503_8_gram305_checked : box17503_8_gram305.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram301_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram305_run (by decide +kernel)

def box17503_8_gram301 : Tree 11 := .split 5 0x54a1a94153a891a851a8 1 8 (185849149819938) box17503_8_gram302 box17503_8_gram305
private theorem box17503_8_gram301_checked : box17503_8_gram301.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram297_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram301_run box17503_8_gram301_left_eq box17503_8_gram301_right_eq box17503_8_gram302_checked box17503_8_gram305_checked

def box17503_8_gram297 : Tree 11 := .split 14 0x321021a0a310a341a041403197a14381a94191a891a451a484a1a081 8 10 (-134972278045934) box17503_8_gram298 box17503_8_gram301
private theorem box17503_8_gram297_checked : box17503_8_gram297.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram289_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram297_run box17503_8_gram297_left_eq box17503_8_gram297_right_eq box17503_8_gram298_checked box17503_8_gram301_checked

def box17503_8_gram289 : Tree 11 := .split 1 0x8431 1 10 (84480884863232) box17503_8_gram290 box17503_8_gram297
private theorem box17503_8_gram289_checked : box17503_8_gram289.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram273_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram289_run box17503_8_gram289_left_eq box17503_8_gram289_right_eq box17503_8_gram290_checked box17503_8_gram297_checked

def box17503_8_gram273 : Tree 11 := .split 1 0xa285 1 8 (173611780115567) box17503_8_gram274 box17503_8_gram289
theorem box17503_8_gram273_checked : box17503_8_gram273.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram272_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram273_run box17503_8_gram273_left_eq box17503_8_gram273_right_eq box17503_8_gram274_checked box17503_8_gram289_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
