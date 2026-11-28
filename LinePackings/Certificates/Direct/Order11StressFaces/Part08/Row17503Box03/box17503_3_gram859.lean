module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box03.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box03.Bounds

/-! # Gram checks for row 17503 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_3_gram859_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram829_right.bind (run row17503Orientation.signs 2 0xa285a083))).map Grid.toRows)
private def box17503_3_gram859_run0 : Option (Grid 11) := box17503_3_gram859_run0Rows.map Grid.ofRows
private theorem box17503_3_gram859_run0_eq : (box17503_3_gram829_right.bind (run row17503Orientation.signs 2 0xa285a083)) = box17503_3_gram859_run0 := by decide +kernel

private theorem box17503_3_gram859_run : box17503_3_gram829_right.bind (run row17503Orientation.signs 2 0xa285a083) = box17503_3_gram859_run0 :=
  box17503_3_gram859_run0_eq

private def box17503_3_gram859_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram859_run0 0 0 1 10 (118754469714581) false).map Grid.toRows)
private def box17503_3_gram859_left : Option (Grid 11) := box17503_3_gram859_leftRows.map Grid.ofRows
private theorem box17503_3_gram859_left_eq : splitChild? row17503Orientation.signs box17503_3_gram859_run0 0 0 1 10 (118754469714581) false = box17503_3_gram859_left := by decide +kernel

private def box17503_3_gram859_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram859_run0 0 0 1 10 (118754469714581) true).map Grid.toRows)
private def box17503_3_gram859_right : Option (Grid 11) := box17503_3_gram859_rightRows.map Grid.ofRows
private theorem box17503_3_gram859_right_eq : splitChild? row17503Orientation.signs box17503_3_gram859_run0 0 0 1 10 (118754469714581) true = box17503_3_gram859_right := by decide +kernel

private theorem box17503_3_gram860_run : box17503_3_gram859_left.bind (run row17503Orientation.signs 0 0x0) = box17503_3_gram859_left :=
  run_from_zero row17503Orientation.signs 0 box17503_3_gram859_left

private def box17503_3_gram860_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram859_left 0 0 1 8 (171043600849265) false).map Grid.toRows)
private def box17503_3_gram860_left : Option (Grid 11) := box17503_3_gram860_leftRows.map Grid.ofRows
private theorem box17503_3_gram860_left_eq : splitChild? row17503Orientation.signs box17503_3_gram859_left 0 0 1 8 (171043600849265) false = box17503_3_gram860_left := by decide +kernel

private def box17503_3_gram860_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram859_left 0 0 1 8 (171043600849265) true).map Grid.toRows)
private def box17503_3_gram860_right : Option (Grid 11) := box17503_3_gram860_rightRows.map Grid.ofRows
private theorem box17503_3_gram860_right_eq : splitChild? row17503Orientation.signs box17503_3_gram859_left 0 0 1 8 (171043600849265) true = box17503_3_gram860_right := by decide +kernel

private def box17503_3_gram861_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram860_left.bind (run row17503Orientation.signs 6 0x817387a1873171a887a3a381))).map Grid.toRows)
private def box17503_3_gram861_run0 : Option (Grid 11) := box17503_3_gram861_run0Rows.map Grid.ofRows
private theorem box17503_3_gram861_run0_eq : (box17503_3_gram860_left.bind (run row17503Orientation.signs 6 0x817387a1873171a887a3a381)) = box17503_3_gram861_run0 := by decide +kernel

private theorem box17503_3_gram861_run : box17503_3_gram860_left.bind (run row17503Orientation.signs 6 0x817387a1873171a887a3a381) = box17503_3_gram861_run0 :=
  box17503_3_gram861_run0_eq

def box17503_3_gram861 : Tree 11 := .close 6 0x817387a1873171a887a3a381
private theorem box17503_3_gram861_checked : box17503_3_gram861.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram860_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram861_run (by decide +kernel)

private def box17503_3_gram862_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram860_right.bind (run row17503Orientation.signs 8 0x93a891a8a94187a3918393a89381a941a38787a3918393819041a387918487a3918384a1a3818431))).map Grid.toRows)
private def box17503_3_gram862_run0 : Option (Grid 11) := box17503_3_gram862_run0Rows.map Grid.ofRows
private theorem box17503_3_gram862_run0_eq : (box17503_3_gram860_right.bind (run row17503Orientation.signs 8 0x93a891a8a94187a3918393a89381a941a38787a3918393819041a387918487a3918384a1a3818431)) = box17503_3_gram862_run0 := by decide +kernel

private def box17503_3_gram862_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram862_run0.bind (run row17503Orientation.signs 8 0x93a891a8a94187a3918393a89381a941a38787a391839381))).map Grid.toRows)
private def box17503_3_gram862_run8 : Option (Grid 11) := box17503_3_gram862_run8Rows.map Grid.ofRows
private theorem box17503_3_gram862_run8_eq : (box17503_3_gram862_run0.bind (run row17503Orientation.signs 8 0x93a891a8a94187a3918393a89381a941a38787a391839381)) = box17503_3_gram862_run8 := by decide +kernel

private def box17503_3_gram862_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram862_run8.bind (run row17503Orientation.signs 4 0x93a891a8a94187a3))).map Grid.toRows)
private def box17503_3_gram862_run16 : Option (Grid 11) := box17503_3_gram862_run16Rows.map Grid.ofRows
private theorem box17503_3_gram862_run16_eq : (box17503_3_gram862_run8.bind (run row17503Orientation.signs 4 0x93a891a8a94187a3)) = box17503_3_gram862_run16 := by decide +kernel

private theorem box17503_3_gram862_run : box17503_3_gram860_right.bind (run row17503Orientation.signs 20 0x93a891a8a94187a3918393a89381a941a38787a3918393819041a387918487a3918384a1a3818431) = box17503_3_gram862_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x93a891a8a94187a3918393a89381a941a38787a3918393819041a387918487a3918384a1a3818431 box17503_3_gram862_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x93a891a8a94187a3918393a89381a941a38787a391839381 box17503_3_gram862_run8_eq (box17503_3_gram862_run16_eq))

private def box17503_3_gram862_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram862_run16 0 0 8 10 (-2980382994956) false).map Grid.toRows)
private def box17503_3_gram862_left : Option (Grid 11) := box17503_3_gram862_leftRows.map Grid.ofRows
private theorem box17503_3_gram862_left_eq : splitChild? row17503Orientation.signs box17503_3_gram862_run16 0 0 8 10 (-2980382994956) false = box17503_3_gram862_left := by decide +kernel

private def box17503_3_gram862_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram862_run16 0 0 8 10 (-2980382994956) true).map Grid.toRows)
private def box17503_3_gram862_right : Option (Grid 11) := box17503_3_gram862_rightRows.map Grid.ofRows
private theorem box17503_3_gram862_right_eq : splitChild? row17503Orientation.signs box17503_3_gram862_run16 0 0 8 10 (-2980382994956) true = box17503_3_gram862_right := by decide +kernel

private def box17503_3_gram863_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram862_left.bind (run row17503Orientation.signs 8 0x906292313270723090a860a8a697a0877296927697a491a4a98374a17481a371a9419231703193a891a871a8a387a1879183708387a1a941))).map Grid.toRows)
private def box17503_3_gram863_run0 : Option (Grid 11) := box17503_3_gram863_run0Rows.map Grid.ofRows
private theorem box17503_3_gram863_run0_eq : (box17503_3_gram862_left.bind (run row17503Orientation.signs 8 0x906292313270723090a860a8a697a0877296927697a491a4a98374a17481a371a9419231703193a891a871a8a387a1879183708387a1a941)) = box17503_3_gram863_run0 := by decide +kernel

private def box17503_3_gram863_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram863_run0.bind (run row17503Orientation.signs 8 0x906292313270723090a860a8a697a0877296927697a491a4a98374a17481a371a9419231703193a8))).map Grid.toRows)
private def box17503_3_gram863_run8 : Option (Grid 11) := box17503_3_gram863_run8Rows.map Grid.ofRows
private theorem box17503_3_gram863_run8_eq : (box17503_3_gram863_run0.bind (run row17503Orientation.signs 8 0x906292313270723090a860a8a697a0877296927697a491a4a98374a17481a371a9419231703193a8)) = box17503_3_gram863_run8 := by decide +kernel

private def box17503_3_gram863_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram863_run8.bind (run row17503Orientation.signs 8 0x906292313270723090a860a8a697a0877296927697a491a4))).map Grid.toRows)
private def box17503_3_gram863_run16 : Option (Grid 11) := box17503_3_gram863_run16Rows.map Grid.ofRows
private theorem box17503_3_gram863_run16_eq : (box17503_3_gram863_run8.bind (run row17503Orientation.signs 8 0x906292313270723090a860a8a697a0877296927697a491a4)) = box17503_3_gram863_run16 := by decide +kernel

private def box17503_3_gram863_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram863_run16.bind (run row17503Orientation.signs 4 0x9062923132707230))).map Grid.toRows)
private def box17503_3_gram863_run24 : Option (Grid 11) := box17503_3_gram863_run24Rows.map Grid.ofRows
private theorem box17503_3_gram863_run24_eq : (box17503_3_gram863_run16.bind (run row17503Orientation.signs 4 0x9062923132707230)) = box17503_3_gram863_run24 := by decide +kernel

private theorem box17503_3_gram863_run : box17503_3_gram862_left.bind (run row17503Orientation.signs 28 0x906292313270723090a860a8a697a0877296927697a491a4a98374a17481a371a9419231703193a891a871a8a387a1879183708387a1a941) = box17503_3_gram863_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x906292313270723090a860a8a697a0877296927697a491a4a98374a17481a371a9419231703193a891a871a8a387a1879183708387a1a941 box17503_3_gram863_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x906292313270723090a860a8a697a0877296927697a491a4a98374a17481a371a9419231703193a8 box17503_3_gram863_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x906292313270723090a860a8a697a0877296927697a491a4 box17503_3_gram863_run16_eq (box17503_3_gram863_run24_eq)))

def box17503_3_gram863 : Tree 11 := .close 28 0x906292313270723090a860a8a697a0877296927697a491a4a98374a17481a371a9419231703193a891a871a8a387a1879183708387a1a941
private theorem box17503_3_gram863_checked : box17503_3_gram863.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram862_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram863_run (by decide +kernel)

private def box17503_3_gram864_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram862_right.bind (run row17503Orientation.signs 8 0x9062927191a890a860a8a697a08772969783708387a1a941923193a891a871a8a387a981))).map Grid.toRows)
private def box17503_3_gram864_run0 : Option (Grid 11) := box17503_3_gram864_run0Rows.map Grid.ofRows
private theorem box17503_3_gram864_run0_eq : (box17503_3_gram862_right.bind (run row17503Orientation.signs 8 0x9062927191a890a860a8a697a08772969783708387a1a941923193a891a871a8a387a981)) = box17503_3_gram864_run0 := by decide +kernel

private def box17503_3_gram864_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram864_run0.bind (run row17503Orientation.signs 8 0x9062927191a890a860a8a697a087729697837083))).map Grid.toRows)
private def box17503_3_gram864_run8 : Option (Grid 11) := box17503_3_gram864_run8Rows.map Grid.ofRows
private theorem box17503_3_gram864_run8_eq : (box17503_3_gram864_run0.bind (run row17503Orientation.signs 8 0x9062927191a890a860a8a697a087729697837083)) = box17503_3_gram864_run8 := by decide +kernel

private def box17503_3_gram864_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram864_run8.bind (run row17503Orientation.signs 2 0x90629271))).map Grid.toRows)
private def box17503_3_gram864_run16 : Option (Grid 11) := box17503_3_gram864_run16Rows.map Grid.ofRows
private theorem box17503_3_gram864_run16_eq : (box17503_3_gram864_run8.bind (run row17503Orientation.signs 2 0x90629271)) = box17503_3_gram864_run16 := by decide +kernel

private theorem box17503_3_gram864_run : box17503_3_gram862_right.bind (run row17503Orientation.signs 18 0x9062927191a890a860a8a697a08772969783708387a1a941923193a891a871a8a387a981) = box17503_3_gram864_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x9062927191a890a860a8a697a08772969783708387a1a941923193a891a871a8a387a981 box17503_3_gram864_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x9062927191a890a860a8a697a087729697837083 box17503_3_gram864_run8_eq (box17503_3_gram864_run16_eq))

def box17503_3_gram864 : Tree 11 := .close 18 0x9062927191a890a860a8a697a08772969783708387a1a941923193a891a871a8a387a981
private theorem box17503_3_gram864_checked : box17503_3_gram864.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram862_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram864_run (by decide +kernel)

def box17503_3_gram862 : Tree 11 := .split 20 0x93a891a8a94187a3918393a89381a941a38787a3918393819041a387918487a3918384a1a3818431 8 10 (-2980382994956) box17503_3_gram863 box17503_3_gram864
private theorem box17503_3_gram862_checked : box17503_3_gram862.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram860_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram862_run box17503_3_gram862_left_eq box17503_3_gram862_right_eq box17503_3_gram863_checked box17503_3_gram864_checked

def box17503_3_gram860 : Tree 11 := .split 0 0x0 1 8 (171043600849265) box17503_3_gram861 box17503_3_gram862
private theorem box17503_3_gram860_checked : box17503_3_gram860.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram859_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram860_run box17503_3_gram860_left_eq box17503_3_gram860_right_eq box17503_3_gram861_checked box17503_3_gram862_checked

private def box17503_3_gram865_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram859_right.bind (run row17503Orientation.signs 6 0x84a554a151a851a4a371a041))).map Grid.toRows)
private def box17503_3_gram865_run0 : Option (Grid 11) := box17503_3_gram865_run0Rows.map Grid.ofRows
private theorem box17503_3_gram865_run0_eq : (box17503_3_gram859_right.bind (run row17503Orientation.signs 6 0x84a554a151a851a4a371a041)) = box17503_3_gram865_run0 := by decide +kernel

private theorem box17503_3_gram865_run : box17503_3_gram859_right.bind (run row17503Orientation.signs 6 0x84a554a151a851a4a371a041) = box17503_3_gram865_run0 :=
  box17503_3_gram865_run0_eq

private def box17503_3_gram865_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram865_run0 0 0 1 8 (171043600849265) false).map Grid.toRows)
private def box17503_3_gram865_left : Option (Grid 11) := box17503_3_gram865_leftRows.map Grid.ofRows
private theorem box17503_3_gram865_left_eq : splitChild? row17503Orientation.signs box17503_3_gram865_run0 0 0 1 8 (171043600849265) false = box17503_3_gram865_left := by decide +kernel

private def box17503_3_gram865_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram865_run0 0 0 1 8 (171043600849265) true).map Grid.toRows)
private def box17503_3_gram865_right : Option (Grid 11) := box17503_3_gram865_rightRows.map Grid.ofRows
private theorem box17503_3_gram865_right_eq : splitChild? row17503Orientation.signs box17503_3_gram865_run0 0 0 1 8 (171043600849265) true = box17503_3_gram865_right := by decide +kernel

private def box17503_3_gram866_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram865_left.bind (run row17503Orientation.signs 8 0x43989184918384a0403193a84398a94184a091849183403193a84398a94184a04031439884a0403143989183938184a0918491834081a38084a140a1a3814381a0818031))).map Grid.toRows)
private def box17503_3_gram866_run0 : Option (Grid 11) := box17503_3_gram866_run0Rows.map Grid.ofRows
private theorem box17503_3_gram866_run0_eq : (box17503_3_gram865_left.bind (run row17503Orientation.signs 8 0x43989184918384a0403193a84398a94184a091849183403193a84398a94184a04031439884a0403143989183938184a0918491834081a38084a140a1a3814381a0818031)) = box17503_3_gram866_run0 := by decide +kernel

private def box17503_3_gram866_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram866_run0.bind (run row17503Orientation.signs 8 0x43989184918384a0403193a84398a94184a091849183403193a84398a94184a04031439884a0403143989183938184a091849183))).map Grid.toRows)
private def box17503_3_gram866_run8 : Option (Grid 11) := box17503_3_gram866_run8Rows.map Grid.ofRows
private theorem box17503_3_gram866_run8_eq : (box17503_3_gram866_run0.bind (run row17503Orientation.signs 8 0x43989184918384a0403193a84398a94184a091849183403193a84398a94184a04031439884a0403143989183938184a091849183)) = box17503_3_gram866_run8 := by decide +kernel

private def box17503_3_gram866_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram866_run8.bind (run row17503Orientation.signs 8 0x43989184918384a0403193a84398a94184a091849183403193a84398a94184a040314398))).map Grid.toRows)
private def box17503_3_gram866_run16 : Option (Grid 11) := box17503_3_gram866_run16Rows.map Grid.ofRows
private theorem box17503_3_gram866_run16_eq : (box17503_3_gram866_run8.bind (run row17503Orientation.signs 8 0x43989184918384a0403193a84398a94184a091849183403193a84398a94184a040314398)) = box17503_3_gram866_run16 := by decide +kernel

private def box17503_3_gram866_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram866_run16.bind (run row17503Orientation.signs 8 0x43989184918384a0403193a84398a94184a09184))).map Grid.toRows)
private def box17503_3_gram866_run24 : Option (Grid 11) := box17503_3_gram866_run24Rows.map Grid.ofRows
private theorem box17503_3_gram866_run24_eq : (box17503_3_gram866_run16.bind (run row17503Orientation.signs 8 0x43989184918384a0403193a84398a94184a09184)) = box17503_3_gram866_run24 := by decide +kernel

private def box17503_3_gram866_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram866_run24.bind (run row17503Orientation.signs 2 0x43989184))).map Grid.toRows)
private def box17503_3_gram866_run32 : Option (Grid 11) := box17503_3_gram866_run32Rows.map Grid.ofRows
private theorem box17503_3_gram866_run32_eq : (box17503_3_gram866_run24.bind (run row17503Orientation.signs 2 0x43989184)) = box17503_3_gram866_run32 := by decide +kernel

private theorem box17503_3_gram866_run : box17503_3_gram865_left.bind (run row17503Orientation.signs 34 0x43989184918384a0403193a84398a94184a091849183403193a84398a94184a04031439884a0403143989183938184a0918491834081a38084a140a1a3814381a0818031) = box17503_3_gram866_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0x43989184918384a0403193a84398a94184a091849183403193a84398a94184a04031439884a0403143989183938184a0918491834081a38084a140a1a3814381a0818031 box17503_3_gram866_run0_eq (run_from_eq row17503Orientation.signs 8 18 0x43989184918384a0403193a84398a94184a091849183403193a84398a94184a04031439884a0403143989183938184a091849183 box17503_3_gram866_run8_eq (run_from_eq row17503Orientation.signs 8 10 0x43989184918384a0403193a84398a94184a091849183403193a84398a94184a040314398 box17503_3_gram866_run16_eq (run_from_eq row17503Orientation.signs 8 2 0x43989184918384a0403193a84398a94184a09184 box17503_3_gram866_run24_eq (box17503_3_gram866_run32_eq))))

private def box17503_3_gram866_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram866_run32 0 0 1 10 (131618257127873) false).map Grid.toRows)
private def box17503_3_gram866_left : Option (Grid 11) := box17503_3_gram866_leftRows.map Grid.ofRows
private theorem box17503_3_gram866_left_eq : splitChild? row17503Orientation.signs box17503_3_gram866_run32 0 0 1 10 (131618257127873) false = box17503_3_gram866_left := by decide +kernel

private def box17503_3_gram866_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram866_run32 0 0 1 10 (131618257127873) true).map Grid.toRows)
private def box17503_3_gram866_right : Option (Grid 11) := box17503_3_gram866_rightRows.map Grid.ofRows
private theorem box17503_3_gram866_right_eq : splitChild? row17503Orientation.signs box17503_3_gram866_run32 0 0 1 10 (131618257127873) true = box17503_3_gram866_right := by decide +kernel

private def box17503_3_gram867_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram866_left.bind (run row17503Orientation.signs 8 0x40989076607297629781923190317031403184a03270723093a871a84398a387a0877296918497839183708387a1a941923184a093a8918487a384a1a981a381a081a9414031))).map Grid.toRows)
private def box17503_3_gram867_run0 : Option (Grid 11) := box17503_3_gram867_run0Rows.map Grid.ofRows
private theorem box17503_3_gram867_run0_eq : (box17503_3_gram866_left.bind (run row17503Orientation.signs 8 0x40989076607297629781923190317031403184a03270723093a871a84398a387a0877296918497839183708387a1a941923184a093a8918487a384a1a981a381a081a9414031)) = box17503_3_gram867_run0 := by decide +kernel

private def box17503_3_gram867_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram867_run0.bind (run row17503Orientation.signs 8 0x40989076607297629781923190317031403184a03270723093a871a84398a387a0877296918497839183708387a1a941923184a093a8))).map Grid.toRows)
private def box17503_3_gram867_run8 : Option (Grid 11) := box17503_3_gram867_run8Rows.map Grid.ofRows
private theorem box17503_3_gram867_run8_eq : (box17503_3_gram867_run0.bind (run row17503Orientation.signs 8 0x40989076607297629781923190317031403184a03270723093a871a84398a387a0877296918497839183708387a1a941923184a093a8)) = box17503_3_gram867_run8 := by decide +kernel

private def box17503_3_gram867_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram867_run8.bind (run row17503Orientation.signs 8 0x40989076607297629781923190317031403184a03270723093a871a84398a387a08772969184))).map Grid.toRows)
private def box17503_3_gram867_run16 : Option (Grid 11) := box17503_3_gram867_run16Rows.map Grid.ofRows
private theorem box17503_3_gram867_run16_eq : (box17503_3_gram867_run8.bind (run row17503Orientation.signs 8 0x40989076607297629781923190317031403184a03270723093a871a84398a387a08772969184)) = box17503_3_gram867_run16 := by decide +kernel

private def box17503_3_gram867_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram867_run16.bind (run row17503Orientation.signs 8 0x40989076607297629781923190317031403184a03270))).map Grid.toRows)
private def box17503_3_gram867_run24 : Option (Grid 11) := box17503_3_gram867_run24Rows.map Grid.ofRows
private theorem box17503_3_gram867_run24_eq : (box17503_3_gram867_run16.bind (run row17503Orientation.signs 8 0x40989076607297629781923190317031403184a03270)) = box17503_3_gram867_run24 := by decide +kernel

private def box17503_3_gram867_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram867_run24.bind (run row17503Orientation.signs 3 0x409890766072))).map Grid.toRows)
private def box17503_3_gram867_run32 : Option (Grid 11) := box17503_3_gram867_run32Rows.map Grid.ofRows
private theorem box17503_3_gram867_run32_eq : (box17503_3_gram867_run24.bind (run row17503Orientation.signs 3 0x409890766072)) = box17503_3_gram867_run32 := by decide +kernel

private theorem box17503_3_gram867_run : box17503_3_gram866_left.bind (run row17503Orientation.signs 35 0x40989076607297629781923190317031403184a03270723093a871a84398a387a0877296918497839183708387a1a941923184a093a8918487a384a1a981a381a081a9414031) = box17503_3_gram867_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0x40989076607297629781923190317031403184a03270723093a871a84398a387a0877296918497839183708387a1a941923184a093a8918487a384a1a981a381a081a9414031 box17503_3_gram867_run0_eq (run_from_eq row17503Orientation.signs 8 19 0x40989076607297629781923190317031403184a03270723093a871a84398a387a0877296918497839183708387a1a941923184a093a8 box17503_3_gram867_run8_eq (run_from_eq row17503Orientation.signs 8 11 0x40989076607297629781923190317031403184a03270723093a871a84398a387a08772969184 box17503_3_gram867_run16_eq (run_from_eq row17503Orientation.signs 8 3 0x40989076607297629781923190317031403184a03270 box17503_3_gram867_run24_eq (box17503_3_gram867_run32_eq))))

def box17503_3_gram867 : Tree 11 := .close 35 0x40989076607297629781923190317031403184a03270723093a871a84398a387a0877296918497839183708387a1a941923184a093a8918487a384a1a981a381a081a9414031
private theorem box17503_3_gram867_checked : box17503_3_gram867.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram866_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram867_run (by decide +kernel)

private def box17503_3_gram868_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram866_right.bind (run row17503Orientation.signs 2 0x51a4a041))).map Grid.toRows)
private def box17503_3_gram868_run0 : Option (Grid 11) := box17503_3_gram868_run0Rows.map Grid.ofRows
private theorem box17503_3_gram868_run0_eq : (box17503_3_gram866_right.bind (run row17503Orientation.signs 2 0x51a4a041)) = box17503_3_gram868_run0 := by decide +kernel

private theorem box17503_3_gram868_run : box17503_3_gram866_right.bind (run row17503Orientation.signs 2 0x51a4a041) = box17503_3_gram868_run0 :=
  box17503_3_gram868_run0_eq

private def box17503_3_gram868_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram868_run0 0 0 8 10 (-2980382994956) false).map Grid.toRows)
private def box17503_3_gram868_left : Option (Grid 11) := box17503_3_gram868_leftRows.map Grid.ofRows
private theorem box17503_3_gram868_left_eq : splitChild? row17503Orientation.signs box17503_3_gram868_run0 0 0 8 10 (-2980382994956) false = box17503_3_gram868_left := by decide +kernel

private def box17503_3_gram868_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram868_run0 0 0 8 10 (-2980382994956) true).map Grid.toRows)
private def box17503_3_gram868_right : Option (Grid 11) := box17503_3_gram868_rightRows.map Grid.ofRows
private theorem box17503_3_gram868_right_eq : splitChild? row17503Orientation.signs box17503_3_gram868_run0 0 0 8 10 (-2980382994956) true = box17503_3_gram868_right := by decide +kernel

private def box17503_3_gram869_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram868_left.bind (run row17503Orientation.signs 8 0x93212130321021a9a298219772969276a28592717251a94182a097a875a871a8a08772969783918387a1a251923193a851a887a3a381a941a380))).map Grid.toRows)
private def box17503_3_gram869_run0 : Option (Grid 11) := box17503_3_gram869_run0Rows.map Grid.ofRows
private theorem box17503_3_gram869_run0_eq : (box17503_3_gram868_left.bind (run row17503Orientation.signs 8 0x93212130321021a9a298219772969276a28592717251a94182a097a875a871a8a08772969783918387a1a251923193a851a887a3a381a941a380)) = box17503_3_gram869_run0 := by decide +kernel

private def box17503_3_gram869_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram869_run0.bind (run row17503Orientation.signs 8 0x93212130321021a9a298219772969276a28592717251a94182a097a875a871a8a08772969783918387a1))).map Grid.toRows)
private def box17503_3_gram869_run8 : Option (Grid 11) := box17503_3_gram869_run8Rows.map Grid.ofRows
private theorem box17503_3_gram869_run8_eq : (box17503_3_gram869_run0.bind (run row17503Orientation.signs 8 0x93212130321021a9a298219772969276a28592717251a94182a097a875a871a8a08772969783918387a1)) = box17503_3_gram869_run8 := by decide +kernel

private def box17503_3_gram869_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram869_run8.bind (run row17503Orientation.signs 8 0x93212130321021a9a298219772969276a28592717251a94182a0))).map Grid.toRows)
private def box17503_3_gram869_run16 : Option (Grid 11) := box17503_3_gram869_run16Rows.map Grid.ofRows
private theorem box17503_3_gram869_run16_eq : (box17503_3_gram869_run8.bind (run row17503Orientation.signs 8 0x93212130321021a9a298219772969276a28592717251a94182a0)) = box17503_3_gram869_run16 := by decide +kernel

private def box17503_3_gram869_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram869_run16.bind (run row17503Orientation.signs 5 0x93212130321021a9a298))).map Grid.toRows)
private def box17503_3_gram869_run24 : Option (Grid 11) := box17503_3_gram869_run24Rows.map Grid.ofRows
private theorem box17503_3_gram869_run24_eq : (box17503_3_gram869_run16.bind (run row17503Orientation.signs 5 0x93212130321021a9a298)) = box17503_3_gram869_run24 := by decide +kernel

private theorem box17503_3_gram869_run : box17503_3_gram868_left.bind (run row17503Orientation.signs 29 0x93212130321021a9a298219772969276a28592717251a94182a097a875a871a8a08772969783918387a1a251923193a851a887a3a381a941a380) = box17503_3_gram869_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x93212130321021a9a298219772969276a28592717251a94182a097a875a871a8a08772969783918387a1a251923193a851a887a3a381a941a380 box17503_3_gram869_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x93212130321021a9a298219772969276a28592717251a94182a097a875a871a8a08772969783918387a1 box17503_3_gram869_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x93212130321021a9a298219772969276a28592717251a94182a0 box17503_3_gram869_run16_eq (box17503_3_gram869_run24_eq)))

def box17503_3_gram869 : Tree 11 := .close 29 0x93212130321021a9a298219772969276a28592717251a94182a097a875a871a8a08772969783918387a1a251923193a851a887a3a381a941a380
private theorem box17503_3_gram869_checked : box17503_3_gram869.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram868_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram869_run (by decide +kernel)

private def box17503_3_gram870_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram868_right.bind (run row17503Orientation.signs 8 0x90626032329132717251923190312130321093a871a82187729691849783918387a175a192717251a941923184a0a38075a893a871a851a881a4918487a3a981a381a081a94184a0a380))).map Grid.toRows)
private def box17503_3_gram870_run0 : Option (Grid 11) := box17503_3_gram870_run0Rows.map Grid.ofRows
private theorem box17503_3_gram870_run0_eq : (box17503_3_gram868_right.bind (run row17503Orientation.signs 8 0x90626032329132717251923190312130321093a871a82187729691849783918387a175a192717251a941923184a0a38075a893a871a851a881a4918487a3a981a381a081a94184a0a380)) = box17503_3_gram870_run0 := by decide +kernel

private def box17503_3_gram870_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram870_run0.bind (run row17503Orientation.signs 8 0x90626032329132717251923190312130321093a871a82187729691849783918387a175a192717251a941923184a0a38075a893a871a851a881a4))).map Grid.toRows)
private def box17503_3_gram870_run8 : Option (Grid 11) := box17503_3_gram870_run8Rows.map Grid.ofRows
private theorem box17503_3_gram870_run8_eq : (box17503_3_gram870_run0.bind (run row17503Orientation.signs 8 0x90626032329132717251923190312130321093a871a82187729691849783918387a175a192717251a941923184a0a38075a893a871a851a881a4)) = box17503_3_gram870_run8 := by decide +kernel

private def box17503_3_gram870_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram870_run8.bind (run row17503Orientation.signs 8 0x90626032329132717251923190312130321093a871a82187729691849783918387a175a192717251a941))).map Grid.toRows)
private def box17503_3_gram870_run16 : Option (Grid 11) := box17503_3_gram870_run16Rows.map Grid.ofRows
private theorem box17503_3_gram870_run16_eq : (box17503_3_gram870_run8.bind (run row17503Orientation.signs 8 0x90626032329132717251923190312130321093a871a82187729691849783918387a175a192717251a941)) = box17503_3_gram870_run16 := by decide +kernel

private def box17503_3_gram870_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram870_run16.bind (run row17503Orientation.signs 8 0x90626032329132717251923190312130321093a871a821877296))).map Grid.toRows)
private def box17503_3_gram870_run24 : Option (Grid 11) := box17503_3_gram870_run24Rows.map Grid.ofRows
private theorem box17503_3_gram870_run24_eq : (box17503_3_gram870_run16.bind (run row17503Orientation.signs 8 0x90626032329132717251923190312130321093a871a821877296)) = box17503_3_gram870_run24 := by decide +kernel

private def box17503_3_gram870_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram870_run24.bind (run row17503Orientation.signs 5 0x90626032329132717251))).map Grid.toRows)
private def box17503_3_gram870_run32 : Option (Grid 11) := box17503_3_gram870_run32Rows.map Grid.ofRows
private theorem box17503_3_gram870_run32_eq : (box17503_3_gram870_run24.bind (run row17503Orientation.signs 5 0x90626032329132717251)) = box17503_3_gram870_run32 := by decide +kernel

private theorem box17503_3_gram870_run : box17503_3_gram868_right.bind (run row17503Orientation.signs 37 0x90626032329132717251923190312130321093a871a82187729691849783918387a175a192717251a941923184a0a38075a893a871a851a881a4918487a3a981a381a081a94184a0a380) = box17503_3_gram870_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0x90626032329132717251923190312130321093a871a82187729691849783918387a175a192717251a941923184a0a38075a893a871a851a881a4918487a3a981a381a081a94184a0a380 box17503_3_gram870_run0_eq (run_from_eq row17503Orientation.signs 8 21 0x90626032329132717251923190312130321093a871a82187729691849783918387a175a192717251a941923184a0a38075a893a871a851a881a4 box17503_3_gram870_run8_eq (run_from_eq row17503Orientation.signs 8 13 0x90626032329132717251923190312130321093a871a82187729691849783918387a175a192717251a941 box17503_3_gram870_run16_eq (run_from_eq row17503Orientation.signs 8 5 0x90626032329132717251923190312130321093a871a821877296 box17503_3_gram870_run24_eq (box17503_3_gram870_run32_eq))))

def box17503_3_gram870 : Tree 11 := .close 37 0x90626032329132717251923190312130321093a871a82187729691849783918387a175a192717251a941923184a0a38075a893a871a851a881a4918487a3a981a381a081a94184a0a380
private theorem box17503_3_gram870_checked : box17503_3_gram870.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram868_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram870_run (by decide +kernel)

def box17503_3_gram868 : Tree 11 := .split 2 0x51a4a041 8 10 (-2980382994956) box17503_3_gram869 box17503_3_gram870
private theorem box17503_3_gram868_checked : box17503_3_gram868.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram866_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram868_run box17503_3_gram868_left_eq box17503_3_gram868_right_eq box17503_3_gram869_checked box17503_3_gram870_checked

def box17503_3_gram866 : Tree 11 := .split 34 0x43989184918384a0403193a84398a94184a091849183403193a84398a94184a04031439884a0403143989183938184a0918491834081a38084a140a1a3814381a0818031 1 10 (131618257127873) box17503_3_gram867 box17503_3_gram868
private theorem box17503_3_gram866_checked : box17503_3_gram866.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram865_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram866_run box17503_3_gram866_left_eq box17503_3_gram866_right_eq box17503_3_gram867_checked box17503_3_gram868_checked

private def box17503_3_gram871_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram865_right.bind (run row17503Orientation.signs 8 0x93a891a89183a94193a891a89183a94193a891a89183a94193a891a8a94191a8918393a8a941918393a8a941918393817451918393814381a081904151a891849183a08384a1a3818031))).map Grid.toRows)
private def box17503_3_gram871_run0 : Option (Grid 11) := box17503_3_gram871_run0Rows.map Grid.ofRows
private theorem box17503_3_gram871_run0_eq : (box17503_3_gram865_right.bind (run row17503Orientation.signs 8 0x93a891a89183a94193a891a89183a94193a891a89183a94193a891a8a94191a8918393a8a941918393a8a941918393817451918393814381a081904151a891849183a08384a1a3818031)) = box17503_3_gram871_run0 := by decide +kernel

private def box17503_3_gram871_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram871_run0.bind (run row17503Orientation.signs 8 0x93a891a89183a94193a891a89183a94193a891a89183a94193a891a8a94191a8918393a8a941918393a8a941918393817451918393814381a081))).map Grid.toRows)
private def box17503_3_gram871_run8 : Option (Grid 11) := box17503_3_gram871_run8Rows.map Grid.ofRows
private theorem box17503_3_gram871_run8_eq : (box17503_3_gram871_run0.bind (run row17503Orientation.signs 8 0x93a891a89183a94193a891a89183a94193a891a89183a94193a891a8a94191a8918393a8a941918393a8a941918393817451918393814381a081)) = box17503_3_gram871_run8 := by decide +kernel

private def box17503_3_gram871_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram871_run8.bind (run row17503Orientation.signs 8 0x93a891a89183a94193a891a89183a94193a891a89183a94193a891a8a94191a8918393a8a941918393a8))).map Grid.toRows)
private def box17503_3_gram871_run16 : Option (Grid 11) := box17503_3_gram871_run16Rows.map Grid.ofRows
private theorem box17503_3_gram871_run16_eq : (box17503_3_gram871_run8.bind (run row17503Orientation.signs 8 0x93a891a89183a94193a891a89183a94193a891a89183a94193a891a8a94191a8918393a8a941918393a8)) = box17503_3_gram871_run16 := by decide +kernel

private def box17503_3_gram871_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram871_run16.bind (run row17503Orientation.signs 8 0x93a891a89183a94193a891a89183a94193a891a89183a94193a8))).map Grid.toRows)
private def box17503_3_gram871_run24 : Option (Grid 11) := box17503_3_gram871_run24Rows.map Grid.ofRows
private theorem box17503_3_gram871_run24_eq : (box17503_3_gram871_run16.bind (run row17503Orientation.signs 8 0x93a891a89183a94193a891a89183a94193a891a89183a94193a8)) = box17503_3_gram871_run24 := by decide +kernel

private def box17503_3_gram871_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram871_run24.bind (run row17503Orientation.signs 5 0x93a891a89183a94193a8))).map Grid.toRows)
private def box17503_3_gram871_run32 : Option (Grid 11) := box17503_3_gram871_run32Rows.map Grid.ofRows
private theorem box17503_3_gram871_run32_eq : (box17503_3_gram871_run24.bind (run row17503Orientation.signs 5 0x93a891a89183a94193a8)) = box17503_3_gram871_run32 := by decide +kernel

private theorem box17503_3_gram871_run : box17503_3_gram865_right.bind (run row17503Orientation.signs 37 0x93a891a89183a94193a891a89183a94193a891a89183a94193a891a8a94191a8918393a8a941918393a8a941918393817451918393814381a081904151a891849183a08384a1a3818031) = box17503_3_gram871_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0x93a891a89183a94193a891a89183a94193a891a89183a94193a891a8a94191a8918393a8a941918393a8a941918393817451918393814381a081904151a891849183a08384a1a3818031 box17503_3_gram871_run0_eq (run_from_eq row17503Orientation.signs 8 21 0x93a891a89183a94193a891a89183a94193a891a89183a94193a891a8a94191a8918393a8a941918393a8a941918393817451918393814381a081 box17503_3_gram871_run8_eq (run_from_eq row17503Orientation.signs 8 13 0x93a891a89183a94193a891a89183a94193a891a89183a94193a891a8a94191a8918393a8a941918393a8 box17503_3_gram871_run16_eq (run_from_eq row17503Orientation.signs 8 5 0x93a891a89183a94193a891a89183a94193a891a89183a94193a8 box17503_3_gram871_run24_eq (box17503_3_gram871_run32_eq))))

private def box17503_3_gram871_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram871_run32 0 0 1 10 (131618257127873) false).map Grid.toRows)
private def box17503_3_gram871_left : Option (Grid 11) := box17503_3_gram871_leftRows.map Grid.ofRows
private theorem box17503_3_gram871_left_eq : splitChild? row17503Orientation.signs box17503_3_gram871_run32 0 0 1 10 (131618257127873) false = box17503_3_gram871_left := by decide +kernel

private def box17503_3_gram871_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram871_run32 0 0 1 10 (131618257127873) true).map Grid.toRows)
private def box17503_3_gram871_right : Option (Grid 11) := box17503_3_gram871_rightRows.map Grid.ofRows
private theorem box17503_3_gram871_right_eq : splitChild? row17503Orientation.signs box17503_3_gram871_run32 0 0 1 10 (131618257127873) true = box17503_3_gram871_right := by decide +kernel

private def box17503_3_gram872_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram871_left.bind (run row17503Orientation.signs 8 0x3041409890629231324091a890a842766072a94191a87296918392a14251a94197a893a891a89183708387a174a154a1a371a251a941403193a891a851a8439887a571a4918375a184a174a1a371a941))).map Grid.toRows)
private def box17503_3_gram872_run0 : Option (Grid 11) := box17503_3_gram872_run0Rows.map Grid.ofRows
private theorem box17503_3_gram872_run0_eq : (box17503_3_gram871_left.bind (run row17503Orientation.signs 8 0x3041409890629231324091a890a842766072a94191a87296918392a14251a94197a893a891a89183708387a174a154a1a371a251a941403193a891a851a8439887a571a4918375a184a174a1a371a941)) = box17503_3_gram872_run0 := by decide +kernel

private def box17503_3_gram872_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram872_run0.bind (run row17503Orientation.signs 8 0x3041409890629231324091a890a842766072a94191a87296918392a14251a94197a893a891a89183708387a174a154a1a371a251a941403193a891a851a84398))).map Grid.toRows)
private def box17503_3_gram872_run8 : Option (Grid 11) := box17503_3_gram872_run8Rows.map Grid.ofRows
private theorem box17503_3_gram872_run8_eq : (box17503_3_gram872_run0.bind (run row17503Orientation.signs 8 0x3041409890629231324091a890a842766072a94191a87296918392a14251a94197a893a891a89183708387a174a154a1a371a251a941403193a891a851a84398)) = box17503_3_gram872_run8 := by decide +kernel

private def box17503_3_gram872_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram872_run8.bind (run row17503Orientation.signs 8 0x3041409890629231324091a890a842766072a94191a87296918392a14251a94197a893a891a89183708387a174a154a1))).map Grid.toRows)
private def box17503_3_gram872_run16 : Option (Grid 11) := box17503_3_gram872_run16Rows.map Grid.ofRows
private theorem box17503_3_gram872_run16_eq : (box17503_3_gram872_run8.bind (run row17503Orientation.signs 8 0x3041409890629231324091a890a842766072a94191a87296918392a14251a94197a893a891a89183708387a174a154a1)) = box17503_3_gram872_run16 := by decide +kernel

private def box17503_3_gram872_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram872_run16.bind (run row17503Orientation.signs 8 0x3041409890629231324091a890a842766072a94191a87296918392a14251a941))).map Grid.toRows)
private def box17503_3_gram872_run24 : Option (Grid 11) := box17503_3_gram872_run24Rows.map Grid.ofRows
private theorem box17503_3_gram872_run24_eq : (box17503_3_gram872_run16.bind (run row17503Orientation.signs 8 0x3041409890629231324091a890a842766072a94191a87296918392a14251a941)) = box17503_3_gram872_run24 := by decide +kernel

private def box17503_3_gram872_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram872_run24.bind (run row17503Orientation.signs 8 0x3041409890629231324091a890a84276))).map Grid.toRows)
private def box17503_3_gram872_run32 : Option (Grid 11) := box17503_3_gram872_run32Rows.map Grid.ofRows
private theorem box17503_3_gram872_run32_eq : (box17503_3_gram872_run24.bind (run row17503Orientation.signs 8 0x3041409890629231324091a890a84276)) = box17503_3_gram872_run32 := by decide +kernel

private theorem box17503_3_gram872_run : box17503_3_gram871_left.bind (run row17503Orientation.signs 40 0x3041409890629231324091a890a842766072a94191a87296918392a14251a94197a893a891a89183708387a174a154a1a371a251a941403193a891a851a8439887a571a4918375a184a174a1a371a941) = box17503_3_gram872_run32 :=
  run_from_eq row17503Orientation.signs 8 32 0x3041409890629231324091a890a842766072a94191a87296918392a14251a94197a893a891a89183708387a174a154a1a371a251a941403193a891a851a8439887a571a4918375a184a174a1a371a941 box17503_3_gram872_run0_eq (run_from_eq row17503Orientation.signs 8 24 0x3041409890629231324091a890a842766072a94191a87296918392a14251a94197a893a891a89183708387a174a154a1a371a251a941403193a891a851a84398 box17503_3_gram872_run8_eq (run_from_eq row17503Orientation.signs 8 16 0x3041409890629231324091a890a842766072a94191a87296918392a14251a94197a893a891a89183708387a174a154a1 box17503_3_gram872_run16_eq (run_from_eq row17503Orientation.signs 8 8 0x3041409890629231324091a890a842766072a94191a87296918392a14251a941 box17503_3_gram872_run24_eq (box17503_3_gram872_run32_eq))))

def box17503_3_gram872 : Tree 11 := .close 40 0x3041409890629231324091a890a842766072a94191a87296918392a14251a94197a893a891a89183708387a174a154a1a371a251a941403193a891a851a8439887a571a4918375a184a174a1a371a941
private theorem box17503_3_gram872_checked : box17503_3_gram872.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram871_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram872_run (by decide +kernel)

private def box17503_3_gram873_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram871_right.bind (run row17503Orientation.signs 8 0x93a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a8a94191a8918387a1a94193a891a887a575a1a941439851a4918484a1a371))).map Grid.toRows)
private def box17503_3_gram873_run0 : Option (Grid 11) := box17503_3_gram873_run0Rows.map Grid.ofRows
private theorem box17503_3_gram873_run0_eq : (box17503_3_gram871_right.bind (run row17503Orientation.signs 8 0x93a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a8a94191a8918387a1a94193a891a887a575a1a941439851a4918484a1a371)) = box17503_3_gram873_run0 := by decide +kernel

private def box17503_3_gram873_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram873_run0.bind (run row17503Orientation.signs 8 0x93a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a8a94191a8918387a1a94193a891a8))).map Grid.toRows)
private def box17503_3_gram873_run8 : Option (Grid 11) := box17503_3_gram873_run8Rows.map Grid.ofRows
private theorem box17503_3_gram873_run8_eq : (box17503_3_gram873_run0.bind (run row17503Orientation.signs 8 0x93a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a8a94191a8918387a1a94193a891a8)) = box17503_3_gram873_run8 := by decide +kernel

private def box17503_3_gram873_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram873_run8.bind (run row17503Orientation.signs 8 0x93a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a8))).map Grid.toRows)
private def box17503_3_gram873_run16 : Option (Grid 11) := box17503_3_gram873_run16Rows.map Grid.ofRows
private theorem box17503_3_gram873_run16_eq : (box17503_3_gram873_run8.bind (run row17503Orientation.signs 8 0x93a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a8)) = box17503_3_gram873_run16 := by decide +kernel

private def box17503_3_gram873_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram873_run16.bind (run row17503Orientation.signs 8 0x93a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a8))).map Grid.toRows)
private def box17503_3_gram873_run24 : Option (Grid 11) := box17503_3_gram873_run24Rows.map Grid.ofRows
private theorem box17503_3_gram873_run24_eq : (box17503_3_gram873_run16.bind (run row17503Orientation.signs 8 0x93a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a8)) = box17503_3_gram873_run24 := by decide +kernel

private def box17503_3_gram873_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram873_run24.bind (run row17503Orientation.signs 8 0x93a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a8))).map Grid.toRows)
private def box17503_3_gram873_run32 : Option (Grid 11) := box17503_3_gram873_run32Rows.map Grid.ofRows
private theorem box17503_3_gram873_run32_eq : (box17503_3_gram873_run24.bind (run row17503Orientation.signs 8 0x93a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a8)) = box17503_3_gram873_run32 := by decide +kernel

private def box17503_3_gram873_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram873_run32.bind (run row17503Orientation.signs 8 0x93a891a89183a94193a891a89183a94193a8))).map Grid.toRows)
private def box17503_3_gram873_run40 : Option (Grid 11) := box17503_3_gram873_run40Rows.map Grid.ofRows
private theorem box17503_3_gram873_run40_eq : (box17503_3_gram873_run32.bind (run row17503Orientation.signs 8 0x93a891a89183a94193a891a89183a94193a8)) = box17503_3_gram873_run40 := by decide +kernel

private def box17503_3_gram873_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram873_run40.bind (run row17503Orientation.signs 1 0x93a8))).map Grid.toRows)
private def box17503_3_gram873_run48 : Option (Grid 11) := box17503_3_gram873_run48Rows.map Grid.ofRows
private theorem box17503_3_gram873_run48_eq : (box17503_3_gram873_run40.bind (run row17503Orientation.signs 1 0x93a8)) = box17503_3_gram873_run48 := by decide +kernel

private theorem box17503_3_gram873_run : box17503_3_gram871_right.bind (run row17503Orientation.signs 49 0x93a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a8a94191a8918387a1a94193a891a887a575a1a941439851a4918484a1a371) = box17503_3_gram873_run48 :=
  run_from_eq row17503Orientation.signs 8 41 0x93a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a8a94191a8918387a1a94193a891a887a575a1a941439851a4918484a1a371 box17503_3_gram873_run0_eq (run_from_eq row17503Orientation.signs 8 33 0x93a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a8a94191a8918387a1a94193a891a8 box17503_3_gram873_run8_eq (run_from_eq row17503Orientation.signs 8 25 0x93a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a8 box17503_3_gram873_run16_eq (run_from_eq row17503Orientation.signs 8 17 0x93a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a8 box17503_3_gram873_run24_eq (run_from_eq row17503Orientation.signs 8 9 0x93a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a8 box17503_3_gram873_run32_eq (run_from_eq row17503Orientation.signs 8 1 0x93a891a89183a94193a891a89183a94193a8 box17503_3_gram873_run40_eq (box17503_3_gram873_run48_eq))))))

private def box17503_3_gram873_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram873_run48 0 0 8 10 (-2980382994956) false).map Grid.toRows)
private def box17503_3_gram873_left : Option (Grid 11) := box17503_3_gram873_leftRows.map Grid.ofRows
private theorem box17503_3_gram873_left_eq : splitChild? row17503Orientation.signs box17503_3_gram873_run48 0 0 8 10 (-2980382994956) false = box17503_3_gram873_left := by decide +kernel

private def box17503_3_gram873_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram873_run48 0 0 8 10 (-2980382994956) true).map Grid.toRows)
private def box17503_3_gram873_right : Option (Grid 11) := box17503_3_gram873_rightRows.map Grid.ofRows
private theorem box17503_3_gram873_right_eq : splitChild? row17503Orientation.signs box17503_3_gram873_run48 0 0 8 10 (-2980382994956) true = box17503_3_gram873_right := by decide +kernel

private def box17503_3_gram874_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram873_left.bind (run row17503Orientation.signs 8 0x4098809484934093906292a140a1a271a251a941a04121a0a9809130431093a890a8a0984098a2877296a285928591a46072906295a140a1a3919271a94182a0a980a38097a891a8a09872969183607290629271a94197a893a891a890a8729691836072a3919271a94197a893a891a872969183a3919271a94197a893a891a87296918392a1a94197a893a891a89183a2517251a94193a891a851a870a8a2859183a941))).map Grid.toRows)
private def box17503_3_gram874_run0 : Option (Grid 11) := box17503_3_gram874_run0Rows.map Grid.ofRows
private theorem box17503_3_gram874_run0_eq : (box17503_3_gram873_left.bind (run row17503Orientation.signs 8 0x4098809484934093906292a140a1a271a251a941a04121a0a9809130431093a890a8a0984098a2877296a285928591a46072906295a140a1a3919271a94182a0a980a38097a891a8a09872969183607290629271a94197a893a891a890a8729691836072a3919271a94197a893a891a872969183a3919271a94197a893a891a87296918392a1a94197a893a891a89183a2517251a94193a891a851a870a8a2859183a941)) = box17503_3_gram874_run0 := by decide +kernel

private def box17503_3_gram874_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram874_run0.bind (run row17503Orientation.signs 8 0x4098809484934093906292a140a1a271a251a941a04121a0a9809130431093a890a8a0984098a2877296a285928591a46072906295a140a1a3919271a94182a0a980a38097a891a8a09872969183607290629271a94197a893a891a890a8729691836072a3919271a94197a893a891a872969183a3919271a94197a893a891a87296918392a1a94197a893a891a89183a2517251))).map Grid.toRows)
private def box17503_3_gram874_run8 : Option (Grid 11) := box17503_3_gram874_run8Rows.map Grid.ofRows
private theorem box17503_3_gram874_run8_eq : (box17503_3_gram874_run0.bind (run row17503Orientation.signs 8 0x4098809484934093906292a140a1a271a251a941a04121a0a9809130431093a890a8a0984098a2877296a285928591a46072906295a140a1a3919271a94182a0a980a38097a891a8a09872969183607290629271a94197a893a891a890a8729691836072a3919271a94197a893a891a872969183a3919271a94197a893a891a87296918392a1a94197a893a891a89183a2517251)) = box17503_3_gram874_run8 := by decide +kernel

private def box17503_3_gram874_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram874_run8.bind (run row17503Orientation.signs 8 0x4098809484934093906292a140a1a271a251a941a04121a0a9809130431093a890a8a0984098a2877296a285928591a46072906295a140a1a3919271a94182a0a980a38097a891a8a09872969183607290629271a94197a893a891a890a8729691836072a3919271a94197a893a891a872969183a3919271a94197a893a891a872969183))).map Grid.toRows)
private def box17503_3_gram874_run16 : Option (Grid 11) := box17503_3_gram874_run16Rows.map Grid.ofRows
private theorem box17503_3_gram874_run16_eq : (box17503_3_gram874_run8.bind (run row17503Orientation.signs 8 0x4098809484934093906292a140a1a271a251a941a04121a0a9809130431093a890a8a0984098a2877296a285928591a46072906295a140a1a3919271a94182a0a980a38097a891a8a09872969183607290629271a94197a893a891a890a8729691836072a3919271a94197a893a891a872969183a3919271a94197a893a891a872969183)) = box17503_3_gram874_run16 := by decide +kernel

private def box17503_3_gram874_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram874_run16.bind (run row17503Orientation.signs 8 0x4098809484934093906292a140a1a271a251a941a04121a0a9809130431093a890a8a0984098a2877296a285928591a46072906295a140a1a3919271a94182a0a980a38097a891a8a09872969183607290629271a94197a893a891a890a8729691836072a3919271a94197a893a891a872969183))).map Grid.toRows)
private def box17503_3_gram874_run24 : Option (Grid 11) := box17503_3_gram874_run24Rows.map Grid.ofRows
private theorem box17503_3_gram874_run24_eq : (box17503_3_gram874_run16.bind (run row17503Orientation.signs 8 0x4098809484934093906292a140a1a271a251a941a04121a0a9809130431093a890a8a0984098a2877296a285928591a46072906295a140a1a3919271a94182a0a980a38097a891a8a09872969183607290629271a94197a893a891a890a8729691836072a3919271a94197a893a891a872969183)) = box17503_3_gram874_run24 := by decide +kernel

private def box17503_3_gram874_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram874_run24.bind (run row17503Orientation.signs 8 0x4098809484934093906292a140a1a271a251a941a04121a0a9809130431093a890a8a0984098a2877296a285928591a46072906295a140a1a3919271a94182a0a980a38097a891a8a09872969183607290629271a94197a893a891a890a8729691836072))).map Grid.toRows)
private def box17503_3_gram874_run32 : Option (Grid 11) := box17503_3_gram874_run32Rows.map Grid.ofRows
private theorem box17503_3_gram874_run32_eq : (box17503_3_gram874_run24.bind (run row17503Orientation.signs 8 0x4098809484934093906292a140a1a271a251a941a04121a0a9809130431093a890a8a0984098a2877296a285928591a46072906295a140a1a3919271a94182a0a980a38097a891a8a09872969183607290629271a94197a893a891a890a8729691836072)) = box17503_3_gram874_run32 := by decide +kernel

private def box17503_3_gram874_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram874_run32.bind (run row17503Orientation.signs 8 0x4098809484934093906292a140a1a271a251a941a04121a0a9809130431093a890a8a0984098a2877296a285928591a46072906295a140a1a3919271a94182a0a980a38097a891a8a09872969183607290629271))).map Grid.toRows)
private def box17503_3_gram874_run40 : Option (Grid 11) := box17503_3_gram874_run40Rows.map Grid.ofRows
private theorem box17503_3_gram874_run40_eq : (box17503_3_gram874_run32.bind (run row17503Orientation.signs 8 0x4098809484934093906292a140a1a271a251a941a04121a0a9809130431093a890a8a0984098a2877296a285928591a46072906295a140a1a3919271a94182a0a980a38097a891a8a09872969183607290629271)) = box17503_3_gram874_run40 := by decide +kernel

private def box17503_3_gram874_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram874_run40.bind (run row17503Orientation.signs 8 0x4098809484934093906292a140a1a271a251a941a04121a0a9809130431093a890a8a0984098a2877296a285928591a46072906295a140a1a3919271a94182a0a980a380))).map Grid.toRows)
private def box17503_3_gram874_run48 : Option (Grid 11) := box17503_3_gram874_run48Rows.map Grid.ofRows
private theorem box17503_3_gram874_run48_eq : (box17503_3_gram874_run40.bind (run row17503Orientation.signs 8 0x4098809484934093906292a140a1a271a251a941a04121a0a9809130431093a890a8a0984098a2877296a285928591a46072906295a140a1a3919271a94182a0a980a380)) = box17503_3_gram874_run48 := by decide +kernel

private def box17503_3_gram874_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram874_run48.bind (run row17503Orientation.signs 8 0x4098809484934093906292a140a1a271a251a941a04121a0a9809130431093a890a8a0984098a2877296a285928591a460729062))).map Grid.toRows)
private def box17503_3_gram874_run56 : Option (Grid 11) := box17503_3_gram874_run56Rows.map Grid.ofRows
private theorem box17503_3_gram874_run56_eq : (box17503_3_gram874_run48.bind (run row17503Orientation.signs 8 0x4098809484934093906292a140a1a271a251a941a04121a0a9809130431093a890a8a0984098a2877296a285928591a460729062)) = box17503_3_gram874_run56 := by decide +kernel

private def box17503_3_gram874_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram874_run56.bind (run row17503Orientation.signs 8 0x4098809484934093906292a140a1a271a251a941a04121a0a9809130431093a890a8a098))).map Grid.toRows)
private def box17503_3_gram874_run64 : Option (Grid 11) := box17503_3_gram874_run64Rows.map Grid.ofRows
private theorem box17503_3_gram874_run64_eq : (box17503_3_gram874_run56.bind (run row17503Orientation.signs 8 0x4098809484934093906292a140a1a271a251a941a04121a0a9809130431093a890a8a098)) = box17503_3_gram874_run64 := by decide +kernel

private def box17503_3_gram874_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram874_run64.bind (run row17503Orientation.signs 8 0x4098809484934093906292a140a1a271a251a941))).map Grid.toRows)
private def box17503_3_gram874_run72 : Option (Grid 11) := box17503_3_gram874_run72Rows.map Grid.ofRows
private theorem box17503_3_gram874_run72_eq : (box17503_3_gram874_run64.bind (run row17503Orientation.signs 8 0x4098809484934093906292a140a1a271a251a941)) = box17503_3_gram874_run72 := by decide +kernel

private def box17503_3_gram874_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram874_run72.bind (run row17503Orientation.signs 2 0x40988094))).map Grid.toRows)
private def box17503_3_gram874_run80 : Option (Grid 11) := box17503_3_gram874_run80Rows.map Grid.ofRows
private theorem box17503_3_gram874_run80_eq : (box17503_3_gram874_run72.bind (run row17503Orientation.signs 2 0x40988094)) = box17503_3_gram874_run80 := by decide +kernel

private theorem box17503_3_gram874_run : box17503_3_gram873_left.bind (run row17503Orientation.signs 82 0x4098809484934093906292a140a1a271a251a941a04121a0a9809130431093a890a8a0984098a2877296a285928591a46072906295a140a1a3919271a94182a0a980a38097a891a8a09872969183607290629271a94197a893a891a890a8729691836072a3919271a94197a893a891a872969183a3919271a94197a893a891a87296918392a1a94197a893a891a89183a2517251a94193a891a851a870a8a2859183a941) = box17503_3_gram874_run80 :=
  run_from_eq row17503Orientation.signs 8 74 0x4098809484934093906292a140a1a271a251a941a04121a0a9809130431093a890a8a0984098a2877296a285928591a46072906295a140a1a3919271a94182a0a980a38097a891a8a09872969183607290629271a94197a893a891a890a8729691836072a3919271a94197a893a891a872969183a3919271a94197a893a891a87296918392a1a94197a893a891a89183a2517251a94193a891a851a870a8a2859183a941 box17503_3_gram874_run0_eq (run_from_eq row17503Orientation.signs 8 66 0x4098809484934093906292a140a1a271a251a941a04121a0a9809130431093a890a8a0984098a2877296a285928591a46072906295a140a1a3919271a94182a0a980a38097a891a8a09872969183607290629271a94197a893a891a890a8729691836072a3919271a94197a893a891a872969183a3919271a94197a893a891a87296918392a1a94197a893a891a89183a2517251 box17503_3_gram874_run8_eq (run_from_eq row17503Orientation.signs 8 58 0x4098809484934093906292a140a1a271a251a941a04121a0a9809130431093a890a8a0984098a2877296a285928591a46072906295a140a1a3919271a94182a0a980a38097a891a8a09872969183607290629271a94197a893a891a890a8729691836072a3919271a94197a893a891a872969183a3919271a94197a893a891a872969183 box17503_3_gram874_run16_eq (run_from_eq row17503Orientation.signs 8 50 0x4098809484934093906292a140a1a271a251a941a04121a0a9809130431093a890a8a0984098a2877296a285928591a46072906295a140a1a3919271a94182a0a980a38097a891a8a09872969183607290629271a94197a893a891a890a8729691836072a3919271a94197a893a891a872969183 box17503_3_gram874_run24_eq (run_from_eq row17503Orientation.signs 8 42 0x4098809484934093906292a140a1a271a251a941a04121a0a9809130431093a890a8a0984098a2877296a285928591a46072906295a140a1a3919271a94182a0a980a38097a891a8a09872969183607290629271a94197a893a891a890a8729691836072 box17503_3_gram874_run32_eq (run_from_eq row17503Orientation.signs 8 34 0x4098809484934093906292a140a1a271a251a941a04121a0a9809130431093a890a8a0984098a2877296a285928591a46072906295a140a1a3919271a94182a0a980a38097a891a8a09872969183607290629271 box17503_3_gram874_run40_eq (run_from_eq row17503Orientation.signs 8 26 0x4098809484934093906292a140a1a271a251a941a04121a0a9809130431093a890a8a0984098a2877296a285928591a46072906295a140a1a3919271a94182a0a980a380 box17503_3_gram874_run48_eq (run_from_eq row17503Orientation.signs 8 18 0x4098809484934093906292a140a1a271a251a941a04121a0a9809130431093a890a8a0984098a2877296a285928591a460729062 box17503_3_gram874_run56_eq (run_from_eq row17503Orientation.signs 8 10 0x4098809484934093906292a140a1a271a251a941a04121a0a9809130431093a890a8a098 box17503_3_gram874_run64_eq (run_from_eq row17503Orientation.signs 8 2 0x4098809484934093906292a140a1a271a251a941 box17503_3_gram874_run72_eq (box17503_3_gram874_run80_eq))))))))))

def box17503_3_gram874 : Tree 11 := .close 82 0x4098809484934093906292a140a1a271a251a941a04121a0a9809130431093a890a8a0984098a2877296a285928591a46072906295a140a1a3919271a94182a0a980a38097a891a8a09872969183607290629271a94197a893a891a890a8729691836072a3919271a94197a893a891a872969183a3919271a94197a893a891a87296918392a1a94197a893a891a89183a2517251a94193a891a851a870a8a2859183a941
private theorem box17503_3_gram874_checked : box17503_3_gram874.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram873_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram874_run (by decide +kernel)

private def box17503_3_gram875_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram873_right.bind (run row17503Orientation.signs 8 0x90629251954191a890a860a8a697927654a192a1a2517251a94197a895a891a851a887a1a081))).map Grid.toRows)
private def box17503_3_gram875_run0 : Option (Grid 11) := box17503_3_gram875_run0Rows.map Grid.ofRows
private theorem box17503_3_gram875_run0_eq : (box17503_3_gram873_right.bind (run row17503Orientation.signs 8 0x90629251954191a890a860a8a697927654a192a1a2517251a94197a895a891a851a887a1a081)) = box17503_3_gram875_run0 := by decide +kernel

private def box17503_3_gram875_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram875_run0.bind (run row17503Orientation.signs 8 0x90629251954191a890a860a8a697927654a192a1a251))).map Grid.toRows)
private def box17503_3_gram875_run8 : Option (Grid 11) := box17503_3_gram875_run8Rows.map Grid.ofRows
private theorem box17503_3_gram875_run8_eq : (box17503_3_gram875_run0.bind (run row17503Orientation.signs 8 0x90629251954191a890a860a8a697927654a192a1a251)) = box17503_3_gram875_run8 := by decide +kernel

private def box17503_3_gram875_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram875_run8.bind (run row17503Orientation.signs 3 0x906292519541))).map Grid.toRows)
private def box17503_3_gram875_run16 : Option (Grid 11) := box17503_3_gram875_run16Rows.map Grid.ofRows
private theorem box17503_3_gram875_run16_eq : (box17503_3_gram875_run8.bind (run row17503Orientation.signs 3 0x906292519541)) = box17503_3_gram875_run16 := by decide +kernel

private theorem box17503_3_gram875_run : box17503_3_gram873_right.bind (run row17503Orientation.signs 19 0x90629251954191a890a860a8a697927654a192a1a2517251a94197a895a891a851a887a1a081) = box17503_3_gram875_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x90629251954191a890a860a8a697927654a192a1a2517251a94197a895a891a851a887a1a081 box17503_3_gram875_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x90629251954191a890a860a8a697927654a192a1a251 box17503_3_gram875_run8_eq (box17503_3_gram875_run16_eq))

def box17503_3_gram875 : Tree 11 := .close 19 0x90629251954191a890a860a8a697927654a192a1a2517251a94197a895a891a851a887a1a081
private theorem box17503_3_gram875_checked : box17503_3_gram875.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram873_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram875_run (by decide +kernel)

def box17503_3_gram873 : Tree 11 := .split 49 0x93a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a8a94191a8918387a1a94193a891a887a575a1a941439851a4918484a1a371 8 10 (-2980382994956) box17503_3_gram874 box17503_3_gram875
private theorem box17503_3_gram873_checked : box17503_3_gram873.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram871_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram873_run box17503_3_gram873_left_eq box17503_3_gram873_right_eq box17503_3_gram874_checked box17503_3_gram875_checked

def box17503_3_gram871 : Tree 11 := .split 37 0x93a891a89183a94193a891a89183a94193a891a89183a94193a891a8a94191a8918393a8a941918393a8a941918393817451918393814381a081904151a891849183a08384a1a3818031 1 10 (131618257127873) box17503_3_gram872 box17503_3_gram873
private theorem box17503_3_gram871_checked : box17503_3_gram871.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram865_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram871_run box17503_3_gram871_left_eq box17503_3_gram871_right_eq box17503_3_gram872_checked box17503_3_gram873_checked

def box17503_3_gram865 : Tree 11 := .split 6 0x84a554a151a851a4a371a041 1 8 (171043600849265) box17503_3_gram866 box17503_3_gram871
private theorem box17503_3_gram865_checked : box17503_3_gram865.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram859_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram865_run box17503_3_gram865_left_eq box17503_3_gram865_right_eq box17503_3_gram866_checked box17503_3_gram871_checked

def box17503_3_gram859 : Tree 11 := .split 2 0xa285a083 1 10 (118754469714581) box17503_3_gram860 box17503_3_gram865
theorem box17503_3_gram859_checked : box17503_3_gram859.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram829_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram859_run box17503_3_gram859_left_eq box17503_3_gram859_right_eq box17503_3_gram860_checked box17503_3_gram865_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
