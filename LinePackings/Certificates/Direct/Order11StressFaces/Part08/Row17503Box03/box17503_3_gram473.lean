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
private def box17503_3_gram473_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram447_right.bind (run row17503Orientation.signs 3 0x91a451a4a041))).map Grid.toRows)
private def box17503_3_gram473_run0 : Option (Grid 11) := box17503_3_gram473_run0Rows.map Grid.ofRows
private theorem box17503_3_gram473_run0_eq : (box17503_3_gram447_right.bind (run row17503Orientation.signs 3 0x91a451a4a041)) = box17503_3_gram473_run0 := by decide +kernel

private theorem box17503_3_gram473_run : box17503_3_gram447_right.bind (run row17503Orientation.signs 3 0x91a451a4a041) = box17503_3_gram473_run0 :=
  box17503_3_gram473_run0_eq

private def box17503_3_gram473_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram473_run0 0 0 8 10 (-118754469714583) false).map Grid.toRows)
private def box17503_3_gram473_left : Option (Grid 11) := box17503_3_gram473_leftRows.map Grid.ofRows
private theorem box17503_3_gram473_left_eq : splitChild? row17503Orientation.signs box17503_3_gram473_run0 0 0 8 10 (-118754469714583) false = box17503_3_gram473_left := by decide +kernel

private def box17503_3_gram473_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram473_run0 0 0 8 10 (-118754469714583) true).map Grid.toRows)
private def box17503_3_gram473_right : Option (Grid 11) := box17503_3_gram473_rightRows.map Grid.ofRows
private theorem box17503_3_gram473_right_eq : splitChild? row17503Orientation.signs box17503_3_gram473_run0 0 0 8 10 (-118754469714583) true = box17503_3_gram473_right := by decide +kernel

private def box17503_3_gram474_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram473_left.bind (run row17503Orientation.signs 2 0x82a5a285))).map Grid.toRows)
private def box17503_3_gram474_run0 : Option (Grid 11) := box17503_3_gram474_run0Rows.map Grid.ofRows
private theorem box17503_3_gram474_run0_eq : (box17503_3_gram473_left.bind (run row17503Orientation.signs 2 0x82a5a285)) = box17503_3_gram474_run0 := by decide +kernel

private theorem box17503_3_gram474_run : box17503_3_gram473_left.bind (run row17503Orientation.signs 2 0x82a5a285) = box17503_3_gram474_run0 :=
  box17503_3_gram474_run0_eq

private def box17503_3_gram474_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram474_run0 0 0 1 8 (121256414159129) false).map Grid.toRows)
private def box17503_3_gram474_left : Option (Grid 11) := box17503_3_gram474_leftRows.map Grid.ofRows
private theorem box17503_3_gram474_left_eq : splitChild? row17503Orientation.signs box17503_3_gram474_run0 0 0 1 8 (121256414159129) false = box17503_3_gram474_left := by decide +kernel

private def box17503_3_gram474_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram474_run0 0 0 1 8 (121256414159129) true).map Grid.toRows)
private def box17503_3_gram474_right : Option (Grid 11) := box17503_3_gram474_rightRows.map Grid.ofRows
private theorem box17503_3_gram474_right_eq : splitChild? row17503Orientation.signs box17503_3_gram474_run0 0 0 1 8 (121256414159129) true = box17503_3_gram474_right := by decide +kernel

private def box17503_3_gram475_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram474_left.bind (run row17503Orientation.signs 3 0x408184a18031))).map Grid.toRows)
private def box17503_3_gram475_run0 : Option (Grid 11) := box17503_3_gram475_run0Rows.map Grid.ofRows
private theorem box17503_3_gram475_run0_eq : (box17503_3_gram474_left.bind (run row17503Orientation.signs 3 0x408184a18031)) = box17503_3_gram475_run0 := by decide +kernel

private theorem box17503_3_gram475_run : box17503_3_gram474_left.bind (run row17503Orientation.signs 3 0x408184a18031) = box17503_3_gram475_run0 :=
  box17503_3_gram475_run0_eq

private def box17503_3_gram475_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram475_run0 0 0 1 10 (131618257127873) false).map Grid.toRows)
private def box17503_3_gram475_left : Option (Grid 11) := box17503_3_gram475_leftRows.map Grid.ofRows
private theorem box17503_3_gram475_left_eq : splitChild? row17503Orientation.signs box17503_3_gram475_run0 0 0 1 10 (131618257127873) false = box17503_3_gram475_left := by decide +kernel

private def box17503_3_gram475_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram475_run0 0 0 1 10 (131618257127873) true).map Grid.toRows)
private def box17503_3_gram475_right : Option (Grid 11) := box17503_3_gram475_rightRows.map Grid.ofRows
private theorem box17503_3_gram475_right_eq : splitChild? row17503Orientation.signs box17503_3_gram475_run0 0 0 1 10 (131618257127873) true = box17503_3_gram475_right := by decide +kernel

private def box17503_3_gram476_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram475_left.bind (run row17503Orientation.signs 4 0x408184a1a081a041))).map Grid.toRows)
private def box17503_3_gram476_run0 : Option (Grid 11) := box17503_3_gram476_run0Rows.map Grid.ofRows
private theorem box17503_3_gram476_run0_eq : (box17503_3_gram475_left.bind (run row17503Orientation.signs 4 0x408184a1a081a041)) = box17503_3_gram476_run0 := by decide +kernel

private theorem box17503_3_gram476_run : box17503_3_gram475_left.bind (run row17503Orientation.signs 4 0x408184a1a081a041) = box17503_3_gram476_run0 :=
  box17503_3_gram476_run0_eq

private def box17503_3_gram476_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram476_run0 0 0 8 10 (-131618257127875) false).map Grid.toRows)
private def box17503_3_gram476_left : Option (Grid 11) := box17503_3_gram476_leftRows.map Grid.ofRows
private theorem box17503_3_gram476_left_eq : splitChild? row17503Orientation.signs box17503_3_gram476_run0 0 0 8 10 (-131618257127875) false = box17503_3_gram476_left := by decide +kernel

private def box17503_3_gram476_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram476_run0 0 0 8 10 (-131618257127875) true).map Grid.toRows)
private def box17503_3_gram476_right : Option (Grid 11) := box17503_3_gram476_rightRows.map Grid.ofRows
private theorem box17503_3_gram476_right_eq : splitChild? row17503Orientation.signs box17503_3_gram476_run0 0 0 8 10 (-131618257127875) true = box17503_3_gram476_right := by decide +kernel

private def box17503_3_gram477_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram476_left.bind (run row17503Orientation.signs 8 0x809490a2a08292a1a940a285905290a1928182a0954354a192a193814381a2519041218053a891a851a850a882a5a981a081))).map Grid.toRows)
private def box17503_3_gram477_run0 : Option (Grid 11) := box17503_3_gram477_run0Rows.map Grid.ofRows
private theorem box17503_3_gram477_run0_eq : (box17503_3_gram476_left.bind (run row17503Orientation.signs 8 0x809490a2a08292a1a940a285905290a1928182a0954354a192a193814381a2519041218053a891a851a850a882a5a981a081)) = box17503_3_gram477_run0 := by decide +kernel

private def box17503_3_gram477_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram477_run0.bind (run row17503Orientation.signs 8 0x809490a2a08292a1a940a285905290a1928182a0954354a192a193814381a2519041))).map Grid.toRows)
private def box17503_3_gram477_run8 : Option (Grid 11) := box17503_3_gram477_run8Rows.map Grid.ofRows
private theorem box17503_3_gram477_run8_eq : (box17503_3_gram477_run0.bind (run row17503Orientation.signs 8 0x809490a2a08292a1a940a285905290a1928182a0954354a192a193814381a2519041)) = box17503_3_gram477_run8 := by decide +kernel

private def box17503_3_gram477_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram477_run8.bind (run row17503Orientation.signs 8 0x809490a2a08292a1a940a285905290a19281))).map Grid.toRows)
private def box17503_3_gram477_run16 : Option (Grid 11) := box17503_3_gram477_run16Rows.map Grid.ofRows
private theorem box17503_3_gram477_run16_eq : (box17503_3_gram477_run8.bind (run row17503Orientation.signs 8 0x809490a2a08292a1a940a285905290a19281)) = box17503_3_gram477_run16 := by decide +kernel

private def box17503_3_gram477_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram477_run16.bind (run row17503Orientation.signs 1 0x8094))).map Grid.toRows)
private def box17503_3_gram477_run24 : Option (Grid 11) := box17503_3_gram477_run24Rows.map Grid.ofRows
private theorem box17503_3_gram477_run24_eq : (box17503_3_gram477_run16.bind (run row17503Orientation.signs 1 0x8094)) = box17503_3_gram477_run24 := by decide +kernel

private theorem box17503_3_gram477_run : box17503_3_gram476_left.bind (run row17503Orientation.signs 25 0x809490a2a08292a1a940a285905290a1928182a0954354a192a193814381a2519041218053a891a851a850a882a5a981a081) = box17503_3_gram477_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x809490a2a08292a1a940a285905290a1928182a0954354a192a193814381a2519041218053a891a851a850a882a5a981a081 box17503_3_gram477_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x809490a2a08292a1a940a285905290a1928182a0954354a192a193814381a2519041 box17503_3_gram477_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x809490a2a08292a1a940a285905290a19281 box17503_3_gram477_run16_eq (box17503_3_gram477_run24_eq)))

def box17503_3_gram477 : Tree 11 := .close 25 0x809490a2a08292a1a940a285905290a1928182a0954354a192a193814381a2519041218053a891a851a850a882a5a981a081
private theorem box17503_3_gram477_checked : box17503_3_gram477.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram476_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram477_run (by decide +kernel)

private def box17503_3_gram478_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram476_right.bind (run row17503Orientation.signs 8 0x219821a77296927672a5a28575a192a1978182a0a98071a49184908487a174a174814081a251904184a02180215075a851a850a8918487a384a1a381a081408184a0))).map Grid.toRows)
private def box17503_3_gram478_run0 : Option (Grid 11) := box17503_3_gram478_run0Rows.map Grid.ofRows
private theorem box17503_3_gram478_run0_eq : (box17503_3_gram476_right.bind (run row17503Orientation.signs 8 0x219821a77296927672a5a28575a192a1978182a0a98071a49184908487a174a174814081a251904184a02180215075a851a850a8918487a384a1a381a081408184a0)) = box17503_3_gram478_run0 := by decide +kernel

private def box17503_3_gram478_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram478_run0.bind (run row17503Orientation.signs 8 0x219821a77296927672a5a28575a192a1978182a0a98071a49184908487a174a174814081a251904184a02180215075a851a8))).map Grid.toRows)
private def box17503_3_gram478_run8 : Option (Grid 11) := box17503_3_gram478_run8Rows.map Grid.ofRows
private theorem box17503_3_gram478_run8_eq : (box17503_3_gram478_run0.bind (run row17503Orientation.signs 8 0x219821a77296927672a5a28575a192a1978182a0a98071a49184908487a174a174814081a251904184a02180215075a851a8)) = box17503_3_gram478_run8 := by decide +kernel

private def box17503_3_gram478_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram478_run8.bind (run row17503Orientation.signs 8 0x219821a77296927672a5a28575a192a1978182a0a98071a49184908487a174a17481))).map Grid.toRows)
private def box17503_3_gram478_run16 : Option (Grid 11) := box17503_3_gram478_run16Rows.map Grid.ofRows
private theorem box17503_3_gram478_run16_eq : (box17503_3_gram478_run8.bind (run row17503Orientation.signs 8 0x219821a77296927672a5a28575a192a1978182a0a98071a49184908487a174a17481)) = box17503_3_gram478_run16 := by decide +kernel

private def box17503_3_gram478_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram478_run16.bind (run row17503Orientation.signs 8 0x219821a77296927672a5a28575a192a19781))).map Grid.toRows)
private def box17503_3_gram478_run24 : Option (Grid 11) := box17503_3_gram478_run24Rows.map Grid.ofRows
private theorem box17503_3_gram478_run24_eq : (box17503_3_gram478_run16.bind (run row17503Orientation.signs 8 0x219821a77296927672a5a28575a192a19781)) = box17503_3_gram478_run24 := by decide +kernel

private def box17503_3_gram478_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram478_run24.bind (run row17503Orientation.signs 1 0x2198))).map Grid.toRows)
private def box17503_3_gram478_run32 : Option (Grid 11) := box17503_3_gram478_run32Rows.map Grid.ofRows
private theorem box17503_3_gram478_run32_eq : (box17503_3_gram478_run24.bind (run row17503Orientation.signs 1 0x2198)) = box17503_3_gram478_run32 := by decide +kernel

private theorem box17503_3_gram478_run : box17503_3_gram476_right.bind (run row17503Orientation.signs 33 0x219821a77296927672a5a28575a192a1978182a0a98071a49184908487a174a174814081a251904184a02180215075a851a850a8918487a384a1a381a081408184a0) = box17503_3_gram478_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x219821a77296927672a5a28575a192a1978182a0a98071a49184908487a174a174814081a251904184a02180215075a851a850a8918487a384a1a381a081408184a0 box17503_3_gram478_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x219821a77296927672a5a28575a192a1978182a0a98071a49184908487a174a174814081a251904184a02180215075a851a8 box17503_3_gram478_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x219821a77296927672a5a28575a192a1978182a0a98071a49184908487a174a17481 box17503_3_gram478_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x219821a77296927672a5a28575a192a19781 box17503_3_gram478_run24_eq (box17503_3_gram478_run32_eq))))

def box17503_3_gram478 : Tree 11 := .close 33 0x219821a77296927672a5a28575a192a1978182a0a98071a49184908487a174a174814081a251904184a02180215075a851a850a8918487a384a1a381a081408184a0
private theorem box17503_3_gram478_checked : box17503_3_gram478.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram476_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram478_run (by decide +kernel)

def box17503_3_gram476 : Tree 11 := .split 4 0x408184a1a081a041 8 10 (-131618257127875) box17503_3_gram477 box17503_3_gram478
private theorem box17503_3_gram476_checked : box17503_3_gram476.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram475_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram476_run box17503_3_gram476_left_eq box17503_3_gram476_right_eq box17503_3_gram477_checked box17503_3_gram478_checked

private def box17503_3_gram479_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram475_right.bind (run row17503Orientation.signs 8 0xa0419031504354a1a98193814381408153a891a451a484a1a381))).map Grid.toRows)
private def box17503_3_gram479_run0 : Option (Grid 11) := box17503_3_gram479_run0Rows.map Grid.ofRows
private theorem box17503_3_gram479_run0_eq : (box17503_3_gram475_right.bind (run row17503Orientation.signs 8 0xa0419031504354a1a98193814381408153a891a451a484a1a381)) = box17503_3_gram479_run0 := by decide +kernel

private def box17503_3_gram479_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram479_run0.bind (run row17503Orientation.signs 5 0xa0419031504354a1a981))).map Grid.toRows)
private def box17503_3_gram479_run8 : Option (Grid 11) := box17503_3_gram479_run8Rows.map Grid.ofRows
private theorem box17503_3_gram479_run8_eq : (box17503_3_gram479_run0.bind (run row17503Orientation.signs 5 0xa0419031504354a1a981)) = box17503_3_gram479_run8 := by decide +kernel

private theorem box17503_3_gram479_run : box17503_3_gram475_right.bind (run row17503Orientation.signs 13 0xa0419031504354a1a98193814381408153a891a451a484a1a381) = box17503_3_gram479_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0xa0419031504354a1a98193814381408153a891a451a484a1a381 box17503_3_gram479_run0_eq (box17503_3_gram479_run8_eq)

private def box17503_3_gram479_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram479_run8 0 0 8 10 (-131618257127875) false).map Grid.toRows)
private def box17503_3_gram479_left : Option (Grid 11) := box17503_3_gram479_leftRows.map Grid.ofRows
private theorem box17503_3_gram479_left_eq : splitChild? row17503Orientation.signs box17503_3_gram479_run8 0 0 8 10 (-131618257127875) false = box17503_3_gram479_left := by decide +kernel

private def box17503_3_gram479_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram479_run8 0 0 8 10 (-131618257127875) true).map Grid.toRows)
private def box17503_3_gram479_right : Option (Grid 11) := box17503_3_gram479_rightRows.map Grid.ofRows
private theorem box17503_3_gram479_right_eq : splitChild? row17503Orientation.signs box17503_3_gram479_run8 0 0 8 10 (-131618257127875) true = box17503_3_gram479_right := by decide +kernel

private def box17503_3_gram480_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram479_left.bind (run row17503Orientation.signs 8 0xa21021a9a285a092a08292a1a941823191802180a2859052928182313210954354a192a193819081218091a851a850a882a590a1a981))).map Grid.toRows)
private def box17503_3_gram480_run0 : Option (Grid 11) := box17503_3_gram480_run0Rows.map Grid.ofRows
private theorem box17503_3_gram480_run0_eq : (box17503_3_gram479_left.bind (run row17503Orientation.signs 8 0xa21021a9a285a092a08292a1a941823191802180a2859052928182313210954354a192a193819081218091a851a850a882a590a1a981)) = box17503_3_gram480_run0 := by decide +kernel

private def box17503_3_gram480_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram480_run0.bind (run row17503Orientation.signs 8 0xa21021a9a285a092a08292a1a941823191802180a2859052928182313210954354a192a19381))).map Grid.toRows)
private def box17503_3_gram480_run8 : Option (Grid 11) := box17503_3_gram480_run8Rows.map Grid.ofRows
private theorem box17503_3_gram480_run8_eq : (box17503_3_gram480_run0.bind (run row17503Orientation.signs 8 0xa21021a9a285a092a08292a1a941823191802180a2859052928182313210954354a192a19381)) = box17503_3_gram480_run8 := by decide +kernel

private def box17503_3_gram480_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram480_run8.bind (run row17503Orientation.signs 8 0xa21021a9a285a092a08292a1a941823191802180a285))).map Grid.toRows)
private def box17503_3_gram480_run16 : Option (Grid 11) := box17503_3_gram480_run16Rows.map Grid.ofRows
private theorem box17503_3_gram480_run16_eq : (box17503_3_gram480_run8.bind (run row17503Orientation.signs 8 0xa21021a9a285a092a08292a1a941823191802180a285)) = box17503_3_gram480_run16 := by decide +kernel

private def box17503_3_gram480_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram480_run16.bind (run row17503Orientation.signs 3 0xa21021a9a285))).map Grid.toRows)
private def box17503_3_gram480_run24 : Option (Grid 11) := box17503_3_gram480_run24Rows.map Grid.ofRows
private theorem box17503_3_gram480_run24_eq : (box17503_3_gram480_run16.bind (run row17503Orientation.signs 3 0xa21021a9a285)) = box17503_3_gram480_run24 := by decide +kernel

private theorem box17503_3_gram480_run : box17503_3_gram479_left.bind (run row17503Orientation.signs 27 0xa21021a9a285a092a08292a1a941823191802180a2859052928182313210954354a192a193819081218091a851a850a882a590a1a981) = box17503_3_gram480_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0xa21021a9a285a092a08292a1a941823191802180a2859052928182313210954354a192a193819081218091a851a850a882a590a1a981 box17503_3_gram480_run0_eq (run_from_eq row17503Orientation.signs 8 11 0xa21021a9a285a092a08292a1a941823191802180a2859052928182313210954354a192a19381 box17503_3_gram480_run8_eq (run_from_eq row17503Orientation.signs 8 3 0xa21021a9a285a092a08292a1a941823191802180a285 box17503_3_gram480_run16_eq (box17503_3_gram480_run24_eq)))

def box17503_3_gram480 : Tree 11 := .close 27 0xa21021a9a285a092a08292a1a941823191802180a2859052928182313210954354a192a193819081218091a851a850a882a590a1a981
private theorem box17503_3_gram480_checked : box17503_3_gram480.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram479_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram480_run (by decide +kernel)

private def box17503_3_gram481_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram479_right.bind (run row17503Orientation.signs 8 0x809490a2a082905292a1a28582a0954354a14081a2512180215051a850a884a1a081))).map Grid.toRows)
private def box17503_3_gram481_run0 : Option (Grid 11) := box17503_3_gram481_run0Rows.map Grid.ofRows
private theorem box17503_3_gram481_run0_eq : (box17503_3_gram479_right.bind (run row17503Orientation.signs 8 0x809490a2a082905292a1a28582a0954354a14081a2512180215051a850a884a1a081)) = box17503_3_gram481_run0 := by decide +kernel

private def box17503_3_gram481_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram481_run0.bind (run row17503Orientation.signs 8 0x809490a2a082905292a1a28582a0954354a1))).map Grid.toRows)
private def box17503_3_gram481_run8 : Option (Grid 11) := box17503_3_gram481_run8Rows.map Grid.ofRows
private theorem box17503_3_gram481_run8_eq : (box17503_3_gram481_run0.bind (run row17503Orientation.signs 8 0x809490a2a082905292a1a28582a0954354a1)) = box17503_3_gram481_run8 := by decide +kernel

private def box17503_3_gram481_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram481_run8.bind (run row17503Orientation.signs 1 0x8094))).map Grid.toRows)
private def box17503_3_gram481_run16 : Option (Grid 11) := box17503_3_gram481_run16Rows.map Grid.ofRows
private theorem box17503_3_gram481_run16_eq : (box17503_3_gram481_run8.bind (run row17503Orientation.signs 1 0x8094)) = box17503_3_gram481_run16 := by decide +kernel

private theorem box17503_3_gram481_run : box17503_3_gram479_right.bind (run row17503Orientation.signs 17 0x809490a2a082905292a1a28582a0954354a14081a2512180215051a850a884a1a081) = box17503_3_gram481_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x809490a2a082905292a1a28582a0954354a14081a2512180215051a850a884a1a081 box17503_3_gram481_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x809490a2a082905292a1a28582a0954354a1 box17503_3_gram481_run8_eq (box17503_3_gram481_run16_eq))

def box17503_3_gram481 : Tree 11 := .close 17 0x809490a2a082905292a1a28582a0954354a14081a2512180215051a850a884a1a081
private theorem box17503_3_gram481_checked : box17503_3_gram481.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram479_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram481_run (by decide +kernel)

def box17503_3_gram479 : Tree 11 := .split 13 0xa0419031504354a1a98193814381408153a891a451a484a1a381 8 10 (-131618257127875) box17503_3_gram480 box17503_3_gram481
private theorem box17503_3_gram479_checked : box17503_3_gram479.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram475_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram479_run box17503_3_gram479_left_eq box17503_3_gram479_right_eq box17503_3_gram480_checked box17503_3_gram481_checked

def box17503_3_gram475 : Tree 11 := .split 3 0x408184a18031 1 10 (131618257127873) box17503_3_gram476 box17503_3_gram479
private theorem box17503_3_gram475_checked : box17503_3_gram475.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram474_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram475_run box17503_3_gram475_left_eq box17503_3_gram475_right_eq box17503_3_gram476_checked box17503_3_gram479_checked

private def box17503_3_gram482_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram474_right.bind (run row17503Orientation.signs 1 0x9381))).map Grid.toRows)
private def box17503_3_gram482_run0 : Option (Grid 11) := box17503_3_gram482_run0Rows.map Grid.ofRows
private theorem box17503_3_gram482_run0_eq : (box17503_3_gram474_right.bind (run row17503Orientation.signs 1 0x9381)) = box17503_3_gram482_run0 := by decide +kernel

private theorem box17503_3_gram482_run : box17503_3_gram474_right.bind (run row17503Orientation.signs 1 0x9381) = box17503_3_gram482_run0 :=
  box17503_3_gram482_run0_eq

private def box17503_3_gram482_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram482_run0 0 0 1 10 (131618257127873) false).map Grid.toRows)
private def box17503_3_gram482_left : Option (Grid 11) := box17503_3_gram482_leftRows.map Grid.ofRows
private theorem box17503_3_gram482_left_eq : splitChild? row17503Orientation.signs box17503_3_gram482_run0 0 0 1 10 (131618257127873) false = box17503_3_gram482_left := by decide +kernel

private def box17503_3_gram482_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram482_run0 0 0 1 10 (131618257127873) true).map Grid.toRows)
private def box17503_3_gram482_right : Option (Grid 11) := box17503_3_gram482_rightRows.map Grid.ofRows
private theorem box17503_3_gram482_right_eq : splitChild? row17503Orientation.signs box17503_3_gram482_run0 0 0 1 10 (131618257127873) true = box17503_3_gram482_right := by decide +kernel

private def box17503_3_gram483_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram482_left.bind (run row17503Orientation.signs 1 0x40a1))).map Grid.toRows)
private def box17503_3_gram483_run0 : Option (Grid 11) := box17503_3_gram483_run0Rows.map Grid.ofRows
private theorem box17503_3_gram483_run0_eq : (box17503_3_gram482_left.bind (run row17503Orientation.signs 1 0x40a1)) = box17503_3_gram483_run0 := by decide +kernel

private theorem box17503_3_gram483_run : box17503_3_gram482_left.bind (run row17503Orientation.signs 1 0x40a1) = box17503_3_gram483_run0 :=
  box17503_3_gram483_run0_eq

private def box17503_3_gram483_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram483_run0 0 0 8 10 (-131618257127875) false).map Grid.toRows)
private def box17503_3_gram483_left : Option (Grid 11) := box17503_3_gram483_leftRows.map Grid.ofRows
private theorem box17503_3_gram483_left_eq : splitChild? row17503Orientation.signs box17503_3_gram483_run0 0 0 8 10 (-131618257127875) false = box17503_3_gram483_left := by decide +kernel

private def box17503_3_gram483_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram483_run0 0 0 8 10 (-131618257127875) true).map Grid.toRows)
private def box17503_3_gram483_right : Option (Grid 11) := box17503_3_gram483_rightRows.map Grid.ofRows
private theorem box17503_3_gram483_right_eq : splitChild? row17503Orientation.signs box17503_3_gram483_run0 0 0 8 10 (-131618257127875) true = box17503_3_gram483_right := by decide +kernel

private def box17503_3_gram484_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram483_left.bind (run row17503Orientation.signs 8 0x745353a8504354a14381a371903175a853a891a851a882a5718387a184a1))).map Grid.toRows)
private def box17503_3_gram484_run0 : Option (Grid 11) := box17503_3_gram484_run0Rows.map Grid.ofRows
private theorem box17503_3_gram484_run0_eq : (box17503_3_gram483_left.bind (run row17503Orientation.signs 8 0x745353a8504354a14381a371903175a853a891a851a882a5718387a184a1)) = box17503_3_gram484_run0 := by decide +kernel

private def box17503_3_gram484_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram484_run0.bind (run row17503Orientation.signs 7 0x745353a8504354a14381a3719031))).map Grid.toRows)
private def box17503_3_gram484_run8 : Option (Grid 11) := box17503_3_gram484_run8Rows.map Grid.ofRows
private theorem box17503_3_gram484_run8_eq : (box17503_3_gram484_run0.bind (run row17503Orientation.signs 7 0x745353a8504354a14381a3719031)) = box17503_3_gram484_run8 := by decide +kernel

private theorem box17503_3_gram484_run : box17503_3_gram483_left.bind (run row17503Orientation.signs 15 0x745353a8504354a14381a371903175a853a891a851a882a5718387a184a1) = box17503_3_gram484_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x745353a8504354a14381a371903175a853a891a851a882a5718387a184a1 box17503_3_gram484_run0_eq (box17503_3_gram484_run8_eq)

private def box17503_3_gram484_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram484_run8 0 0 1 8 (133703210831663) false).map Grid.toRows)
private def box17503_3_gram484_left : Option (Grid 11) := box17503_3_gram484_leftRows.map Grid.ofRows
private theorem box17503_3_gram484_left_eq : splitChild? row17503Orientation.signs box17503_3_gram484_run8 0 0 1 8 (133703210831663) false = box17503_3_gram484_left := by decide +kernel

private def box17503_3_gram484_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram484_run8 0 0 1 8 (133703210831663) true).map Grid.toRows)
private def box17503_3_gram484_right : Option (Grid 11) := box17503_3_gram484_rightRows.map Grid.ofRows
private theorem box17503_3_gram484_right_eq : splitChild? row17503Orientation.signs box17503_3_gram484_run8 0 0 1 8 (133703210831663) true = box17503_3_gram484_right := by decide +kernel

private def box17503_3_gram485_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram484_left.bind (run row17503Orientation.signs 8 0xa052a291a271a94191802130321032a850a8729692767183905297a187a192a172a1a081a2518231a9802180215051a850a8519871a47183a083954387a174a17481a3819381a08190818031))).map Grid.toRows)
private def box17503_3_gram485_run0 : Option (Grid 11) := box17503_3_gram485_run0Rows.map Grid.ofRows
private theorem box17503_3_gram485_run0_eq : (box17503_3_gram484_left.bind (run row17503Orientation.signs 8 0xa052a291a271a94191802130321032a850a8729692767183905297a187a192a172a1a081a2518231a9802180215051a850a8519871a47183a083954387a174a17481a3819381a08190818031)) = box17503_3_gram485_run0 := by decide +kernel

private def box17503_3_gram485_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram485_run0.bind (run row17503Orientation.signs 8 0xa052a291a271a94191802130321032a850a8729692767183905297a187a192a172a1a081a2518231a9802180215051a850a8519871a47183a0839543))).map Grid.toRows)
private def box17503_3_gram485_run8 : Option (Grid 11) := box17503_3_gram485_run8Rows.map Grid.ofRows
private theorem box17503_3_gram485_run8_eq : (box17503_3_gram485_run0.bind (run row17503Orientation.signs 8 0xa052a291a271a94191802130321032a850a8729692767183905297a187a192a172a1a081a2518231a9802180215051a850a8519871a47183a0839543)) = box17503_3_gram485_run8 := by decide +kernel

private def box17503_3_gram485_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram485_run8.bind (run row17503Orientation.signs 8 0xa052a291a271a94191802130321032a850a8729692767183905297a187a192a172a1a081a2518231a9802180))).map Grid.toRows)
private def box17503_3_gram485_run16 : Option (Grid 11) := box17503_3_gram485_run16Rows.map Grid.ofRows
private theorem box17503_3_gram485_run16_eq : (box17503_3_gram485_run8.bind (run row17503Orientation.signs 8 0xa052a291a271a94191802130321032a850a8729692767183905297a187a192a172a1a081a2518231a9802180)) = box17503_3_gram485_run16 := by decide +kernel

private def box17503_3_gram485_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram485_run16.bind (run row17503Orientation.signs 8 0xa052a291a271a94191802130321032a850a8729692767183905297a1))).map Grid.toRows)
private def box17503_3_gram485_run24 : Option (Grid 11) := box17503_3_gram485_run24Rows.map Grid.ofRows
private theorem box17503_3_gram485_run24_eq : (box17503_3_gram485_run16.bind (run row17503Orientation.signs 8 0xa052a291a271a94191802130321032a850a8729692767183905297a1)) = box17503_3_gram485_run24 := by decide +kernel

private def box17503_3_gram485_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram485_run24.bind (run row17503Orientation.signs 6 0xa052a291a271a94191802130))).map Grid.toRows)
private def box17503_3_gram485_run32 : Option (Grid 11) := box17503_3_gram485_run32Rows.map Grid.ofRows
private theorem box17503_3_gram485_run32_eq : (box17503_3_gram485_run24.bind (run row17503Orientation.signs 6 0xa052a291a271a94191802130)) = box17503_3_gram485_run32 := by decide +kernel

private theorem box17503_3_gram485_run : box17503_3_gram484_left.bind (run row17503Orientation.signs 38 0xa052a291a271a94191802130321032a850a8729692767183905297a187a192a172a1a081a2518231a9802180215051a850a8519871a47183a083954387a174a17481a3819381a08190818031) = box17503_3_gram485_run32 :=
  run_from_eq row17503Orientation.signs 8 30 0xa052a291a271a94191802130321032a850a8729692767183905297a187a192a172a1a081a2518231a9802180215051a850a8519871a47183a083954387a174a17481a3819381a08190818031 box17503_3_gram485_run0_eq (run_from_eq row17503Orientation.signs 8 22 0xa052a291a271a94191802130321032a850a8729692767183905297a187a192a172a1a081a2518231a9802180215051a850a8519871a47183a0839543 box17503_3_gram485_run8_eq (run_from_eq row17503Orientation.signs 8 14 0xa052a291a271a94191802130321032a850a8729692767183905297a187a192a172a1a081a2518231a9802180 box17503_3_gram485_run16_eq (run_from_eq row17503Orientation.signs 8 6 0xa052a291a271a94191802130321032a850a8729692767183905297a1 box17503_3_gram485_run24_eq (box17503_3_gram485_run32_eq))))

def box17503_3_gram485 : Tree 11 := .close 38 0xa052a291a271a94191802130321032a850a8729692767183905297a187a192a172a1a081a2518231a9802180215051a850a8519871a47183a083954387a174a17481a3819381a08190818031
private theorem box17503_3_gram485_checked : box17503_3_gram485.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram484_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram485_run (by decide +kernel)

private def box17503_3_gram486_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram484_right.bind (run row17503Orientation.signs 8 0x321032a921989276a2517251519871a4954397a175a174a154a192a19381a94191a851a851987183954387a1a38193814381))).map Grid.toRows)
private def box17503_3_gram486_run0 : Option (Grid 11) := box17503_3_gram486_run0Rows.map Grid.ofRows
private theorem box17503_3_gram486_run0_eq : (box17503_3_gram484_right.bind (run row17503Orientation.signs 8 0x321032a921989276a2517251519871a4954397a175a174a154a192a19381a94191a851a851987183954387a1a38193814381)) = box17503_3_gram486_run0 := by decide +kernel

private def box17503_3_gram486_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram486_run0.bind (run row17503Orientation.signs 8 0x321032a921989276a2517251519871a4954397a175a174a154a192a19381a94191a8))).map Grid.toRows)
private def box17503_3_gram486_run8 : Option (Grid 11) := box17503_3_gram486_run8Rows.map Grid.ofRows
private theorem box17503_3_gram486_run8_eq : (box17503_3_gram486_run0.bind (run row17503Orientation.signs 8 0x321032a921989276a2517251519871a4954397a175a174a154a192a19381a94191a8)) = box17503_3_gram486_run8 := by decide +kernel

private def box17503_3_gram486_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram486_run8.bind (run row17503Orientation.signs 8 0x321032a921989276a2517251519871a49543))).map Grid.toRows)
private def box17503_3_gram486_run16 : Option (Grid 11) := box17503_3_gram486_run16Rows.map Grid.ofRows
private theorem box17503_3_gram486_run16_eq : (box17503_3_gram486_run8.bind (run row17503Orientation.signs 8 0x321032a921989276a2517251519871a49543)) = box17503_3_gram486_run16 := by decide +kernel

private def box17503_3_gram486_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram486_run16.bind (run row17503Orientation.signs 1 0x3210))).map Grid.toRows)
private def box17503_3_gram486_run24 : Option (Grid 11) := box17503_3_gram486_run24Rows.map Grid.ofRows
private theorem box17503_3_gram486_run24_eq : (box17503_3_gram486_run16.bind (run row17503Orientation.signs 1 0x3210)) = box17503_3_gram486_run24 := by decide +kernel

private theorem box17503_3_gram486_run : box17503_3_gram484_right.bind (run row17503Orientation.signs 25 0x321032a921989276a2517251519871a4954397a175a174a154a192a19381a94191a851a851987183954387a1a38193814381) = box17503_3_gram486_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x321032a921989276a2517251519871a4954397a175a174a154a192a19381a94191a851a851987183954387a1a38193814381 box17503_3_gram486_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x321032a921989276a2517251519871a4954397a175a174a154a192a19381a94191a8 box17503_3_gram486_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x321032a921989276a2517251519871a49543 box17503_3_gram486_run16_eq (box17503_3_gram486_run24_eq)))

def box17503_3_gram486 : Tree 11 := .close 25 0x321032a921989276a2517251519871a4954397a175a174a154a192a19381a94191a851a851987183954387a1a38193814381
private theorem box17503_3_gram486_checked : box17503_3_gram486.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram484_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram486_run (by decide +kernel)

def box17503_3_gram484 : Tree 11 := .split 15 0x745353a8504354a14381a371903175a853a891a851a882a5718387a184a1 1 8 (133703210831663) box17503_3_gram485 box17503_3_gram486
private theorem box17503_3_gram484_checked : box17503_3_gram484.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram483_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram484_run box17503_3_gram484_left_eq box17503_3_gram484_right_eq box17503_3_gram485_checked box17503_3_gram486_checked

private def box17503_3_gram487_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram483_right.bind (run row17503Orientation.signs 7 0x54a1a031903153a891a851a8a381))).map Grid.toRows)
private def box17503_3_gram487_run0 : Option (Grid 11) := box17503_3_gram487_run0Rows.map Grid.ofRows
private theorem box17503_3_gram487_run0_eq : (box17503_3_gram483_right.bind (run row17503Orientation.signs 7 0x54a1a031903153a891a851a8a381)) = box17503_3_gram487_run0 := by decide +kernel

private theorem box17503_3_gram487_run : box17503_3_gram483_right.bind (run row17503Orientation.signs 7 0x54a1a031903153a891a851a8a381) = box17503_3_gram487_run0 :=
  box17503_3_gram487_run0_eq

private def box17503_3_gram487_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram487_run0 0 0 1 8 (133703210831663) false).map Grid.toRows)
private def box17503_3_gram487_left : Option (Grid 11) := box17503_3_gram487_leftRows.map Grid.ofRows
private theorem box17503_3_gram487_left_eq : splitChild? row17503Orientation.signs box17503_3_gram487_run0 0 0 1 8 (133703210831663) false = box17503_3_gram487_left := by decide +kernel

private def box17503_3_gram487_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram487_run0 0 0 1 8 (133703210831663) true).map Grid.toRows)
private def box17503_3_gram487_right : Option (Grid 11) := box17503_3_gram487_rightRows.map Grid.ofRows
private theorem box17503_3_gram487_right_eq : splitChild? row17503Orientation.signs box17503_3_gram487_run0 0 0 1 8 (133703210831663) true = box17503_3_gram487_right := by decide +kernel

private def box17503_3_gram488_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram487_left.bind (run row17503Orientation.signs 8 0xa941a92191802130a920321021a932a8a985a285a9439543905254a192a14381a25182a0a9802180a250215051a850a89084954384a140a1a38193814381a0818031))).map Grid.toRows)
private def box17503_3_gram488_run0 : Option (Grid 11) := box17503_3_gram488_run0Rows.map Grid.ofRows
private theorem box17503_3_gram488_run0_eq : (box17503_3_gram487_left.bind (run row17503Orientation.signs 8 0xa941a92191802130a920321021a932a8a985a285a9439543905254a192a14381a25182a0a9802180a250215051a850a89084954384a140a1a38193814381a0818031)) = box17503_3_gram488_run0 := by decide +kernel

private def box17503_3_gram488_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram488_run0.bind (run row17503Orientation.signs 8 0xa941a92191802130a920321021a932a8a985a285a9439543905254a192a14381a25182a0a9802180a250215051a850a89084))).map Grid.toRows)
private def box17503_3_gram488_run8 : Option (Grid 11) := box17503_3_gram488_run8Rows.map Grid.ofRows
private theorem box17503_3_gram488_run8_eq : (box17503_3_gram488_run0.bind (run row17503Orientation.signs 8 0xa941a92191802130a920321021a932a8a985a285a9439543905254a192a14381a25182a0a9802180a250215051a850a89084)) = box17503_3_gram488_run8 := by decide +kernel

private def box17503_3_gram488_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram488_run8.bind (run row17503Orientation.signs 8 0xa941a92191802130a920321021a932a8a985a285a9439543905254a192a14381a251))).map Grid.toRows)
private def box17503_3_gram488_run16 : Option (Grid 11) := box17503_3_gram488_run16Rows.map Grid.ofRows
private theorem box17503_3_gram488_run16_eq : (box17503_3_gram488_run8.bind (run row17503Orientation.signs 8 0xa941a92191802130a920321021a932a8a985a285a9439543905254a192a14381a251)) = box17503_3_gram488_run16 := by decide +kernel

private def box17503_3_gram488_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram488_run16.bind (run row17503Orientation.signs 8 0xa941a92191802130a920321021a932a8a985))).map Grid.toRows)
private def box17503_3_gram488_run24 : Option (Grid 11) := box17503_3_gram488_run24Rows.map Grid.ofRows
private theorem box17503_3_gram488_run24_eq : (box17503_3_gram488_run16.bind (run row17503Orientation.signs 8 0xa941a92191802130a920321021a932a8a985)) = box17503_3_gram488_run24 := by decide +kernel

private def box17503_3_gram488_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram488_run24.bind (run row17503Orientation.signs 1 0xa941))).map Grid.toRows)
private def box17503_3_gram488_run32 : Option (Grid 11) := box17503_3_gram488_run32Rows.map Grid.ofRows
private theorem box17503_3_gram488_run32_eq : (box17503_3_gram488_run24.bind (run row17503Orientation.signs 1 0xa941)) = box17503_3_gram488_run32 := by decide +kernel

private theorem box17503_3_gram488_run : box17503_3_gram487_left.bind (run row17503Orientation.signs 33 0xa941a92191802130a920321021a932a8a985a285a9439543905254a192a14381a25182a0a9802180a250215051a850a89084954384a140a1a38193814381a0818031) = box17503_3_gram488_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0xa941a92191802130a920321021a932a8a985a285a9439543905254a192a14381a25182a0a9802180a250215051a850a89084954384a140a1a38193814381a0818031 box17503_3_gram488_run0_eq (run_from_eq row17503Orientation.signs 8 17 0xa941a92191802130a920321021a932a8a985a285a9439543905254a192a14381a25182a0a9802180a250215051a850a89084 box17503_3_gram488_run8_eq (run_from_eq row17503Orientation.signs 8 9 0xa941a92191802130a920321021a932a8a985a285a9439543905254a192a14381a251 box17503_3_gram488_run16_eq (run_from_eq row17503Orientation.signs 8 1 0xa941a92191802130a920321021a932a8a985 box17503_3_gram488_run24_eq (box17503_3_gram488_run32_eq))))

def box17503_3_gram488 : Tree 11 := .close 33 0xa941a92191802130a920321021a932a8a985a285a9439543905254a192a14381a25182a0a9802180a250215051a850a89084954384a140a1a38193814381a0818031
private theorem box17503_3_gram488_checked : box17503_3_gram488.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram487_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram488_run (by decide +kernel)

private def box17503_3_gram489_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram487_right.bind (run row17503Orientation.signs 8 0x2176619464536592637292a1725121306120321032a87296a2859543605297a175a154a192a14381a251a94182a0215075a853a891a851a850a8718387a184a1a381a0818031))).map Grid.toRows)
private def box17503_3_gram489_run0 : Option (Grid 11) := box17503_3_gram489_run0Rows.map Grid.ofRows
private theorem box17503_3_gram489_run0_eq : (box17503_3_gram487_right.bind (run row17503Orientation.signs 8 0x2176619464536592637292a1725121306120321032a87296a2859543605297a175a154a192a14381a251a94182a0215075a853a891a851a850a8718387a184a1a381a0818031)) = box17503_3_gram489_run0 := by decide +kernel

private def box17503_3_gram489_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram489_run0.bind (run row17503Orientation.signs 8 0x2176619464536592637292a1725121306120321032a87296a2859543605297a175a154a192a14381a251a94182a0215075a853a891a8))).map Grid.toRows)
private def box17503_3_gram489_run8 : Option (Grid 11) := box17503_3_gram489_run8Rows.map Grid.ofRows
private theorem box17503_3_gram489_run8_eq : (box17503_3_gram489_run0.bind (run row17503Orientation.signs 8 0x2176619464536592637292a1725121306120321032a87296a2859543605297a175a154a192a14381a251a94182a0215075a853a891a8)) = box17503_3_gram489_run8 := by decide +kernel

private def box17503_3_gram489_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram489_run8.bind (run row17503Orientation.signs 8 0x2176619464536592637292a1725121306120321032a87296a2859543605297a175a154a192a1))).map Grid.toRows)
private def box17503_3_gram489_run16 : Option (Grid 11) := box17503_3_gram489_run16Rows.map Grid.ofRows
private theorem box17503_3_gram489_run16_eq : (box17503_3_gram489_run8.bind (run row17503Orientation.signs 8 0x2176619464536592637292a1725121306120321032a87296a2859543605297a175a154a192a1)) = box17503_3_gram489_run16 := by decide +kernel

private def box17503_3_gram489_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram489_run16.bind (run row17503Orientation.signs 8 0x2176619464536592637292a1725121306120321032a8))).map Grid.toRows)
private def box17503_3_gram489_run24 : Option (Grid 11) := box17503_3_gram489_run24Rows.map Grid.ofRows
private theorem box17503_3_gram489_run24_eq : (box17503_3_gram489_run16.bind (run row17503Orientation.signs 8 0x2176619464536592637292a1725121306120321032a8)) = box17503_3_gram489_run24 := by decide +kernel

private def box17503_3_gram489_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram489_run24.bind (run row17503Orientation.signs 3 0x217661946453))).map Grid.toRows)
private def box17503_3_gram489_run32 : Option (Grid 11) := box17503_3_gram489_run32Rows.map Grid.ofRows
private theorem box17503_3_gram489_run32_eq : (box17503_3_gram489_run24.bind (run row17503Orientation.signs 3 0x217661946453)) = box17503_3_gram489_run32 := by decide +kernel

private theorem box17503_3_gram489_run : box17503_3_gram487_right.bind (run row17503Orientation.signs 35 0x2176619464536592637292a1725121306120321032a87296a2859543605297a175a154a192a14381a251a94182a0215075a853a891a851a850a8718387a184a1a381a0818031) = box17503_3_gram489_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0x2176619464536592637292a1725121306120321032a87296a2859543605297a175a154a192a14381a251a94182a0215075a853a891a851a850a8718387a184a1a381a0818031 box17503_3_gram489_run0_eq (run_from_eq row17503Orientation.signs 8 19 0x2176619464536592637292a1725121306120321032a87296a2859543605297a175a154a192a14381a251a94182a0215075a853a891a8 box17503_3_gram489_run8_eq (run_from_eq row17503Orientation.signs 8 11 0x2176619464536592637292a1725121306120321032a87296a2859543605297a175a154a192a1 box17503_3_gram489_run16_eq (run_from_eq row17503Orientation.signs 8 3 0x2176619464536592637292a1725121306120321032a8 box17503_3_gram489_run24_eq (box17503_3_gram489_run32_eq))))

def box17503_3_gram489 : Tree 11 := .close 35 0x2176619464536592637292a1725121306120321032a87296a2859543605297a175a154a192a14381a251a94182a0215075a853a891a851a850a8718387a184a1a381a0818031
private theorem box17503_3_gram489_checked : box17503_3_gram489.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram487_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram489_run (by decide +kernel)

def box17503_3_gram487 : Tree 11 := .split 7 0x54a1a031903153a891a851a8a381 1 8 (133703210831663) box17503_3_gram488 box17503_3_gram489
private theorem box17503_3_gram487_checked : box17503_3_gram487.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram483_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram487_run box17503_3_gram487_left_eq box17503_3_gram487_right_eq box17503_3_gram488_checked box17503_3_gram489_checked

def box17503_3_gram483 : Tree 11 := .split 1 0x40a1 8 10 (-131618257127875) box17503_3_gram484 box17503_3_gram487
private theorem box17503_3_gram483_checked : box17503_3_gram483.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram482_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram483_run box17503_3_gram483_left_eq box17503_3_gram483_right_eq box17503_3_gram484_checked box17503_3_gram487_checked

private def box17503_3_gram490_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram482_right.bind (run row17503Orientation.signs 8 0x504353a854a1438151a891a484a140a1a081a371))).map Grid.toRows)
private def box17503_3_gram490_run0 : Option (Grid 11) := box17503_3_gram490_run0Rows.map Grid.ofRows
private theorem box17503_3_gram490_run0_eq : (box17503_3_gram482_right.bind (run row17503Orientation.signs 8 0x504353a854a1438151a891a484a140a1a081a371)) = box17503_3_gram490_run0 := by decide +kernel

private def box17503_3_gram490_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram490_run0.bind (run row17503Orientation.signs 2 0x504353a8))).map Grid.toRows)
private def box17503_3_gram490_run8 : Option (Grid 11) := box17503_3_gram490_run8Rows.map Grid.ofRows
private theorem box17503_3_gram490_run8_eq : (box17503_3_gram490_run0.bind (run row17503Orientation.signs 2 0x504353a8)) = box17503_3_gram490_run8 := by decide +kernel

private theorem box17503_3_gram490_run : box17503_3_gram482_right.bind (run row17503Orientation.signs 10 0x504353a854a1438151a891a484a140a1a081a371) = box17503_3_gram490_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x504353a854a1438151a891a484a140a1a081a371 box17503_3_gram490_run0_eq (box17503_3_gram490_run8_eq)

private def box17503_3_gram490_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram490_run8 0 0 8 10 (-131618257127875) false).map Grid.toRows)
private def box17503_3_gram490_left : Option (Grid 11) := box17503_3_gram490_leftRows.map Grid.ofRows
private theorem box17503_3_gram490_left_eq : splitChild? row17503Orientation.signs box17503_3_gram490_run8 0 0 8 10 (-131618257127875) false = box17503_3_gram490_left := by decide +kernel

private def box17503_3_gram490_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram490_run8 0 0 8 10 (-131618257127875) true).map Grid.toRows)
private def box17503_3_gram490_right : Option (Grid 11) := box17503_3_gram490_rightRows.map Grid.ofRows
private theorem box17503_3_gram490_right_eq : splitChild? row17503Orientation.signs box17503_3_gram490_run8 0 0 8 10 (-131618257127875) true = box17503_3_gram490_right := by decide +kernel

private def box17503_3_gram491_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram490_left.bind (run row17503Orientation.signs 8 0x312032a992762176615265717251619475a1519864a795a397a174a19381a371a94153a891a87483718387a1))).map Grid.toRows)
private def box17503_3_gram491_run0 : Option (Grid 11) := box17503_3_gram491_run0Rows.map Grid.ofRows
private theorem box17503_3_gram491_run0_eq : (box17503_3_gram490_left.bind (run row17503Orientation.signs 8 0x312032a992762176615265717251619475a1519864a795a397a174a19381a371a94153a891a87483718387a1)) = box17503_3_gram491_run0 := by decide +kernel

private def box17503_3_gram491_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram491_run0.bind (run row17503Orientation.signs 8 0x312032a992762176615265717251619475a1519864a795a397a174a1))).map Grid.toRows)
private def box17503_3_gram491_run8 : Option (Grid 11) := box17503_3_gram491_run8Rows.map Grid.ofRows
private theorem box17503_3_gram491_run8_eq : (box17503_3_gram491_run0.bind (run row17503Orientation.signs 8 0x312032a992762176615265717251619475a1519864a795a397a174a1)) = box17503_3_gram491_run8 := by decide +kernel

private def box17503_3_gram491_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram491_run8.bind (run row17503Orientation.signs 6 0x312032a99276217661526571))).map Grid.toRows)
private def box17503_3_gram491_run16 : Option (Grid 11) := box17503_3_gram491_run16Rows.map Grid.ofRows
private theorem box17503_3_gram491_run16_eq : (box17503_3_gram491_run8.bind (run row17503Orientation.signs 6 0x312032a99276217661526571)) = box17503_3_gram491_run16 := by decide +kernel

private theorem box17503_3_gram491_run : box17503_3_gram490_left.bind (run row17503Orientation.signs 22 0x312032a992762176615265717251619475a1519864a795a397a174a19381a371a94153a891a87483718387a1) = box17503_3_gram491_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x312032a992762176615265717251619475a1519864a795a397a174a19381a371a94153a891a87483718387a1 box17503_3_gram491_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x312032a992762176615265717251619475a1519864a795a397a174a1 box17503_3_gram491_run8_eq (box17503_3_gram491_run16_eq))

def box17503_3_gram491 : Tree 11 := .close 22 0x312032a992762176615265717251619475a1519864a795a397a174a19381a371a94153a891a87483718387a1
private theorem box17503_3_gram491_checked : box17503_3_gram491.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram490_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram491_run (by decide +kernel)

private def box17503_3_gram492_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram490_right.bind (run row17503Orientation.signs 4 0x54a153a891a851a8))).map Grid.toRows)
private def box17503_3_gram492_run0 : Option (Grid 11) := box17503_3_gram492_run0Rows.map Grid.ofRows
private theorem box17503_3_gram492_run0_eq : (box17503_3_gram490_right.bind (run row17503Orientation.signs 4 0x54a153a891a851a8)) = box17503_3_gram492_run0 := by decide +kernel

private theorem box17503_3_gram492_run : box17503_3_gram490_right.bind (run row17503Orientation.signs 4 0x54a153a891a851a8) = box17503_3_gram492_run0 :=
  box17503_3_gram492_run0_eq

private def box17503_3_gram492_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram492_run0 0 0 1 8 (133703210831663) false).map Grid.toRows)
private def box17503_3_gram492_left : Option (Grid 11) := box17503_3_gram492_leftRows.map Grid.ofRows
private theorem box17503_3_gram492_left_eq : splitChild? row17503Orientation.signs box17503_3_gram492_run0 0 0 1 8 (133703210831663) false = box17503_3_gram492_left := by decide +kernel

private def box17503_3_gram492_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram492_run0 0 0 1 8 (133703210831663) true).map Grid.toRows)
private def box17503_3_gram492_right : Option (Grid 11) := box17503_3_gram492_rightRows.map Grid.ofRows
private theorem box17503_3_gram492_right_eq : splitChild? row17503Orientation.signs box17503_3_gram492_run0 0 0 1 8 (133703210831663) true = box17503_3_gram492_right := by decide +kernel

private def box17503_3_gram493_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram492_left.bind (run row17503Orientation.signs 8 0x21a7219772969276a28597a491a4976292a1a251725182a021802150a9859543504375a174a154a174814381a081408175a853a851a851987183a083954387a184a1a38193818031))).map Grid.toRows)
private def box17503_3_gram493_run0 : Option (Grid 11) := box17503_3_gram493_run0Rows.map Grid.ofRows
private theorem box17503_3_gram493_run0_eq : (box17503_3_gram492_left.bind (run row17503Orientation.signs 8 0x21a7219772969276a28597a491a4976292a1a251725182a021802150a9859543504375a174a154a174814381a081408175a853a851a851987183a083954387a184a1a38193818031)) = box17503_3_gram493_run0 := by decide +kernel

private def box17503_3_gram493_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram493_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276a28597a491a4976292a1a251725182a021802150a9859543504375a174a154a174814381a081408175a853a851a85198))).map Grid.toRows)
private def box17503_3_gram493_run8 : Option (Grid 11) := box17503_3_gram493_run8Rows.map Grid.ofRows
private theorem box17503_3_gram493_run8_eq : (box17503_3_gram493_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276a28597a491a4976292a1a251725182a021802150a9859543504375a174a154a174814381a081408175a853a851a85198)) = box17503_3_gram493_run8 := by decide +kernel

private def box17503_3_gram493_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram493_run8.bind (run row17503Orientation.signs 8 0x21a7219772969276a28597a491a4976292a1a251725182a021802150a9859543504375a174a154a1))).map Grid.toRows)
private def box17503_3_gram493_run16 : Option (Grid 11) := box17503_3_gram493_run16Rows.map Grid.ofRows
private theorem box17503_3_gram493_run16_eq : (box17503_3_gram493_run8.bind (run row17503Orientation.signs 8 0x21a7219772969276a28597a491a4976292a1a251725182a021802150a9859543504375a174a154a1)) = box17503_3_gram493_run16 := by decide +kernel

private def box17503_3_gram493_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram493_run16.bind (run row17503Orientation.signs 8 0x21a7219772969276a28597a491a4976292a1a251725182a0))).map Grid.toRows)
private def box17503_3_gram493_run24 : Option (Grid 11) := box17503_3_gram493_run24Rows.map Grid.ofRows
private theorem box17503_3_gram493_run24_eq : (box17503_3_gram493_run16.bind (run row17503Orientation.signs 8 0x21a7219772969276a28597a491a4976292a1a251725182a0)) = box17503_3_gram493_run24 := by decide +kernel

private def box17503_3_gram493_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram493_run24.bind (run row17503Orientation.signs 4 0x21a7219772969276))).map Grid.toRows)
private def box17503_3_gram493_run32 : Option (Grid 11) := box17503_3_gram493_run32Rows.map Grid.ofRows
private theorem box17503_3_gram493_run32_eq : (box17503_3_gram493_run24.bind (run row17503Orientation.signs 4 0x21a7219772969276)) = box17503_3_gram493_run32 := by decide +kernel

private theorem box17503_3_gram493_run : box17503_3_gram492_left.bind (run row17503Orientation.signs 36 0x21a7219772969276a28597a491a4976292a1a251725182a021802150a9859543504375a174a154a174814381a081408175a853a851a851987183a083954387a184a1a38193818031) = box17503_3_gram493_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0x21a7219772969276a28597a491a4976292a1a251725182a021802150a9859543504375a174a154a174814381a081408175a853a851a851987183a083954387a184a1a38193818031 box17503_3_gram493_run0_eq (run_from_eq row17503Orientation.signs 8 20 0x21a7219772969276a28597a491a4976292a1a251725182a021802150a9859543504375a174a154a174814381a081408175a853a851a85198 box17503_3_gram493_run8_eq (run_from_eq row17503Orientation.signs 8 12 0x21a7219772969276a28597a491a4976292a1a251725182a021802150a9859543504375a174a154a1 box17503_3_gram493_run16_eq (run_from_eq row17503Orientation.signs 8 4 0x21a7219772969276a28597a491a4976292a1a251725182a0 box17503_3_gram493_run24_eq (box17503_3_gram493_run32_eq))))

def box17503_3_gram493 : Tree 11 := .close 36 0x21a7219772969276a28597a491a4976292a1a251725182a021802150a9859543504375a174a154a174814381a081408175a853a851a851987183a083954387a184a1a38193818031
private theorem box17503_3_gram493_checked : box17503_3_gram493.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram492_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram493_run (by decide +kernel)

private def box17503_3_gram494_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram492_right.bind (run row17503Orientation.signs 8 0x21977296927697a491a4976292a1a2517251215051987296a985954397a175a174a154a192a191a851a850a8519895a37483718387a184a1a981a3819381a0818031))).map Grid.toRows)
private def box17503_3_gram494_run0 : Option (Grid 11) := box17503_3_gram494_run0Rows.map Grid.ofRows
private theorem box17503_3_gram494_run0_eq : (box17503_3_gram492_right.bind (run row17503Orientation.signs 8 0x21977296927697a491a4976292a1a2517251215051987296a985954397a175a174a154a192a191a851a850a8519895a37483718387a184a1a981a3819381a0818031)) = box17503_3_gram494_run0 := by decide +kernel

private def box17503_3_gram494_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram494_run0.bind (run row17503Orientation.signs 8 0x21977296927697a491a4976292a1a2517251215051987296a985954397a175a174a154a192a191a851a850a8519895a37483))).map Grid.toRows)
private def box17503_3_gram494_run8 : Option (Grid 11) := box17503_3_gram494_run8Rows.map Grid.ofRows
private theorem box17503_3_gram494_run8_eq : (box17503_3_gram494_run0.bind (run row17503Orientation.signs 8 0x21977296927697a491a4976292a1a2517251215051987296a985954397a175a174a154a192a191a851a850a8519895a37483)) = box17503_3_gram494_run8 := by decide +kernel

private def box17503_3_gram494_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram494_run8.bind (run row17503Orientation.signs 8 0x21977296927697a491a4976292a1a2517251215051987296a985954397a175a174a1))).map Grid.toRows)
private def box17503_3_gram494_run16 : Option (Grid 11) := box17503_3_gram494_run16Rows.map Grid.ofRows
private theorem box17503_3_gram494_run16_eq : (box17503_3_gram494_run8.bind (run row17503Orientation.signs 8 0x21977296927697a491a4976292a1a2517251215051987296a985954397a175a174a1)) = box17503_3_gram494_run16 := by decide +kernel

private def box17503_3_gram494_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram494_run16.bind (run row17503Orientation.signs 8 0x21977296927697a491a4976292a1a2517251))).map Grid.toRows)
private def box17503_3_gram494_run24 : Option (Grid 11) := box17503_3_gram494_run24Rows.map Grid.ofRows
private theorem box17503_3_gram494_run24_eq : (box17503_3_gram494_run16.bind (run row17503Orientation.signs 8 0x21977296927697a491a4976292a1a2517251)) = box17503_3_gram494_run24 := by decide +kernel

private def box17503_3_gram494_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram494_run24.bind (run row17503Orientation.signs 1 0x2197))).map Grid.toRows)
private def box17503_3_gram494_run32 : Option (Grid 11) := box17503_3_gram494_run32Rows.map Grid.ofRows
private theorem box17503_3_gram494_run32_eq : (box17503_3_gram494_run24.bind (run row17503Orientation.signs 1 0x2197)) = box17503_3_gram494_run32 := by decide +kernel

private theorem box17503_3_gram494_run : box17503_3_gram492_right.bind (run row17503Orientation.signs 33 0x21977296927697a491a4976292a1a2517251215051987296a985954397a175a174a154a192a191a851a850a8519895a37483718387a184a1a981a3819381a0818031) = box17503_3_gram494_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x21977296927697a491a4976292a1a2517251215051987296a985954397a175a174a154a192a191a851a850a8519895a37483718387a184a1a981a3819381a0818031 box17503_3_gram494_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x21977296927697a491a4976292a1a2517251215051987296a985954397a175a174a154a192a191a851a850a8519895a37483 box17503_3_gram494_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x21977296927697a491a4976292a1a2517251215051987296a985954397a175a174a1 box17503_3_gram494_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x21977296927697a491a4976292a1a2517251 box17503_3_gram494_run24_eq (box17503_3_gram494_run32_eq))))

def box17503_3_gram494 : Tree 11 := .close 33 0x21977296927697a491a4976292a1a2517251215051987296a985954397a175a174a154a192a191a851a850a8519895a37483718387a184a1a981a3819381a0818031
private theorem box17503_3_gram494_checked : box17503_3_gram494.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram492_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram494_run (by decide +kernel)

def box17503_3_gram492 : Tree 11 := .split 4 0x54a153a891a851a8 1 8 (133703210831663) box17503_3_gram493 box17503_3_gram494
private theorem box17503_3_gram492_checked : box17503_3_gram492.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram490_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram492_run box17503_3_gram492_left_eq box17503_3_gram492_right_eq box17503_3_gram493_checked box17503_3_gram494_checked

def box17503_3_gram490 : Tree 11 := .split 10 0x504353a854a1438151a891a484a140a1a081a371 8 10 (-131618257127875) box17503_3_gram491 box17503_3_gram492
private theorem box17503_3_gram490_checked : box17503_3_gram490.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram482_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram490_run box17503_3_gram490_left_eq box17503_3_gram490_right_eq box17503_3_gram491_checked box17503_3_gram492_checked

def box17503_3_gram482 : Tree 11 := .split 1 0x9381 1 10 (131618257127873) box17503_3_gram483 box17503_3_gram490
private theorem box17503_3_gram482_checked : box17503_3_gram482.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram474_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram482_run box17503_3_gram482_left_eq box17503_3_gram482_right_eq box17503_3_gram483_checked box17503_3_gram490_checked

def box17503_3_gram474 : Tree 11 := .split 2 0x82a5a285 1 8 (121256414159129) box17503_3_gram475 box17503_3_gram482
private theorem box17503_3_gram474_checked : box17503_3_gram474.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram473_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram474_run box17503_3_gram474_left_eq box17503_3_gram474_right_eq box17503_3_gram475_checked box17503_3_gram482_checked

private theorem box17503_3_gram495_run : box17503_3_gram473_right.bind (run row17503Orientation.signs 0 0x0) = box17503_3_gram473_right :=
  run_from_zero row17503Orientation.signs 0 box17503_3_gram473_right

private def box17503_3_gram495_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram473_right 0 0 1 8 (121256414159129) false).map Grid.toRows)
private def box17503_3_gram495_left : Option (Grid 11) := box17503_3_gram495_leftRows.map Grid.ofRows
private theorem box17503_3_gram495_left_eq : splitChild? row17503Orientation.signs box17503_3_gram473_right 0 0 1 8 (121256414159129) false = box17503_3_gram495_left := by decide +kernel

private def box17503_3_gram495_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram473_right 0 0 1 8 (121256414159129) true).map Grid.toRows)
private def box17503_3_gram495_right : Option (Grid 11) := box17503_3_gram495_rightRows.map Grid.ofRows
private theorem box17503_3_gram495_right_eq : splitChild? row17503Orientation.signs box17503_3_gram473_right 0 0 1 8 (121256414159129) true = box17503_3_gram495_right := by decide +kernel

private def box17503_3_gram496_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram495_left.bind (run row17503Orientation.signs 4 0x908384a193818031))).map Grid.toRows)
private def box17503_3_gram496_run0 : Option (Grid 11) := box17503_3_gram496_run0Rows.map Grid.ofRows
private theorem box17503_3_gram496_run0_eq : (box17503_3_gram495_left.bind (run row17503Orientation.signs 4 0x908384a193818031)) = box17503_3_gram496_run0 := by decide +kernel

private theorem box17503_3_gram496_run : box17503_3_gram495_left.bind (run row17503Orientation.signs 4 0x908384a193818031) = box17503_3_gram496_run0 :=
  box17503_3_gram496_run0_eq

private def box17503_3_gram496_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram496_run0 0 0 1 10 (131618257127873) false).map Grid.toRows)
private def box17503_3_gram496_left : Option (Grid 11) := box17503_3_gram496_leftRows.map Grid.ofRows
private theorem box17503_3_gram496_left_eq : splitChild? row17503Orientation.signs box17503_3_gram496_run0 0 0 1 10 (131618257127873) false = box17503_3_gram496_left := by decide +kernel

private def box17503_3_gram496_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram496_run0 0 0 1 10 (131618257127873) true).map Grid.toRows)
private def box17503_3_gram496_right : Option (Grid 11) := box17503_3_gram496_rightRows.map Grid.ofRows
private theorem box17503_3_gram496_right_eq : splitChild? row17503Orientation.signs box17503_3_gram496_run0 0 0 1 10 (131618257127873) true = box17503_3_gram496_right := by decide +kernel

private def box17503_3_gram497_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram496_left.bind (run row17503Orientation.signs 8 0x873171a474a1748187a154a1408151a887a384a1a381a081a371))).map Grid.toRows)
private def box17503_3_gram497_run0 : Option (Grid 11) := box17503_3_gram497_run0Rows.map Grid.ofRows
private theorem box17503_3_gram497_run0_eq : (box17503_3_gram496_left.bind (run row17503Orientation.signs 8 0x873171a474a1748187a154a1408151a887a384a1a381a081a371)) = box17503_3_gram497_run0 := by decide +kernel

private def box17503_3_gram497_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram497_run0.bind (run row17503Orientation.signs 5 0x873171a474a1748187a1))).map Grid.toRows)
private def box17503_3_gram497_run8 : Option (Grid 11) := box17503_3_gram497_run8Rows.map Grid.ofRows
private theorem box17503_3_gram497_run8_eq : (box17503_3_gram497_run0.bind (run row17503Orientation.signs 5 0x873171a474a1748187a1)) = box17503_3_gram497_run8 := by decide +kernel

private theorem box17503_3_gram497_run : box17503_3_gram496_left.bind (run row17503Orientation.signs 13 0x873171a474a1748187a154a1408151a887a384a1a381a081a371) = box17503_3_gram497_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x873171a474a1748187a154a1408151a887a384a1a381a081a371 box17503_3_gram497_run0_eq (box17503_3_gram497_run8_eq)

private def box17503_3_gram497_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram497_run8 0 0 8 10 (-105890682301291) false).map Grid.toRows)
private def box17503_3_gram497_left : Option (Grid 11) := box17503_3_gram497_leftRows.map Grid.ofRows
private theorem box17503_3_gram497_left_eq : splitChild? row17503Orientation.signs box17503_3_gram497_run8 0 0 8 10 (-105890682301291) false = box17503_3_gram497_left := by decide +kernel

private def box17503_3_gram497_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram497_run8 0 0 8 10 (-105890682301291) true).map Grid.toRows)
private def box17503_3_gram497_right : Option (Grid 11) := box17503_3_gram497_rightRows.map Grid.ofRows
private theorem box17503_3_gram497_right_eq : splitChild? row17503Orientation.signs box17503_3_gram497_run8 0 0 8 10 (-105890682301291) true = box17503_3_gram497_right := by decide +kernel

private def box17503_3_gram498_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram497_left.bind (run row17503Orientation.signs 8 0x8094905292313240429692769184954354a197819381438140817251425184a0215075a853a851a850a89184408184a0))).map Grid.toRows)
private def box17503_3_gram498_run0 : Option (Grid 11) := box17503_3_gram498_run0Rows.map Grid.ofRows
private theorem box17503_3_gram498_run0_eq : (box17503_3_gram497_left.bind (run row17503Orientation.signs 8 0x8094905292313240429692769184954354a197819381438140817251425184a0215075a853a851a850a89184408184a0)) = box17503_3_gram498_run0 := by decide +kernel

private def box17503_3_gram498_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram498_run0.bind (run row17503Orientation.signs 8 0x8094905292313240429692769184954354a197819381438140817251425184a0))).map Grid.toRows)
private def box17503_3_gram498_run8 : Option (Grid 11) := box17503_3_gram498_run8Rows.map Grid.ofRows
private theorem box17503_3_gram498_run8_eq : (box17503_3_gram498_run0.bind (run row17503Orientation.signs 8 0x8094905292313240429692769184954354a197819381438140817251425184a0)) = box17503_3_gram498_run8 := by decide +kernel

private def box17503_3_gram498_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram498_run8.bind (run row17503Orientation.signs 8 0x80949052923132404296927691849543))).map Grid.toRows)
private def box17503_3_gram498_run16 : Option (Grid 11) := box17503_3_gram498_run16Rows.map Grid.ofRows
private theorem box17503_3_gram498_run16_eq : (box17503_3_gram498_run8.bind (run row17503Orientation.signs 8 0x80949052923132404296927691849543)) = box17503_3_gram498_run16 := by decide +kernel

private theorem box17503_3_gram498_run : box17503_3_gram497_left.bind (run row17503Orientation.signs 24 0x8094905292313240429692769184954354a197819381438140817251425184a0215075a853a851a850a89184408184a0) = box17503_3_gram498_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x8094905292313240429692769184954354a197819381438140817251425184a0215075a853a851a850a89184408184a0 box17503_3_gram498_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x8094905292313240429692769184954354a197819381438140817251425184a0 box17503_3_gram498_run8_eq (box17503_3_gram498_run16_eq))

def box17503_3_gram498 : Tree 11 := .close 24 0x8094905292313240429692769184954354a197819381438140817251425184a0215075a853a851a850a89184408184a0
private theorem box17503_3_gram498_checked : box17503_3_gram498.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram497_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram498_run (by decide +kernel)

private def box17503_3_gram499_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram497_right.bind (run row17503Orientation.signs 8 0x312021a99276a285918482a1a9819781a251725184a0215075a851a850a8918487a1a08184a0))).map Grid.toRows)
private def box17503_3_gram499_run0 : Option (Grid 11) := box17503_3_gram499_run0Rows.map Grid.ofRows
private theorem box17503_3_gram499_run0_eq : (box17503_3_gram497_right.bind (run row17503Orientation.signs 8 0x312021a99276a285918482a1a9819781a251725184a0215075a851a850a8918487a1a08184a0)) = box17503_3_gram499_run0 := by decide +kernel

private def box17503_3_gram499_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram499_run0.bind (run row17503Orientation.signs 8 0x312021a99276a285918482a1a9819781a251725184a0))).map Grid.toRows)
private def box17503_3_gram499_run8 : Option (Grid 11) := box17503_3_gram499_run8Rows.map Grid.ofRows
private theorem box17503_3_gram499_run8_eq : (box17503_3_gram499_run0.bind (run row17503Orientation.signs 8 0x312021a99276a285918482a1a9819781a251725184a0)) = box17503_3_gram499_run8 := by decide +kernel

private def box17503_3_gram499_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram499_run8.bind (run row17503Orientation.signs 3 0x312021a99276))).map Grid.toRows)
private def box17503_3_gram499_run16 : Option (Grid 11) := box17503_3_gram499_run16Rows.map Grid.ofRows
private theorem box17503_3_gram499_run16_eq : (box17503_3_gram499_run8.bind (run row17503Orientation.signs 3 0x312021a99276)) = box17503_3_gram499_run16 := by decide +kernel

private theorem box17503_3_gram499_run : box17503_3_gram497_right.bind (run row17503Orientation.signs 19 0x312021a99276a285918482a1a9819781a251725184a0215075a851a850a8918487a1a08184a0) = box17503_3_gram499_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x312021a99276a285918482a1a9819781a251725184a0215075a851a850a8918487a1a08184a0 box17503_3_gram499_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x312021a99276a285918482a1a9819781a251725184a0 box17503_3_gram499_run8_eq (box17503_3_gram499_run16_eq))

def box17503_3_gram499 : Tree 11 := .close 19 0x312021a99276a285918482a1a9819781a251725184a0215075a851a850a8918487a1a08184a0
private theorem box17503_3_gram499_checked : box17503_3_gram499.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram497_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram499_run (by decide +kernel)

def box17503_3_gram497 : Tree 11 := .split 13 0x873171a474a1748187a154a1408151a887a384a1a381a081a371 8 10 (-105890682301291) box17503_3_gram498 box17503_3_gram499
private theorem box17503_3_gram497_checked : box17503_3_gram497.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram496_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram497_run box17503_3_gram497_left_eq box17503_3_gram497_right_eq box17503_3_gram498_checked box17503_3_gram499_checked

private def box17503_3_gram500_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram496_right.bind (run row17503Orientation.signs 4 0x9041408191a4a041))).map Grid.toRows)
private def box17503_3_gram500_run0 : Option (Grid 11) := box17503_3_gram500_run0Rows.map Grid.ofRows
private theorem box17503_3_gram500_run0_eq : (box17503_3_gram496_right.bind (run row17503Orientation.signs 4 0x9041408191a4a041)) = box17503_3_gram500_run0 := by decide +kernel

private theorem box17503_3_gram500_run : box17503_3_gram496_right.bind (run row17503Orientation.signs 4 0x9041408191a4a041) = box17503_3_gram500_run0 :=
  box17503_3_gram500_run0_eq

private def box17503_3_gram500_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram500_run0 0 0 8 10 (-105890682301291) false).map Grid.toRows)
private def box17503_3_gram500_left : Option (Grid 11) := box17503_3_gram500_leftRows.map Grid.ofRows
private theorem box17503_3_gram500_left_eq : splitChild? row17503Orientation.signs box17503_3_gram500_run0 0 0 8 10 (-105890682301291) false = box17503_3_gram500_left := by decide +kernel

private def box17503_3_gram500_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram500_run0 0 0 8 10 (-105890682301291) true).map Grid.toRows)
private def box17503_3_gram500_right : Option (Grid 11) := box17503_3_gram500_rightRows.map Grid.ofRows
private theorem box17503_3_gram500_right_eq : splitChild? row17503Orientation.signs box17503_3_gram500_run0 0 0 8 10 (-105890682301291) true = box17503_3_gram500_right := by decide +kernel

private def box17503_3_gram501_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram500_left.bind (run row17503Orientation.signs 8 0x809490a2905292a1a9802180213032a8a2859184908484a082a095439062605254a143814081a25184a0215053a851a850a882a5a381a081))).map Grid.toRows)
private def box17503_3_gram501_run0 : Option (Grid 11) := box17503_3_gram501_run0Rows.map Grid.ofRows
private theorem box17503_3_gram501_run0_eq : (box17503_3_gram500_left.bind (run row17503Orientation.signs 8 0x809490a2905292a1a9802180213032a8a2859184908484a082a095439062605254a143814081a25184a0215053a851a850a882a5a381a081)) = box17503_3_gram501_run0 := by decide +kernel

private def box17503_3_gram501_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram501_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a1a9802180213032a8a2859184908484a082a095439062605254a143814081a251))).map Grid.toRows)
private def box17503_3_gram501_run8 : Option (Grid 11) := box17503_3_gram501_run8Rows.map Grid.ofRows
private theorem box17503_3_gram501_run8_eq : (box17503_3_gram501_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a1a9802180213032a8a2859184908484a082a095439062605254a143814081a251)) = box17503_3_gram501_run8 := by decide +kernel

private def box17503_3_gram501_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram501_run8.bind (run row17503Orientation.signs 8 0x809490a2905292a1a9802180213032a8a2859184908484a0))).map Grid.toRows)
private def box17503_3_gram501_run16 : Option (Grid 11) := box17503_3_gram501_run16Rows.map Grid.ofRows
private theorem box17503_3_gram501_run16_eq : (box17503_3_gram501_run8.bind (run row17503Orientation.signs 8 0x809490a2905292a1a9802180213032a8a2859184908484a0)) = box17503_3_gram501_run16 := by decide +kernel

private def box17503_3_gram501_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram501_run16.bind (run row17503Orientation.signs 4 0x809490a2905292a1))).map Grid.toRows)
private def box17503_3_gram501_run24 : Option (Grid 11) := box17503_3_gram501_run24Rows.map Grid.ofRows
private theorem box17503_3_gram501_run24_eq : (box17503_3_gram501_run16.bind (run row17503Orientation.signs 4 0x809490a2905292a1)) = box17503_3_gram501_run24 := by decide +kernel

private theorem box17503_3_gram501_run : box17503_3_gram500_left.bind (run row17503Orientation.signs 28 0x809490a2905292a1a9802180213032a8a2859184908484a082a095439062605254a143814081a25184a0215053a851a850a882a5a381a081) = box17503_3_gram501_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x809490a2905292a1a9802180213032a8a2859184908484a082a095439062605254a143814081a25184a0215053a851a850a882a5a381a081 box17503_3_gram501_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x809490a2905292a1a9802180213032a8a2859184908484a082a095439062605254a143814081a251 box17503_3_gram501_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x809490a2905292a1a9802180213032a8a2859184908484a0 box17503_3_gram501_run16_eq (box17503_3_gram501_run24_eq)))

def box17503_3_gram501 : Tree 11 := .close 28 0x809490a2905292a1a9802180213032a8a2859184908484a082a095439062605254a143814081a25184a0215053a851a850a882a5a381a081
private theorem box17503_3_gram501_checked : box17503_3_gram501.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram500_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram501_run (by decide +kernel)

private def box17503_3_gram502_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram500_right.bind (run row17503Orientation.signs 8 0x429882a742a77296927642a5a28592857285954374a19781748193814381873184a082a087a175a154a1a251215075a853a851a850a8918487a384a1a381a081))).map Grid.toRows)
private def box17503_3_gram502_run0 : Option (Grid 11) := box17503_3_gram502_run0Rows.map Grid.ofRows
private theorem box17503_3_gram502_run0_eq : (box17503_3_gram500_right.bind (run row17503Orientation.signs 8 0x429882a742a77296927642a5a28592857285954374a19781748193814381873184a082a087a175a154a1a251215075a853a851a850a8918487a384a1a381a081)) = box17503_3_gram502_run0 := by decide +kernel

private def box17503_3_gram502_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram502_run0.bind (run row17503Orientation.signs 8 0x429882a742a77296927642a5a28592857285954374a19781748193814381873184a082a087a175a154a1a251215075a8))).map Grid.toRows)
private def box17503_3_gram502_run8 : Option (Grid 11) := box17503_3_gram502_run8Rows.map Grid.ofRows
private theorem box17503_3_gram502_run8_eq : (box17503_3_gram502_run0.bind (run row17503Orientation.signs 8 0x429882a742a77296927642a5a28592857285954374a19781748193814381873184a082a087a175a154a1a251215075a8)) = box17503_3_gram502_run8 := by decide +kernel

private def box17503_3_gram502_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram502_run8.bind (run row17503Orientation.signs 8 0x429882a742a77296927642a5a28592857285954374a197817481938143818731))).map Grid.toRows)
private def box17503_3_gram502_run16 : Option (Grid 11) := box17503_3_gram502_run16Rows.map Grid.ofRows
private theorem box17503_3_gram502_run16_eq : (box17503_3_gram502_run8.bind (run row17503Orientation.signs 8 0x429882a742a77296927642a5a28592857285954374a197817481938143818731)) = box17503_3_gram502_run16 := by decide +kernel

private def box17503_3_gram502_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram502_run16.bind (run row17503Orientation.signs 8 0x429882a742a77296927642a5a2859285))).map Grid.toRows)
private def box17503_3_gram502_run24 : Option (Grid 11) := box17503_3_gram502_run24Rows.map Grid.ofRows
private theorem box17503_3_gram502_run24_eq : (box17503_3_gram502_run16.bind (run row17503Orientation.signs 8 0x429882a742a77296927642a5a2859285)) = box17503_3_gram502_run24 := by decide +kernel

private theorem box17503_3_gram502_run : box17503_3_gram500_right.bind (run row17503Orientation.signs 32 0x429882a742a77296927642a5a28592857285954374a19781748193814381873184a082a087a175a154a1a251215075a853a851a850a8918487a384a1a381a081) = box17503_3_gram502_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0x429882a742a77296927642a5a28592857285954374a19781748193814381873184a082a087a175a154a1a251215075a853a851a850a8918487a384a1a381a081 box17503_3_gram502_run0_eq (run_from_eq row17503Orientation.signs 8 16 0x429882a742a77296927642a5a28592857285954374a19781748193814381873184a082a087a175a154a1a251215075a8 box17503_3_gram502_run8_eq (run_from_eq row17503Orientation.signs 8 8 0x429882a742a77296927642a5a28592857285954374a197817481938143818731 box17503_3_gram502_run16_eq (box17503_3_gram502_run24_eq)))

def box17503_3_gram502 : Tree 11 := .close 32 0x429882a742a77296927642a5a28592857285954374a19781748193814381873184a082a087a175a154a1a251215075a853a851a850a8918487a384a1a381a081
private theorem box17503_3_gram502_checked : box17503_3_gram502.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram500_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram502_run (by decide +kernel)

def box17503_3_gram500 : Tree 11 := .split 4 0x9041408191a4a041 8 10 (-105890682301291) box17503_3_gram501 box17503_3_gram502
private theorem box17503_3_gram500_checked : box17503_3_gram500.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram496_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram500_run box17503_3_gram500_left_eq box17503_3_gram500_right_eq box17503_3_gram501_checked box17503_3_gram502_checked

def box17503_3_gram496 : Tree 11 := .split 4 0x908384a193818031 1 10 (131618257127873) box17503_3_gram497 box17503_3_gram500
private theorem box17503_3_gram496_checked : box17503_3_gram496.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram495_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram496_run box17503_3_gram496_left_eq box17503_3_gram496_right_eq box17503_3_gram497_checked box17503_3_gram500_checked

private def box17503_3_gram503_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram495_right.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_3_gram503_run0 : Option (Grid 11) := box17503_3_gram503_run0Rows.map Grid.ofRows
private theorem box17503_3_gram503_run0_eq : (box17503_3_gram495_right.bind (run row17503Orientation.signs 1 0x8031)) = box17503_3_gram503_run0 := by decide +kernel

private theorem box17503_3_gram503_run : box17503_3_gram495_right.bind (run row17503Orientation.signs 1 0x8031) = box17503_3_gram503_run0 :=
  box17503_3_gram503_run0_eq

private def box17503_3_gram503_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram503_run0 0 0 1 10 (131618257127873) false).map Grid.toRows)
private def box17503_3_gram503_left : Option (Grid 11) := box17503_3_gram503_leftRows.map Grid.ofRows
private theorem box17503_3_gram503_left_eq : splitChild? row17503Orientation.signs box17503_3_gram503_run0 0 0 1 10 (131618257127873) false = box17503_3_gram503_left := by decide +kernel

private def box17503_3_gram503_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram503_run0 0 0 1 10 (131618257127873) true).map Grid.toRows)
private def box17503_3_gram503_right : Option (Grid 11) := box17503_3_gram503_rightRows.map Grid.ofRows
private theorem box17503_3_gram503_right_eq : splitChild? row17503Orientation.signs box17503_3_gram503_run0 0 0 1 10 (131618257127873) true = box17503_3_gram503_right := by decide +kernel

private def box17503_3_gram504_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram503_left.bind (run row17503Orientation.signs 4 0xa0414381408184a1))).map Grid.toRows)
private def box17503_3_gram504_run0 : Option (Grid 11) := box17503_3_gram504_run0Rows.map Grid.ofRows
private theorem box17503_3_gram504_run0_eq : (box17503_3_gram503_left.bind (run row17503Orientation.signs 4 0xa0414381408184a1)) = box17503_3_gram504_run0 := by decide +kernel

private theorem box17503_3_gram504_run : box17503_3_gram503_left.bind (run row17503Orientation.signs 4 0xa0414381408184a1) = box17503_3_gram504_run0 :=
  box17503_3_gram504_run0_eq

private def box17503_3_gram504_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram504_run0 0 0 8 10 (-105890682301291) false).map Grid.toRows)
private def box17503_3_gram504_left : Option (Grid 11) := box17503_3_gram504_leftRows.map Grid.ofRows
private theorem box17503_3_gram504_left_eq : splitChild? row17503Orientation.signs box17503_3_gram504_run0 0 0 8 10 (-105890682301291) false = box17503_3_gram504_left := by decide +kernel

private def box17503_3_gram504_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram504_run0 0 0 8 10 (-105890682301291) true).map Grid.toRows)
private def box17503_3_gram504_right : Option (Grid 11) := box17503_3_gram504_rightRows.map Grid.ofRows
private theorem box17503_3_gram504_right_eq : splitChild? row17503Orientation.signs box17503_3_gram504_run0 0 0 8 10 (-105890682301291) true = box17503_3_gram504_right := by decide +kernel

private def box17503_3_gram505_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram504_left.bind (run row17503Orientation.signs 8 0x21a7219772969276976297a192a172a1a94191a22130321032a8a285a37182a0213032a8a28571a474a1a37182a082a5745375a154a1a25175a853a851a8a981a381a081))).map Grid.toRows)
private def box17503_3_gram505_run0 : Option (Grid 11) := box17503_3_gram505_run0Rows.map Grid.ofRows
private theorem box17503_3_gram505_run0_eq : (box17503_3_gram504_left.bind (run row17503Orientation.signs 8 0x21a7219772969276976297a192a172a1a94191a22130321032a8a285a37182a0213032a8a28571a474a1a37182a082a5745375a154a1a25175a853a851a8a981a381a081)) = box17503_3_gram505_run0 := by decide +kernel

private def box17503_3_gram505_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram505_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276976297a192a172a1a94191a22130321032a8a285a37182a0213032a8a28571a474a1a37182a082a5745375a1))).map Grid.toRows)
private def box17503_3_gram505_run8 : Option (Grid 11) := box17503_3_gram505_run8Rows.map Grid.ofRows
private theorem box17503_3_gram505_run8_eq : (box17503_3_gram505_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276976297a192a172a1a94191a22130321032a8a285a37182a0213032a8a28571a474a1a37182a082a5745375a1)) = box17503_3_gram505_run8 := by decide +kernel

private def box17503_3_gram505_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram505_run8.bind (run row17503Orientation.signs 8 0x21a7219772969276976297a192a172a1a94191a22130321032a8a285a37182a0213032a8))).map Grid.toRows)
private def box17503_3_gram505_run16 : Option (Grid 11) := box17503_3_gram505_run16Rows.map Grid.ofRows
private theorem box17503_3_gram505_run16_eq : (box17503_3_gram505_run8.bind (run row17503Orientation.signs 8 0x21a7219772969276976297a192a172a1a94191a22130321032a8a285a37182a0213032a8)) = box17503_3_gram505_run16 := by decide +kernel

private def box17503_3_gram505_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram505_run16.bind (run row17503Orientation.signs 8 0x21a7219772969276976297a192a172a1a94191a2))).map Grid.toRows)
private def box17503_3_gram505_run24 : Option (Grid 11) := box17503_3_gram505_run24Rows.map Grid.ofRows
private theorem box17503_3_gram505_run24_eq : (box17503_3_gram505_run16.bind (run row17503Orientation.signs 8 0x21a7219772969276976297a192a172a1a94191a2)) = box17503_3_gram505_run24 := by decide +kernel

private def box17503_3_gram505_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram505_run24.bind (run row17503Orientation.signs 2 0x21a72197))).map Grid.toRows)
private def box17503_3_gram505_run32 : Option (Grid 11) := box17503_3_gram505_run32Rows.map Grid.ofRows
private theorem box17503_3_gram505_run32_eq : (box17503_3_gram505_run24.bind (run row17503Orientation.signs 2 0x21a72197)) = box17503_3_gram505_run32 := by decide +kernel

private theorem box17503_3_gram505_run : box17503_3_gram504_left.bind (run row17503Orientation.signs 34 0x21a7219772969276976297a192a172a1a94191a22130321032a8a285a37182a0213032a8a28571a474a1a37182a082a5745375a154a1a25175a853a851a8a981a381a081) = box17503_3_gram505_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0x21a7219772969276976297a192a172a1a94191a22130321032a8a285a37182a0213032a8a28571a474a1a37182a082a5745375a154a1a25175a853a851a8a981a381a081 box17503_3_gram505_run0_eq (run_from_eq row17503Orientation.signs 8 18 0x21a7219772969276976297a192a172a1a94191a22130321032a8a285a37182a0213032a8a28571a474a1a37182a082a5745375a1 box17503_3_gram505_run8_eq (run_from_eq row17503Orientation.signs 8 10 0x21a7219772969276976297a192a172a1a94191a22130321032a8a285a37182a0213032a8 box17503_3_gram505_run16_eq (run_from_eq row17503Orientation.signs 8 2 0x21a7219772969276976297a192a172a1a94191a2 box17503_3_gram505_run24_eq (box17503_3_gram505_run32_eq))))

def box17503_3_gram505 : Tree 11 := .close 34 0x21a7219772969276976297a192a172a1a94191a22130321032a8a285a37182a0213032a8a28571a474a1a37182a082a5745375a154a1a25175a853a851a8a981a381a081
private theorem box17503_3_gram505_checked : box17503_3_gram505.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram504_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram505_run (by decide +kernel)

private def box17503_3_gram506_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram504_right.bind (run row17503Orientation.signs 8 0x918393a2a94292a1a941a32132404298927691a292a172a142a121a0a28582a042a0a28571a474a182a0745375a154a1a981a25175a853a851a884a140a1a381a081))).map Grid.toRows)
private def box17503_3_gram506_run0 : Option (Grid 11) := box17503_3_gram506_run0Rows.map Grid.ofRows
private theorem box17503_3_gram506_run0_eq : (box17503_3_gram504_right.bind (run row17503Orientation.signs 8 0x918393a2a94292a1a941a32132404298927691a292a172a142a121a0a28582a042a0a28571a474a182a0745375a154a1a981a25175a853a851a884a140a1a381a081)) = box17503_3_gram506_run0 := by decide +kernel

private def box17503_3_gram506_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram506_run0.bind (run row17503Orientation.signs 8 0x918393a2a94292a1a941a32132404298927691a292a172a142a121a0a28582a042a0a28571a474a182a0745375a154a1a981))).map Grid.toRows)
private def box17503_3_gram506_run8 : Option (Grid 11) := box17503_3_gram506_run8Rows.map Grid.ofRows
private theorem box17503_3_gram506_run8_eq : (box17503_3_gram506_run0.bind (run row17503Orientation.signs 8 0x918393a2a94292a1a941a32132404298927691a292a172a142a121a0a28582a042a0a28571a474a182a0745375a154a1a981)) = box17503_3_gram506_run8 := by decide +kernel

private def box17503_3_gram506_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram506_run8.bind (run row17503Orientation.signs 8 0x918393a2a94292a1a941a32132404298927691a292a172a142a121a0a28582a042a0))).map Grid.toRows)
private def box17503_3_gram506_run16 : Option (Grid 11) := box17503_3_gram506_run16Rows.map Grid.ofRows
private theorem box17503_3_gram506_run16_eq : (box17503_3_gram506_run8.bind (run row17503Orientation.signs 8 0x918393a2a94292a1a941a32132404298927691a292a172a142a121a0a28582a042a0)) = box17503_3_gram506_run16 := by decide +kernel

private def box17503_3_gram506_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram506_run16.bind (run row17503Orientation.signs 8 0x918393a2a94292a1a941a321324042989276))).map Grid.toRows)
private def box17503_3_gram506_run24 : Option (Grid 11) := box17503_3_gram506_run24Rows.map Grid.ofRows
private theorem box17503_3_gram506_run24_eq : (box17503_3_gram506_run16.bind (run row17503Orientation.signs 8 0x918393a2a94292a1a941a321324042989276)) = box17503_3_gram506_run24 := by decide +kernel

private def box17503_3_gram506_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram506_run24.bind (run row17503Orientation.signs 1 0x9183))).map Grid.toRows)
private def box17503_3_gram506_run32 : Option (Grid 11) := box17503_3_gram506_run32Rows.map Grid.ofRows
private theorem box17503_3_gram506_run32_eq : (box17503_3_gram506_run24.bind (run row17503Orientation.signs 1 0x9183)) = box17503_3_gram506_run32 := by decide +kernel

private theorem box17503_3_gram506_run : box17503_3_gram504_right.bind (run row17503Orientation.signs 33 0x918393a2a94292a1a941a32132404298927691a292a172a142a121a0a28582a042a0a28571a474a182a0745375a154a1a981a25175a853a851a884a140a1a381a081) = box17503_3_gram506_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x918393a2a94292a1a941a32132404298927691a292a172a142a121a0a28582a042a0a28571a474a182a0745375a154a1a981a25175a853a851a884a140a1a381a081 box17503_3_gram506_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x918393a2a94292a1a941a32132404298927691a292a172a142a121a0a28582a042a0a28571a474a182a0745375a154a1a981 box17503_3_gram506_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x918393a2a94292a1a941a32132404298927691a292a172a142a121a0a28582a042a0 box17503_3_gram506_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x918393a2a94292a1a941a321324042989276 box17503_3_gram506_run24_eq (box17503_3_gram506_run32_eq))))

def box17503_3_gram506 : Tree 11 := .close 33 0x918393a2a94292a1a941a32132404298927691a292a172a142a121a0a28582a042a0a28571a474a182a0745375a154a1a981a25175a853a851a884a140a1a381a081
private theorem box17503_3_gram506_checked : box17503_3_gram506.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram504_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram506_run (by decide +kernel)

def box17503_3_gram504 : Tree 11 := .split 4 0xa0414381408184a1 8 10 (-105890682301291) box17503_3_gram505 box17503_3_gram506
private theorem box17503_3_gram504_checked : box17503_3_gram504.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram503_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram504_run box17503_3_gram504_left_eq box17503_3_gram504_right_eq box17503_3_gram505_checked box17503_3_gram506_checked

private def box17503_3_gram507_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram503_right.bind (run row17503Orientation.signs 3 0x938191a451a4))).map Grid.toRows)
private def box17503_3_gram507_run0 : Option (Grid 11) := box17503_3_gram507_run0Rows.map Grid.ofRows
private theorem box17503_3_gram507_run0_eq : (box17503_3_gram503_right.bind (run row17503Orientation.signs 3 0x938191a451a4)) = box17503_3_gram507_run0 := by decide +kernel

private theorem box17503_3_gram507_run : box17503_3_gram503_right.bind (run row17503Orientation.signs 3 0x938191a451a4) = box17503_3_gram507_run0 :=
  box17503_3_gram507_run0_eq

private def box17503_3_gram507_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram507_run0 0 0 8 10 (-105890682301291) false).map Grid.toRows)
private def box17503_3_gram507_left : Option (Grid 11) := box17503_3_gram507_leftRows.map Grid.ofRows
private theorem box17503_3_gram507_left_eq : splitChild? row17503Orientation.signs box17503_3_gram507_run0 0 0 8 10 (-105890682301291) false = box17503_3_gram507_left := by decide +kernel

private def box17503_3_gram507_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram507_run0 0 0 8 10 (-105890682301291) true).map Grid.toRows)
private def box17503_3_gram507_right : Option (Grid 11) := box17503_3_gram507_rightRows.map Grid.ofRows
private theorem box17503_3_gram507_right_eq : splitChild? row17503Orientation.signs box17503_3_gram507_run0 0 0 8 10 (-105890682301291) true = box17503_3_gram507_right := by decide +kernel

private def box17503_3_gram508_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram507_left.bind (run row17503Orientation.signs 8 0x80918031819091309310905292a19381a251a9419031918021505198509890529271918095a87296905297a192a1a9819381903195a891a4a98191a8a98591a495439381a98591a49543938191a8a9859543504354a1938143814081a25153a891a851a884a1a381))).map Grid.toRows)
private def box17503_3_gram508_run0 : Option (Grid 11) := box17503_3_gram508_run0Rows.map Grid.ofRows
private theorem box17503_3_gram508_run0_eq : (box17503_3_gram507_left.bind (run row17503Orientation.signs 8 0x80918031819091309310905292a19381a251a9419031918021505198509890529271918095a87296905297a192a1a9819381903195a891a4a98191a8a98591a495439381a98591a49543938191a8a9859543504354a1938143814081a25153a891a851a884a1a381)) = box17503_3_gram508_run0 := by decide +kernel

private def box17503_3_gram508_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram508_run0.bind (run row17503Orientation.signs 8 0x80918031819091309310905292a19381a251a9419031918021505198509890529271918095a87296905297a192a1a9819381903195a891a4a98191a8a98591a495439381a98591a49543938191a8a9859543504354a19381))).map Grid.toRows)
private def box17503_3_gram508_run8 : Option (Grid 11) := box17503_3_gram508_run8Rows.map Grid.ofRows
private theorem box17503_3_gram508_run8_eq : (box17503_3_gram508_run0.bind (run row17503Orientation.signs 8 0x80918031819091309310905292a19381a251a9419031918021505198509890529271918095a87296905297a192a1a9819381903195a891a4a98191a8a98591a495439381a98591a49543938191a8a9859543504354a19381)) = box17503_3_gram508_run8 := by decide +kernel

private def box17503_3_gram508_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram508_run8.bind (run row17503Orientation.signs 8 0x80918031819091309310905292a19381a251a9419031918021505198509890529271918095a87296905297a192a1a9819381903195a891a4a98191a8a98591a495439381a98591a4))).map Grid.toRows)
private def box17503_3_gram508_run16 : Option (Grid 11) := box17503_3_gram508_run16Rows.map Grid.ofRows
private theorem box17503_3_gram508_run16_eq : (box17503_3_gram508_run8.bind (run row17503Orientation.signs 8 0x80918031819091309310905292a19381a251a9419031918021505198509890529271918095a87296905297a192a1a9819381903195a891a4a98191a8a98591a495439381a98591a4)) = box17503_3_gram508_run16 := by decide +kernel

private def box17503_3_gram508_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram508_run16.bind (run row17503Orientation.signs 8 0x80918031819091309310905292a19381a251a9419031918021505198509890529271918095a87296905297a192a1a9819381903195a891a4))).map Grid.toRows)
private def box17503_3_gram508_run24 : Option (Grid 11) := box17503_3_gram508_run24Rows.map Grid.ofRows
private theorem box17503_3_gram508_run24_eq : (box17503_3_gram508_run16.bind (run row17503Orientation.signs 8 0x80918031819091309310905292a19381a251a9419031918021505198509890529271918095a87296905297a192a1a9819381903195a891a4)) = box17503_3_gram508_run24 := by decide +kernel

private def box17503_3_gram508_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram508_run24.bind (run row17503Orientation.signs 8 0x80918031819091309310905292a19381a251a9419031918021505198509890529271918095a87296))).map Grid.toRows)
private def box17503_3_gram508_run32 : Option (Grid 11) := box17503_3_gram508_run32Rows.map Grid.ofRows
private theorem box17503_3_gram508_run32_eq : (box17503_3_gram508_run24.bind (run row17503Orientation.signs 8 0x80918031819091309310905292a19381a251a9419031918021505198509890529271918095a87296)) = box17503_3_gram508_run32 := by decide +kernel

private def box17503_3_gram508_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram508_run32.bind (run row17503Orientation.signs 8 0x80918031819091309310905292a19381a251a94190319180))).map Grid.toRows)
private def box17503_3_gram508_run40 : Option (Grid 11) := box17503_3_gram508_run40Rows.map Grid.ofRows
private theorem box17503_3_gram508_run40_eq : (box17503_3_gram508_run32.bind (run row17503Orientation.signs 8 0x80918031819091309310905292a19381a251a94190319180)) = box17503_3_gram508_run40 := by decide +kernel

private def box17503_3_gram508_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram508_run40.bind (run row17503Orientation.signs 4 0x8091803181909130))).map Grid.toRows)
private def box17503_3_gram508_run48 : Option (Grid 11) := box17503_3_gram508_run48Rows.map Grid.ofRows
private theorem box17503_3_gram508_run48_eq : (box17503_3_gram508_run40.bind (run row17503Orientation.signs 4 0x8091803181909130)) = box17503_3_gram508_run48 := by decide +kernel

private theorem box17503_3_gram508_run : box17503_3_gram507_left.bind (run row17503Orientation.signs 52 0x80918031819091309310905292a19381a251a9419031918021505198509890529271918095a87296905297a192a1a9819381903195a891a4a98191a8a98591a495439381a98591a49543938191a8a9859543504354a1938143814081a25153a891a851a884a1a381) = box17503_3_gram508_run48 :=
  run_from_eq row17503Orientation.signs 8 44 0x80918031819091309310905292a19381a251a9419031918021505198509890529271918095a87296905297a192a1a9819381903195a891a4a98191a8a98591a495439381a98591a49543938191a8a9859543504354a1938143814081a25153a891a851a884a1a381 box17503_3_gram508_run0_eq (run_from_eq row17503Orientation.signs 8 36 0x80918031819091309310905292a19381a251a9419031918021505198509890529271918095a87296905297a192a1a9819381903195a891a4a98191a8a98591a495439381a98591a49543938191a8a9859543504354a19381 box17503_3_gram508_run8_eq (run_from_eq row17503Orientation.signs 8 28 0x80918031819091309310905292a19381a251a9419031918021505198509890529271918095a87296905297a192a1a9819381903195a891a4a98191a8a98591a495439381a98591a4 box17503_3_gram508_run16_eq (run_from_eq row17503Orientation.signs 8 20 0x80918031819091309310905292a19381a251a9419031918021505198509890529271918095a87296905297a192a1a9819381903195a891a4 box17503_3_gram508_run24_eq (run_from_eq row17503Orientation.signs 8 12 0x80918031819091309310905292a19381a251a9419031918021505198509890529271918095a87296 box17503_3_gram508_run32_eq (run_from_eq row17503Orientation.signs 8 4 0x80918031819091309310905292a19381a251a94190319180 box17503_3_gram508_run40_eq (box17503_3_gram508_run48_eq))))))

def box17503_3_gram508 : Tree 11 := .close 52 0x80918031819091309310905292a19381a251a9419031918021505198509890529271918095a87296905297a192a1a9819381903195a891a4a98191a8a98591a495439381a98591a49543938191a8a9859543504354a1938143814081a25153a891a851a884a1a381
private theorem box17503_3_gram508_checked : box17503_3_gram508.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram507_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram508_run (by decide +kernel)

private def box17503_3_gram509_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram507_right.bind (run row17503Orientation.signs 8 0x21a0a28582a0a28582a09543504354a14381a0814081a251a031903153a891a851a884a1a381))).map Grid.toRows)
private def box17503_3_gram509_run0 : Option (Grid 11) := box17503_3_gram509_run0Rows.map Grid.ofRows
private theorem box17503_3_gram509_run0_eq : (box17503_3_gram507_right.bind (run row17503Orientation.signs 8 0x21a0a28582a0a28582a09543504354a14381a0814081a251a031903153a891a851a884a1a381)) = box17503_3_gram509_run0 := by decide +kernel

private def box17503_3_gram509_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram509_run0.bind (run row17503Orientation.signs 8 0x21a0a28582a0a28582a09543504354a14381a0814081))).map Grid.toRows)
private def box17503_3_gram509_run8 : Option (Grid 11) := box17503_3_gram509_run8Rows.map Grid.ofRows
private theorem box17503_3_gram509_run8_eq : (box17503_3_gram509_run0.bind (run row17503Orientation.signs 8 0x21a0a28582a0a28582a09543504354a14381a0814081)) = box17503_3_gram509_run8 := by decide +kernel

private def box17503_3_gram509_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram509_run8.bind (run row17503Orientation.signs 3 0x21a0a28582a0))).map Grid.toRows)
private def box17503_3_gram509_run16 : Option (Grid 11) := box17503_3_gram509_run16Rows.map Grid.ofRows
private theorem box17503_3_gram509_run16_eq : (box17503_3_gram509_run8.bind (run row17503Orientation.signs 3 0x21a0a28582a0)) = box17503_3_gram509_run16 := by decide +kernel

private theorem box17503_3_gram509_run : box17503_3_gram507_right.bind (run row17503Orientation.signs 19 0x21a0a28582a0a28582a09543504354a14381a0814081a251a031903153a891a851a884a1a381) = box17503_3_gram509_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x21a0a28582a0a28582a09543504354a14381a0814081a251a031903153a891a851a884a1a381 box17503_3_gram509_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x21a0a28582a0a28582a09543504354a14381a0814081 box17503_3_gram509_run8_eq (box17503_3_gram509_run16_eq))

private def box17503_3_gram509_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram509_run16 0 0 1 8 (133703210831663) false).map Grid.toRows)
private def box17503_3_gram509_left : Option (Grid 11) := box17503_3_gram509_leftRows.map Grid.ofRows
private theorem box17503_3_gram509_left_eq : splitChild? row17503Orientation.signs box17503_3_gram509_run16 0 0 1 8 (133703210831663) false = box17503_3_gram509_left := by decide +kernel

private def box17503_3_gram509_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram509_run16 0 0 1 8 (133703210831663) true).map Grid.toRows)
private def box17503_3_gram509_right : Option (Grid 11) := box17503_3_gram509_rightRows.map Grid.ofRows
private theorem box17503_3_gram509_right_eq : splitChild? row17503Orientation.signs box17503_3_gram509_run16 0 0 1 8 (133703210831663) true = box17503_3_gram509_right := by decide +kernel

private def box17503_3_gram510_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram509_left.bind (run row17503Orientation.signs 8 0x905292a19081a94121a0918050a89184908491a2905284a192a140a1a981a0818031))).map Grid.toRows)
private def box17503_3_gram510_run0 : Option (Grid 11) := box17503_3_gram510_run0Rows.map Grid.ofRows
private theorem box17503_3_gram510_run0_eq : (box17503_3_gram509_left.bind (run row17503Orientation.signs 8 0x905292a19081a94121a0918050a89184908491a2905284a192a140a1a981a0818031)) = box17503_3_gram510_run0 := by decide +kernel

private def box17503_3_gram510_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram510_run0.bind (run row17503Orientation.signs 8 0x905292a19081a94121a0918050a891849084))).map Grid.toRows)
private def box17503_3_gram510_run8 : Option (Grid 11) := box17503_3_gram510_run8Rows.map Grid.ofRows
private theorem box17503_3_gram510_run8_eq : (box17503_3_gram510_run0.bind (run row17503Orientation.signs 8 0x905292a19081a94121a0918050a891849084)) = box17503_3_gram510_run8 := by decide +kernel

private def box17503_3_gram510_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram510_run8.bind (run row17503Orientation.signs 1 0x9052))).map Grid.toRows)
private def box17503_3_gram510_run16 : Option (Grid 11) := box17503_3_gram510_run16Rows.map Grid.ofRows
private theorem box17503_3_gram510_run16_eq : (box17503_3_gram510_run8.bind (run row17503Orientation.signs 1 0x9052)) = box17503_3_gram510_run16 := by decide +kernel

private theorem box17503_3_gram510_run : box17503_3_gram509_left.bind (run row17503Orientation.signs 17 0x905292a19081a94121a0918050a89184908491a2905284a192a140a1a981a0818031) = box17503_3_gram510_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x905292a19081a94121a0918050a89184908491a2905284a192a140a1a981a0818031 box17503_3_gram510_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x905292a19081a94121a0918050a891849084 box17503_3_gram510_run8_eq (box17503_3_gram510_run16_eq))

def box17503_3_gram510 : Tree 11 := .close 17 0x905292a19081a94121a0918050a89184908491a2905284a192a140a1a981a0818031
private theorem box17503_3_gram510_checked : box17503_3_gram510.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram509_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram510_run (by decide +kernel)

private def box17503_3_gram511_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram509_right.bind (run row17503Orientation.signs 8 0x90a292a19081a94121a09180908491a2905284a192a140a1a981a0818031))).map Grid.toRows)
private def box17503_3_gram511_run0 : Option (Grid 11) := box17503_3_gram511_run0Rows.map Grid.ofRows
private theorem box17503_3_gram511_run0_eq : (box17503_3_gram509_right.bind (run row17503Orientation.signs 8 0x90a292a19081a94121a09180908491a2905284a192a140a1a981a0818031)) = box17503_3_gram511_run0 := by decide +kernel

private def box17503_3_gram511_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram511_run0.bind (run row17503Orientation.signs 7 0x90a292a19081a94121a091809084))).map Grid.toRows)
private def box17503_3_gram511_run8 : Option (Grid 11) := box17503_3_gram511_run8Rows.map Grid.ofRows
private theorem box17503_3_gram511_run8_eq : (box17503_3_gram511_run0.bind (run row17503Orientation.signs 7 0x90a292a19081a94121a091809084)) = box17503_3_gram511_run8 := by decide +kernel

private theorem box17503_3_gram511_run : box17503_3_gram509_right.bind (run row17503Orientation.signs 15 0x90a292a19081a94121a09180908491a2905284a192a140a1a981a0818031) = box17503_3_gram511_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x90a292a19081a94121a09180908491a2905284a192a140a1a981a0818031 box17503_3_gram511_run0_eq (box17503_3_gram511_run8_eq)

def box17503_3_gram511 : Tree 11 := .close 15 0x90a292a19081a94121a09180908491a2905284a192a140a1a981a0818031
private theorem box17503_3_gram511_checked : box17503_3_gram511.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram509_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram511_run (by decide +kernel)

def box17503_3_gram509 : Tree 11 := .split 19 0x21a0a28582a0a28582a09543504354a14381a0814081a251a031903153a891a851a884a1a381 1 8 (133703210831663) box17503_3_gram510 box17503_3_gram511
private theorem box17503_3_gram509_checked : box17503_3_gram509.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram507_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram509_run box17503_3_gram509_left_eq box17503_3_gram509_right_eq box17503_3_gram510_checked box17503_3_gram511_checked

def box17503_3_gram507 : Tree 11 := .split 3 0x938191a451a4 8 10 (-105890682301291) box17503_3_gram508 box17503_3_gram509
private theorem box17503_3_gram507_checked : box17503_3_gram507.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram503_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram507_run box17503_3_gram507_left_eq box17503_3_gram507_right_eq box17503_3_gram508_checked box17503_3_gram509_checked

def box17503_3_gram503 : Tree 11 := .split 1 0x8031 1 10 (131618257127873) box17503_3_gram504 box17503_3_gram507
private theorem box17503_3_gram503_checked : box17503_3_gram503.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram495_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram503_run box17503_3_gram503_left_eq box17503_3_gram503_right_eq box17503_3_gram504_checked box17503_3_gram507_checked

def box17503_3_gram495 : Tree 11 := .split 0 0x0 1 8 (121256414159129) box17503_3_gram496 box17503_3_gram503
private theorem box17503_3_gram495_checked : box17503_3_gram495.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram473_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram495_run box17503_3_gram495_left_eq box17503_3_gram495_right_eq box17503_3_gram496_checked box17503_3_gram503_checked

def box17503_3_gram473 : Tree 11 := .split 3 0x91a451a4a041 8 10 (-118754469714583) box17503_3_gram474 box17503_3_gram495
theorem box17503_3_gram473_checked : box17503_3_gram473.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram447_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram473_run box17503_3_gram473_left_eq box17503_3_gram473_right_eq box17503_3_gram474_checked box17503_3_gram495_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
