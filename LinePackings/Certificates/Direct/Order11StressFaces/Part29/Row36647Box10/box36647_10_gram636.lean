module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box10.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box10.Bounds

/-! # Gram checks for row 36647 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36647_10_gram636_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram616_right.bind (run row36647Orientation.signs 2 0x8654a451))).map Grid.toRows)
private def box36647_10_gram636_run0 : Option (Grid 11) := box36647_10_gram636_run0Rows.map Grid.ofRows
private theorem box36647_10_gram636_run0_eq : (box36647_10_gram616_right.bind (run row36647Orientation.signs 2 0x8654a451)) = box36647_10_gram636_run0 := by decide +kernel

private theorem box36647_10_gram636_run : box36647_10_gram616_right.bind (run row36647Orientation.signs 2 0x8654a451) = box36647_10_gram636_run0 :=
  box36647_10_gram636_run0_eq

private def box36647_10_gram636_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram636_run0 0 0 4 6 (-173895602054987) false).map Grid.toRows)
private def box36647_10_gram636_left : Option (Grid 11) := box36647_10_gram636_leftRows.map Grid.ofRows
private theorem box36647_10_gram636_left_eq : splitChild? row36647Orientation.signs box36647_10_gram636_run0 0 0 4 6 (-173895602054987) false = box36647_10_gram636_left := by decide +kernel

private def box36647_10_gram636_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram636_run0 0 0 4 6 (-173895602054987) true).map Grid.toRows)
private def box36647_10_gram636_right : Option (Grid 11) := box36647_10_gram636_rightRows.map Grid.ofRows
private theorem box36647_10_gram636_right_eq : splitChild? row36647Orientation.signs box36647_10_gram636_run0 0 0 4 6 (-173895602054987) true = box36647_10_gram636_right := by decide +kernel

private def box36647_10_gram637_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram636_left.bind (run row36647Orientation.signs 8 0x618481a9a96121a66184615281a921a9a9649154a496986495648654))).map Grid.toRows)
private def box36647_10_gram637_run0 : Option (Grid 11) := box36647_10_gram637_run0Rows.map Grid.ofRows
private theorem box36647_10_gram637_run0_eq : (box36647_10_gram636_left.bind (run row36647Orientation.signs 8 0x618481a9a96121a66184615281a921a9a9649154a496986495648654)) = box36647_10_gram637_run0 := by decide +kernel

private def box36647_10_gram637_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram637_run0.bind (run row36647Orientation.signs 6 0x618481a9a96121a661846152))).map Grid.toRows)
private def box36647_10_gram637_run8 : Option (Grid 11) := box36647_10_gram637_run8Rows.map Grid.ofRows
private theorem box36647_10_gram637_run8_eq : (box36647_10_gram637_run0.bind (run row36647Orientation.signs 6 0x618481a9a96121a661846152)) = box36647_10_gram637_run8 := by decide +kernel

private theorem box36647_10_gram637_run : box36647_10_gram636_left.bind (run row36647Orientation.signs 14 0x618481a9a96121a66184615281a921a9a9649154a496986495648654) = box36647_10_gram637_run8 :=
  run_from_eq row36647Orientation.signs 8 6 0x618481a9a96121a66184615281a921a9a9649154a496986495648654 box36647_10_gram637_run0_eq (box36647_10_gram637_run8_eq)

private def box36647_10_gram637_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram637_run8 0 0 5 6 (86218335450390) false).map Grid.toRows)
private def box36647_10_gram637_left : Option (Grid 11) := box36647_10_gram637_leftRows.map Grid.ofRows
private theorem box36647_10_gram637_left_eq : splitChild? row36647Orientation.signs box36647_10_gram637_run8 0 0 5 6 (86218335450390) false = box36647_10_gram637_left := by decide +kernel

private def box36647_10_gram637_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram637_run8 0 0 5 6 (86218335450390) true).map Grid.toRows)
private def box36647_10_gram637_right : Option (Grid 11) := box36647_10_gram637_rightRows.map Grid.ofRows
private theorem box36647_10_gram637_right_eq : splitChild? row36647Orientation.signs box36647_10_gram637_run8 0 0 5 6 (86218335450390) true = box36647_10_gram637_right := by decide +kernel

private def box36647_10_gram638_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram637_left.bind (run row36647Orientation.signs 8 0x95a676949154a96195617451904195a6a265716521656152a961))).map Grid.toRows)
private def box36647_10_gram638_run0 : Option (Grid 11) := box36647_10_gram638_run0Rows.map Grid.ofRows
private theorem box36647_10_gram638_run0_eq : (box36647_10_gram637_left.bind (run row36647Orientation.signs 8 0x95a676949154a96195617451904195a6a265716521656152a961)) = box36647_10_gram638_run0 := by decide +kernel

private def box36647_10_gram638_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram638_run0.bind (run row36647Orientation.signs 5 0x95a676949154a9619561))).map Grid.toRows)
private def box36647_10_gram638_run8 : Option (Grid 11) := box36647_10_gram638_run8Rows.map Grid.ofRows
private theorem box36647_10_gram638_run8_eq : (box36647_10_gram638_run0.bind (run row36647Orientation.signs 5 0x95a676949154a9619561)) = box36647_10_gram638_run8 := by decide +kernel

private theorem box36647_10_gram638_run : box36647_10_gram637_left.bind (run row36647Orientation.signs 13 0x95a676949154a96195617451904195a6a265716521656152a961) = box36647_10_gram638_run8 :=
  run_from_eq row36647Orientation.signs 8 5 0x95a676949154a96195617451904195a6a265716521656152a961 box36647_10_gram638_run0_eq (box36647_10_gram638_run8_eq)

private def box36647_10_gram638_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram638_run8 0 0 4 5 (136319630653016) false).map Grid.toRows)
private def box36647_10_gram638_left : Option (Grid 11) := box36647_10_gram638_leftRows.map Grid.ofRows
private theorem box36647_10_gram638_left_eq : splitChild? row36647Orientation.signs box36647_10_gram638_run8 0 0 4 5 (136319630653016) false = box36647_10_gram638_left := by decide +kernel

private def box36647_10_gram638_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram638_run8 0 0 4 5 (136319630653016) true).map Grid.toRows)
private def box36647_10_gram638_right : Option (Grid 11) := box36647_10_gram638_rightRows.map Grid.ofRows
private theorem box36647_10_gram638_right_eq : splitChild? row36647Orientation.signs box36647_10_gram638_run8 0 0 4 5 (136319630653016) true = box36647_10_gram638_right := by decide +kernel

private def box36647_10_gram639_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram638_left.bind (run row36647Orientation.signs 8 0x705470835082408285428042504240a1a48080a9a08480738742a0427042a961405142a6a4757492a05292a6749672a5a7659154a7917691a9619561915471549562984292a6749692a450427691956182a642a6a46582549154715495614251))).map Grid.toRows)
private def box36647_10_gram639_run0 : Option (Grid 11) := box36647_10_gram639_run0Rows.map Grid.ofRows
private theorem box36647_10_gram639_run0_eq : (box36647_10_gram638_left.bind (run row36647Orientation.signs 8 0x705470835082408285428042504240a1a48080a9a08480738742a0427042a961405142a6a4757492a05292a6749672a5a7659154a7917691a9619561915471549562984292a6749692a450427691956182a642a6a46582549154715495614251)) = box36647_10_gram639_run0 := by decide +kernel

private def box36647_10_gram639_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram639_run0.bind (run row36647Orientation.signs 8 0x705470835082408285428042504240a1a48080a9a08480738742a0427042a961405142a6a4757492a05292a6749672a5a7659154a7917691a9619561915471549562984292a6749692a4504276919561))).map Grid.toRows)
private def box36647_10_gram639_run8 : Option (Grid 11) := box36647_10_gram639_run8Rows.map Grid.ofRows
private theorem box36647_10_gram639_run8_eq : (box36647_10_gram639_run0.bind (run row36647Orientation.signs 8 0x705470835082408285428042504240a1a48080a9a08480738742a0427042a961405142a6a4757492a05292a6749672a5a7659154a7917691a9619561915471549562984292a6749692a4504276919561)) = box36647_10_gram639_run8 := by decide +kernel

private def box36647_10_gram639_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram639_run8.bind (run row36647Orientation.signs 8 0x705470835082408285428042504240a1a48080a9a08480738742a0427042a961405142a6a4757492a05292a6749672a5a7659154a7917691a961956191547154))).map Grid.toRows)
private def box36647_10_gram639_run16 : Option (Grid 11) := box36647_10_gram639_run16Rows.map Grid.ofRows
private theorem box36647_10_gram639_run16_eq : (box36647_10_gram639_run8.bind (run row36647Orientation.signs 8 0x705470835082408285428042504240a1a48080a9a08480738742a0427042a961405142a6a4757492a05292a6749672a5a7659154a7917691a961956191547154)) = box36647_10_gram639_run16 := by decide +kernel

private def box36647_10_gram639_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram639_run16.bind (run row36647Orientation.signs 8 0x705470835082408285428042504240a1a48080a9a08480738742a0427042a961405142a6a4757492a05292a6749672a5))).map Grid.toRows)
private def box36647_10_gram639_run24 : Option (Grid 11) := box36647_10_gram639_run24Rows.map Grid.ofRows
private theorem box36647_10_gram639_run24_eq : (box36647_10_gram639_run16.bind (run row36647Orientation.signs 8 0x705470835082408285428042504240a1a48080a9a08480738742a0427042a961405142a6a4757492a05292a6749672a5)) = box36647_10_gram639_run24 := by decide +kernel

private def box36647_10_gram639_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram639_run24.bind (run row36647Orientation.signs 8 0x705470835082408285428042504240a1a48080a9a08480738742a0427042a961))).map Grid.toRows)
private def box36647_10_gram639_run32 : Option (Grid 11) := box36647_10_gram639_run32Rows.map Grid.ofRows
private theorem box36647_10_gram639_run32_eq : (box36647_10_gram639_run24.bind (run row36647Orientation.signs 8 0x705470835082408285428042504240a1a48080a9a08480738742a0427042a961)) = box36647_10_gram639_run32 := by decide +kernel

private def box36647_10_gram639_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram639_run32.bind (run row36647Orientation.signs 8 0x705470835082408285428042504240a1))).map Grid.toRows)
private def box36647_10_gram639_run40 : Option (Grid 11) := box36647_10_gram639_run40Rows.map Grid.ofRows
private theorem box36647_10_gram639_run40_eq : (box36647_10_gram639_run32.bind (run row36647Orientation.signs 8 0x705470835082408285428042504240a1)) = box36647_10_gram639_run40 := by decide +kernel

private theorem box36647_10_gram639_run : box36647_10_gram638_left.bind (run row36647Orientation.signs 48 0x705470835082408285428042504240a1a48080a9a08480738742a0427042a961405142a6a4757492a05292a6749672a5a7659154a7917691a9619561915471549562984292a6749692a450427691956182a642a6a46582549154715495614251) = box36647_10_gram639_run40 :=
  run_from_eq row36647Orientation.signs 8 40 0x705470835082408285428042504240a1a48080a9a08480738742a0427042a961405142a6a4757492a05292a6749672a5a7659154a7917691a9619561915471549562984292a6749692a450427691956182a642a6a46582549154715495614251 box36647_10_gram639_run0_eq (run_from_eq row36647Orientation.signs 8 32 0x705470835082408285428042504240a1a48080a9a08480738742a0427042a961405142a6a4757492a05292a6749672a5a7659154a7917691a9619561915471549562984292a6749692a4504276919561 box36647_10_gram639_run8_eq (run_from_eq row36647Orientation.signs 8 24 0x705470835082408285428042504240a1a48080a9a08480738742a0427042a961405142a6a4757492a05292a6749672a5a7659154a7917691a961956191547154 box36647_10_gram639_run16_eq (run_from_eq row36647Orientation.signs 8 16 0x705470835082408285428042504240a1a48080a9a08480738742a0427042a961405142a6a4757492a05292a6749672a5 box36647_10_gram639_run24_eq (run_from_eq row36647Orientation.signs 8 8 0x705470835082408285428042504240a1a48080a9a08480738742a0427042a961 box36647_10_gram639_run32_eq (box36647_10_gram639_run40_eq)))))

def box36647_10_gram639 : Tree 11 := .close 48 0x705470835082408285428042504240a1a48080a9a08480738742a0427042a961405142a6a4757492a05292a6749672a5a7659154a7917691a9619561915471549562984292a6749692a450427691956182a642a6a46582549154715495614251
private theorem box36647_10_gram639_checked : box36647_10_gram639.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram638_left = true :=
  Tree.checkToFrom_close_eq box36647_10_gram639_run (by decide +kernel)

private def box36647_10_gram640_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram638_right.bind (run row36647Orientation.signs 8 0x874374824382437287428732324074924382437240517496429672a5a76592a45042a7917691a96192a682a6a4658654825491547154956174514251))).map Grid.toRows)
private def box36647_10_gram640_run0 : Option (Grid 11) := box36647_10_gram640_run0Rows.map Grid.ofRows
private theorem box36647_10_gram640_run0_eq : (box36647_10_gram638_right.bind (run row36647Orientation.signs 8 0x874374824382437287428732324074924382437240517496429672a5a76592a45042a7917691a96192a682a6a4658654825491547154956174514251)) = box36647_10_gram640_run0 := by decide +kernel

private def box36647_10_gram640_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram640_run0.bind (run row36647Orientation.signs 8 0x874374824382437287428732324074924382437240517496429672a5a76592a45042a7917691a96192a682a6))).map Grid.toRows)
private def box36647_10_gram640_run8 : Option (Grid 11) := box36647_10_gram640_run8Rows.map Grid.ofRows
private theorem box36647_10_gram640_run8_eq : (box36647_10_gram640_run0.bind (run row36647Orientation.signs 8 0x874374824382437287428732324074924382437240517496429672a5a76592a45042a7917691a96192a682a6)) = box36647_10_gram640_run8 := by decide +kernel

private def box36647_10_gram640_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram640_run8.bind (run row36647Orientation.signs 8 0x874374824382437287428732324074924382437240517496429672a5))).map Grid.toRows)
private def box36647_10_gram640_run16 : Option (Grid 11) := box36647_10_gram640_run16Rows.map Grid.ofRows
private theorem box36647_10_gram640_run16_eq : (box36647_10_gram640_run8.bind (run row36647Orientation.signs 8 0x874374824382437287428732324074924382437240517496429672a5)) = box36647_10_gram640_run16 := by decide +kernel

private def box36647_10_gram640_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram640_run16.bind (run row36647Orientation.signs 6 0x874374824382437287428732))).map Grid.toRows)
private def box36647_10_gram640_run24 : Option (Grid 11) := box36647_10_gram640_run24Rows.map Grid.ofRows
private theorem box36647_10_gram640_run24_eq : (box36647_10_gram640_run16.bind (run row36647Orientation.signs 6 0x874374824382437287428732)) = box36647_10_gram640_run24 := by decide +kernel

private theorem box36647_10_gram640_run : box36647_10_gram638_right.bind (run row36647Orientation.signs 30 0x874374824382437287428732324074924382437240517496429672a5a76592a45042a7917691a96192a682a6a4658654825491547154956174514251) = box36647_10_gram640_run24 :=
  run_from_eq row36647Orientation.signs 8 22 0x874374824382437287428732324074924382437240517496429672a5a76592a45042a7917691a96192a682a6a4658654825491547154956174514251 box36647_10_gram640_run0_eq (run_from_eq row36647Orientation.signs 8 14 0x874374824382437287428732324074924382437240517496429672a5a76592a45042a7917691a96192a682a6 box36647_10_gram640_run8_eq (run_from_eq row36647Orientation.signs 8 6 0x874374824382437287428732324074924382437240517496429672a5 box36647_10_gram640_run16_eq (box36647_10_gram640_run24_eq)))

def box36647_10_gram640 : Tree 11 := .close 30 0x874374824382437287428732324074924382437240517496429672a5a76592a45042a7917691a96192a682a6a4658654825491547154956174514251
private theorem box36647_10_gram640_checked : box36647_10_gram640.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram638_right = true :=
  Tree.checkToFrom_close_eq box36647_10_gram640_run (by decide +kernel)

def box36647_10_gram638 : Tree 11 := .split 13 0x95a676949154a96195617451904195a6a265716521656152a961 4 5 (136319630653016) box36647_10_gram639 box36647_10_gram640
private theorem box36647_10_gram638_checked : box36647_10_gram638.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram637_left = true :=
  Tree.checkToFrom_split_eq box36647_10_gram638_run box36647_10_gram638_left_eq box36647_10_gram638_right_eq box36647_10_gram639_checked box36647_10_gram640_checked

private def box36647_10_gram641_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram637_right.bind (run row36647Orientation.signs 8 0x827572848274428382737482438243728742854287323240749243824372405132704296927692a470425042769142969276a475a76576947154749292a1a9614051749672a5a76591545042a7917691a961956191547154956174964296769491549561749676949154956295617496927692a47694825491547451425182a6a465a26571652165956486546152))).map Grid.toRows)
private def box36647_10_gram641_run0 : Option (Grid 11) := box36647_10_gram641_run0Rows.map Grid.ofRows
private theorem box36647_10_gram641_run0_eq : (box36647_10_gram637_right.bind (run row36647Orientation.signs 8 0x827572848274428382737482438243728742854287323240749243824372405132704296927692a470425042769142969276a475a76576947154749292a1a9614051749672a5a76591545042a7917691a961956191547154956174964296769491549561749676949154956295617496927692a47694825491547451425182a6a465a26571652165956486546152)) = box36647_10_gram641_run0 := by decide +kernel

private def box36647_10_gram641_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram641_run0.bind (run row36647Orientation.signs 8 0x827572848274428382737482438243728742854287323240749243824372405132704296927692a470425042769142969276a475a76576947154749292a1a9614051749672a5a76591545042a7917691a961956191547154956174964296769491549561749676949154956295617496927692a476948254915474514251))).map Grid.toRows)
private def box36647_10_gram641_run8 : Option (Grid 11) := box36647_10_gram641_run8Rows.map Grid.ofRows
private theorem box36647_10_gram641_run8_eq : (box36647_10_gram641_run0.bind (run row36647Orientation.signs 8 0x827572848274428382737482438243728742854287323240749243824372405132704296927692a470425042769142969276a475a76576947154749292a1a9614051749672a5a76591545042a7917691a961956191547154956174964296769491549561749676949154956295617496927692a476948254915474514251)) = box36647_10_gram641_run8 := by decide +kernel

private def box36647_10_gram641_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram641_run8.bind (run row36647Orientation.signs 8 0x827572848274428382737482438243728742854287323240749243824372405132704296927692a470425042769142969276a475a76576947154749292a1a9614051749672a5a76591545042a7917691a96195619154715495617496429676949154956174967694915495629561))).map Grid.toRows)
private def box36647_10_gram641_run16 : Option (Grid 11) := box36647_10_gram641_run16Rows.map Grid.ofRows
private theorem box36647_10_gram641_run16_eq : (box36647_10_gram641_run8.bind (run row36647Orientation.signs 8 0x827572848274428382737482438243728742854287323240749243824372405132704296927692a470425042769142969276a475a76576947154749292a1a9614051749672a5a76591545042a7917691a96195619154715495617496429676949154956174967694915495629561)) = box36647_10_gram641_run16 := by decide +kernel

private def box36647_10_gram641_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram641_run16.bind (run row36647Orientation.signs 8 0x827572848274428382737482438243728742854287323240749243824372405132704296927692a470425042769142969276a475a76576947154749292a1a9614051749672a5a76591545042a7917691a961956191547154956174964296))).map Grid.toRows)
private def box36647_10_gram641_run24 : Option (Grid 11) := box36647_10_gram641_run24Rows.map Grid.ofRows
private theorem box36647_10_gram641_run24_eq : (box36647_10_gram641_run16.bind (run row36647Orientation.signs 8 0x827572848274428382737482438243728742854287323240749243824372405132704296927692a470425042769142969276a475a76576947154749292a1a9614051749672a5a76591545042a7917691a961956191547154956174964296)) = box36647_10_gram641_run24 := by decide +kernel

private def box36647_10_gram641_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram641_run24.bind (run row36647Orientation.signs 8 0x827572848274428382737482438243728742854287323240749243824372405132704296927692a470425042769142969276a475a76576947154749292a1a9614051749672a5a76591545042a791))).map Grid.toRows)
private def box36647_10_gram641_run32 : Option (Grid 11) := box36647_10_gram641_run32Rows.map Grid.ofRows
private theorem box36647_10_gram641_run32_eq : (box36647_10_gram641_run24.bind (run row36647Orientation.signs 8 0x827572848274428382737482438243728742854287323240749243824372405132704296927692a470425042769142969276a475a76576947154749292a1a9614051749672a5a76591545042a791)) = box36647_10_gram641_run32 := by decide +kernel

private def box36647_10_gram641_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram641_run32.bind (run row36647Orientation.signs 8 0x827572848274428382737482438243728742854287323240749243824372405132704296927692a470425042769142969276a475a76576947154749292a1))).map Grid.toRows)
private def box36647_10_gram641_run40 : Option (Grid 11) := box36647_10_gram641_run40Rows.map Grid.ofRows
private theorem box36647_10_gram641_run40_eq : (box36647_10_gram641_run32.bind (run row36647Orientation.signs 8 0x827572848274428382737482438243728742854287323240749243824372405132704296927692a470425042769142969276a475a76576947154749292a1)) = box36647_10_gram641_run40 := by decide +kernel

private def box36647_10_gram641_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram641_run40.bind (run row36647Orientation.signs 8 0x827572848274428382737482438243728742854287323240749243824372405132704296927692a4704250427691))).map Grid.toRows)
private def box36647_10_gram641_run48 : Option (Grid 11) := box36647_10_gram641_run48Rows.map Grid.ofRows
private theorem box36647_10_gram641_run48_eq : (box36647_10_gram641_run40.bind (run row36647Orientation.signs 8 0x827572848274428382737482438243728742854287323240749243824372405132704296927692a4704250427691)) = box36647_10_gram641_run48 := by decide +kernel

private def box36647_10_gram641_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram641_run48.bind (run row36647Orientation.signs 8 0x827572848274428382737482438243728742854287323240749243824372))).map Grid.toRows)
private def box36647_10_gram641_run56 : Option (Grid 11) := box36647_10_gram641_run56Rows.map Grid.ofRows
private theorem box36647_10_gram641_run56_eq : (box36647_10_gram641_run48.bind (run row36647Orientation.signs 8 0x827572848274428382737482438243728742854287323240749243824372)) = box36647_10_gram641_run56 := by decide +kernel

private def box36647_10_gram641_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram641_run56.bind (run row36647Orientation.signs 7 0x8275728482744283827374824382))).map Grid.toRows)
private def box36647_10_gram641_run64 : Option (Grid 11) := box36647_10_gram641_run64Rows.map Grid.ofRows
private theorem box36647_10_gram641_run64_eq : (box36647_10_gram641_run56.bind (run row36647Orientation.signs 7 0x8275728482744283827374824382)) = box36647_10_gram641_run64 := by decide +kernel

private theorem box36647_10_gram641_run : box36647_10_gram637_right.bind (run row36647Orientation.signs 71 0x827572848274428382737482438243728742854287323240749243824372405132704296927692a470425042769142969276a475a76576947154749292a1a9614051749672a5a76591545042a7917691a961956191547154956174964296769491549561749676949154956295617496927692a47694825491547451425182a6a465a26571652165956486546152) = box36647_10_gram641_run64 :=
  run_from_eq row36647Orientation.signs 8 63 0x827572848274428382737482438243728742854287323240749243824372405132704296927692a470425042769142969276a475a76576947154749292a1a9614051749672a5a76591545042a7917691a961956191547154956174964296769491549561749676949154956295617496927692a47694825491547451425182a6a465a26571652165956486546152 box36647_10_gram641_run0_eq (run_from_eq row36647Orientation.signs 8 55 0x827572848274428382737482438243728742854287323240749243824372405132704296927692a470425042769142969276a475a76576947154749292a1a9614051749672a5a76591545042a7917691a961956191547154956174964296769491549561749676949154956295617496927692a476948254915474514251 box36647_10_gram641_run8_eq (run_from_eq row36647Orientation.signs 8 47 0x827572848274428382737482438243728742854287323240749243824372405132704296927692a470425042769142969276a475a76576947154749292a1a9614051749672a5a76591545042a7917691a96195619154715495617496429676949154956174967694915495629561 box36647_10_gram641_run16_eq (run_from_eq row36647Orientation.signs 8 39 0x827572848274428382737482438243728742854287323240749243824372405132704296927692a470425042769142969276a475a76576947154749292a1a9614051749672a5a76591545042a7917691a961956191547154956174964296 box36647_10_gram641_run24_eq (run_from_eq row36647Orientation.signs 8 31 0x827572848274428382737482438243728742854287323240749243824372405132704296927692a470425042769142969276a475a76576947154749292a1a9614051749672a5a76591545042a791 box36647_10_gram641_run32_eq (run_from_eq row36647Orientation.signs 8 23 0x827572848274428382737482438243728742854287323240749243824372405132704296927692a470425042769142969276a475a76576947154749292a1 box36647_10_gram641_run40_eq (run_from_eq row36647Orientation.signs 8 15 0x827572848274428382737482438243728742854287323240749243824372405132704296927692a4704250427691 box36647_10_gram641_run48_eq (run_from_eq row36647Orientation.signs 8 7 0x827572848274428382737482438243728742854287323240749243824372 box36647_10_gram641_run56_eq (box36647_10_gram641_run64_eq))))))))

def box36647_10_gram641 : Tree 11 := .close 71 0x827572848274428382737482438243728742854287323240749243824372405132704296927692a470425042769142969276a475a76576947154749292a1a9614051749672a5a76591545042a7917691a961956191547154956174964296769491549561749676949154956295617496927692a47694825491547451425182a6a465a26571652165956486546152
private theorem box36647_10_gram641_checked : box36647_10_gram641.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram637_right = true :=
  Tree.checkToFrom_close_eq box36647_10_gram641_run (by decide +kernel)

def box36647_10_gram637 : Tree 11 := .split 14 0x618481a9a96121a66184615281a921a9a9649154a496986495648654 5 6 (86218335450390) box36647_10_gram638 box36647_10_gram641
private theorem box36647_10_gram637_checked : box36647_10_gram637.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram636_left = true :=
  Tree.checkToFrom_split_eq box36647_10_gram637_run box36647_10_gram637_left_eq box36647_10_gram637_right_eq box36647_10_gram638_checked box36647_10_gram641_checked

private def box36647_10_gram642_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram636_right.bind (run row36647Orientation.signs 8 0xa791a961405161849164715450427451425181a97165216561846152a96181a921a661849164615281a921a66184a96181a96184a96181a96152a96121a66184615281a921a9915442a6a96498649564))).map Grid.toRows)
private def box36647_10_gram642_run0 : Option (Grid 11) := box36647_10_gram642_run0Rows.map Grid.ofRows
private theorem box36647_10_gram642_run0_eq : (box36647_10_gram636_right.bind (run row36647Orientation.signs 8 0xa791a961405161849164715450427451425181a97165216561846152a96181a921a661849164615281a921a66184a96181a96184a96181a96152a96121a66184615281a921a9915442a6a96498649564)) = box36647_10_gram642_run0 := by decide +kernel

private def box36647_10_gram642_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram642_run0.bind (run row36647Orientation.signs 8 0xa791a961405161849164715450427451425181a97165216561846152a96181a921a661849164615281a921a66184a96181a96184a96181a96152a96121a66184))).map Grid.toRows)
private def box36647_10_gram642_run8 : Option (Grid 11) := box36647_10_gram642_run8Rows.map Grid.ofRows
private theorem box36647_10_gram642_run8_eq : (box36647_10_gram642_run0.bind (run row36647Orientation.signs 8 0xa791a961405161849164715450427451425181a97165216561846152a96181a921a661849164615281a921a66184a96181a96184a96181a96152a96121a66184)) = box36647_10_gram642_run8 := by decide +kernel

private def box36647_10_gram642_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram642_run8.bind (run row36647Orientation.signs 8 0xa791a961405161849164715450427451425181a97165216561846152a96181a921a661849164615281a921a66184a961))).map Grid.toRows)
private def box36647_10_gram642_run16 : Option (Grid 11) := box36647_10_gram642_run16Rows.map Grid.ofRows
private theorem box36647_10_gram642_run16_eq : (box36647_10_gram642_run8.bind (run row36647Orientation.signs 8 0xa791a961405161849164715450427451425181a97165216561846152a96181a921a661849164615281a921a66184a961)) = box36647_10_gram642_run16 := by decide +kernel

private def box36647_10_gram642_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram642_run16.bind (run row36647Orientation.signs 8 0xa791a961405161849164715450427451425181a97165216561846152a96181a9))).map Grid.toRows)
private def box36647_10_gram642_run24 : Option (Grid 11) := box36647_10_gram642_run24Rows.map Grid.ofRows
private theorem box36647_10_gram642_run24_eq : (box36647_10_gram642_run16.bind (run row36647Orientation.signs 8 0xa791a961405161849164715450427451425181a97165216561846152a96181a9)) = box36647_10_gram642_run24 := by decide +kernel

private def box36647_10_gram642_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram642_run24.bind (run row36647Orientation.signs 8 0xa791a961405161849164715450427451))).map Grid.toRows)
private def box36647_10_gram642_run32 : Option (Grid 11) := box36647_10_gram642_run32Rows.map Grid.ofRows
private theorem box36647_10_gram642_run32_eq : (box36647_10_gram642_run24.bind (run row36647Orientation.signs 8 0xa791a961405161849164715450427451)) = box36647_10_gram642_run32 := by decide +kernel

private theorem box36647_10_gram642_run : box36647_10_gram636_right.bind (run row36647Orientation.signs 40 0xa791a961405161849164715450427451425181a97165216561846152a96181a921a661849164615281a921a66184a96181a96184a96181a96152a96121a66184615281a921a9915442a6a96498649564) = box36647_10_gram642_run32 :=
  run_from_eq row36647Orientation.signs 8 32 0xa791a961405161849164715450427451425181a97165216561846152a96181a921a661849164615281a921a66184a96181a96184a96181a96152a96121a66184615281a921a9915442a6a96498649564 box36647_10_gram642_run0_eq (run_from_eq row36647Orientation.signs 8 24 0xa791a961405161849164715450427451425181a97165216561846152a96181a921a661849164615281a921a66184a96181a96184a96181a96152a96121a66184 box36647_10_gram642_run8_eq (run_from_eq row36647Orientation.signs 8 16 0xa791a961405161849164715450427451425181a97165216561846152a96181a921a661849164615281a921a66184a961 box36647_10_gram642_run16_eq (run_from_eq row36647Orientation.signs 8 8 0xa791a961405161849164715450427451425181a97165216561846152a96181a9 box36647_10_gram642_run24_eq (box36647_10_gram642_run32_eq))))

private def box36647_10_gram642_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram642_run32 0 0 5 6 (86218335450390) false).map Grid.toRows)
private def box36647_10_gram642_left : Option (Grid 11) := box36647_10_gram642_leftRows.map Grid.ofRows
private theorem box36647_10_gram642_left_eq : splitChild? row36647Orientation.signs box36647_10_gram642_run32 0 0 5 6 (86218335450390) false = box36647_10_gram642_left := by decide +kernel

private def box36647_10_gram642_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram642_run32 0 0 5 6 (86218335450390) true).map Grid.toRows)
private def box36647_10_gram642_right : Option (Grid 11) := box36647_10_gram642_rightRows.map Grid.ofRows
private theorem box36647_10_gram642_right_eq : splitChild? row36647Orientation.signs box36647_10_gram642_run32 0 0 5 6 (86218335450390) true = box36647_10_gram642_right := by decide +kernel

private def box36647_10_gram643_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram642_left.bind (run row36647Orientation.signs 8 0x208480738742804270424251405182a6429672a5a76586a482a4926421547492a4625042a7917691429672a5719592a4a462a452a791a9619561425195a692a642a676a5a265a165216591646152))).map Grid.toRows)
private def box36647_10_gram643_run0 : Option (Grid 11) := box36647_10_gram643_run0Rows.map Grid.ofRows
private theorem box36647_10_gram643_run0_eq : (box36647_10_gram642_left.bind (run row36647Orientation.signs 8 0x208480738742804270424251405182a6429672a5a76586a482a4926421547492a4625042a7917691429672a5719592a4a462a452a791a9619561425195a692a642a676a5a265a165216591646152)) = box36647_10_gram643_run0 := by decide +kernel

private def box36647_10_gram643_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram643_run0.bind (run row36647Orientation.signs 8 0x208480738742804270424251405182a6429672a5a76586a482a4926421547492a4625042a7917691429672a5719592a4a462a452a791a9619561425195a6))).map Grid.toRows)
private def box36647_10_gram643_run8 : Option (Grid 11) := box36647_10_gram643_run8Rows.map Grid.ofRows
private theorem box36647_10_gram643_run8_eq : (box36647_10_gram643_run0.bind (run row36647Orientation.signs 8 0x208480738742804270424251405182a6429672a5a76586a482a4926421547492a4625042a7917691429672a5719592a4a462a452a791a9619561425195a6)) = box36647_10_gram643_run8 := by decide +kernel

private def box36647_10_gram643_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram643_run8.bind (run row36647Orientation.signs 8 0x208480738742804270424251405182a6429672a5a76586a482a4926421547492a4625042a7917691429672a57195))).map Grid.toRows)
private def box36647_10_gram643_run16 : Option (Grid 11) := box36647_10_gram643_run16Rows.map Grid.ofRows
private theorem box36647_10_gram643_run16_eq : (box36647_10_gram643_run8.bind (run row36647Orientation.signs 8 0x208480738742804270424251405182a6429672a5a76586a482a4926421547492a4625042a7917691429672a57195)) = box36647_10_gram643_run16 := by decide +kernel

private def box36647_10_gram643_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram643_run16.bind (run row36647Orientation.signs 8 0x208480738742804270424251405182a6429672a5a76586a482a492642154))).map Grid.toRows)
private def box36647_10_gram643_run24 : Option (Grid 11) := box36647_10_gram643_run24Rows.map Grid.ofRows
private theorem box36647_10_gram643_run24_eq : (box36647_10_gram643_run16.bind (run row36647Orientation.signs 8 0x208480738742804270424251405182a6429672a5a76586a482a492642154)) = box36647_10_gram643_run24 := by decide +kernel

private def box36647_10_gram643_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram643_run24.bind (run row36647Orientation.signs 7 0x2084807387428042704242514051))).map Grid.toRows)
private def box36647_10_gram643_run32 : Option (Grid 11) := box36647_10_gram643_run32Rows.map Grid.ofRows
private theorem box36647_10_gram643_run32_eq : (box36647_10_gram643_run24.bind (run row36647Orientation.signs 7 0x2084807387428042704242514051)) = box36647_10_gram643_run32 := by decide +kernel

private theorem box36647_10_gram643_run : box36647_10_gram642_left.bind (run row36647Orientation.signs 39 0x208480738742804270424251405182a6429672a5a76586a482a4926421547492a4625042a7917691429672a5719592a4a462a452a791a9619561425195a692a642a676a5a265a165216591646152) = box36647_10_gram643_run32 :=
  run_from_eq row36647Orientation.signs 8 31 0x208480738742804270424251405182a6429672a5a76586a482a4926421547492a4625042a7917691429672a5719592a4a462a452a791a9619561425195a692a642a676a5a265a165216591646152 box36647_10_gram643_run0_eq (run_from_eq row36647Orientation.signs 8 23 0x208480738742804270424251405182a6429672a5a76586a482a4926421547492a4625042a7917691429672a5719592a4a462a452a791a9619561425195a6 box36647_10_gram643_run8_eq (run_from_eq row36647Orientation.signs 8 15 0x208480738742804270424251405182a6429672a5a76586a482a4926421547492a4625042a7917691429672a57195 box36647_10_gram643_run16_eq (run_from_eq row36647Orientation.signs 8 7 0x208480738742804270424251405182a6429672a5a76586a482a492642154 box36647_10_gram643_run24_eq (box36647_10_gram643_run32_eq))))

def box36647_10_gram643 : Tree 11 := .close 39 0x208480738742804270424251405182a6429672a5a76586a482a4926421547492a4625042a7917691429672a5719592a4a462a452a791a9619561425195a692a642a676a5a265a165216591646152
private theorem box36647_10_gram643_checked : box36647_10_gram643.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram642_left = true :=
  Tree.checkToFrom_close_eq box36647_10_gram643_run (by decide +kernel)

private def box36647_10_gram644_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram642_right.bind (run row36647Orientation.signs 8 0x43213240213043203120429632a431a492644382a342a46140513240321082a64296927692a482544372a46250428691769174514251312042a676a572a5a265a1657165216591646152))).map Grid.toRows)
private def box36647_10_gram644_run0 : Option (Grid 11) := box36647_10_gram644_run0Rows.map Grid.ofRows
private theorem box36647_10_gram644_run0_eq : (box36647_10_gram642_right.bind (run row36647Orientation.signs 8 0x43213240213043203120429632a431a492644382a342a46140513240321082a64296927692a482544372a46250428691769174514251312042a676a572a5a265a1657165216591646152)) = box36647_10_gram644_run0 := by decide +kernel

private def box36647_10_gram644_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram644_run0.bind (run row36647Orientation.signs 8 0x43213240213043203120429632a431a492644382a342a46140513240321082a64296927692a482544372a46250428691769174514251312042a6))).map Grid.toRows)
private def box36647_10_gram644_run8 : Option (Grid 11) := box36647_10_gram644_run8Rows.map Grid.ofRows
private theorem box36647_10_gram644_run8_eq : (box36647_10_gram644_run0.bind (run row36647Orientation.signs 8 0x43213240213043203120429632a431a492644382a342a46140513240321082a64296927692a482544372a46250428691769174514251312042a6)) = box36647_10_gram644_run8 := by decide +kernel

private def box36647_10_gram644_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram644_run8.bind (run row36647Orientation.signs 8 0x43213240213043203120429632a431a492644382a342a46140513240321082a64296927692a482544372))).map Grid.toRows)
private def box36647_10_gram644_run16 : Option (Grid 11) := box36647_10_gram644_run16Rows.map Grid.ofRows
private theorem box36647_10_gram644_run16_eq : (box36647_10_gram644_run8.bind (run row36647Orientation.signs 8 0x43213240213043203120429632a431a492644382a342a46140513240321082a64296927692a482544372)) = box36647_10_gram644_run16 := by decide +kernel

private def box36647_10_gram644_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram644_run16.bind (run row36647Orientation.signs 8 0x43213240213043203120429632a431a492644382a342a4614051))).map Grid.toRows)
private def box36647_10_gram644_run24 : Option (Grid 11) := box36647_10_gram644_run24Rows.map Grid.ofRows
private theorem box36647_10_gram644_run24_eq : (box36647_10_gram644_run16.bind (run row36647Orientation.signs 8 0x43213240213043203120429632a431a492644382a342a4614051)) = box36647_10_gram644_run24 := by decide +kernel

private def box36647_10_gram644_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram644_run24.bind (run row36647Orientation.signs 5 0x43213240213043203120))).map Grid.toRows)
private def box36647_10_gram644_run32 : Option (Grid 11) := box36647_10_gram644_run32Rows.map Grid.ofRows
private theorem box36647_10_gram644_run32_eq : (box36647_10_gram644_run24.bind (run row36647Orientation.signs 5 0x43213240213043203120)) = box36647_10_gram644_run32 := by decide +kernel

private theorem box36647_10_gram644_run : box36647_10_gram642_right.bind (run row36647Orientation.signs 37 0x43213240213043203120429632a431a492644382a342a46140513240321082a64296927692a482544372a46250428691769174514251312042a676a572a5a265a1657165216591646152) = box36647_10_gram644_run32 :=
  run_from_eq row36647Orientation.signs 8 29 0x43213240213043203120429632a431a492644382a342a46140513240321082a64296927692a482544372a46250428691769174514251312042a676a572a5a265a1657165216591646152 box36647_10_gram644_run0_eq (run_from_eq row36647Orientation.signs 8 21 0x43213240213043203120429632a431a492644382a342a46140513240321082a64296927692a482544372a46250428691769174514251312042a6 box36647_10_gram644_run8_eq (run_from_eq row36647Orientation.signs 8 13 0x43213240213043203120429632a431a492644382a342a46140513240321082a64296927692a482544372 box36647_10_gram644_run16_eq (run_from_eq row36647Orientation.signs 8 5 0x43213240213043203120429632a431a492644382a342a4614051 box36647_10_gram644_run24_eq (box36647_10_gram644_run32_eq))))

def box36647_10_gram644 : Tree 11 := .close 37 0x43213240213043203120429632a431a492644382a342a46140513240321082a64296927692a482544372a46250428691769174514251312042a676a572a5a265a1657165216591646152
private theorem box36647_10_gram644_checked : box36647_10_gram644.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram642_right = true :=
  Tree.checkToFrom_close_eq box36647_10_gram644_run (by decide +kernel)

def box36647_10_gram642 : Tree 11 := .split 40 0xa791a961405161849164715450427451425181a97165216561846152a96181a921a661849164615281a921a66184a96181a96184a96181a96152a96121a66184615281a921a9915442a6a96498649564 5 6 (86218335450390) box36647_10_gram643 box36647_10_gram644
private theorem box36647_10_gram642_checked : box36647_10_gram642.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram636_right = true :=
  Tree.checkToFrom_split_eq box36647_10_gram642_run box36647_10_gram642_left_eq box36647_10_gram642_right_eq box36647_10_gram643_checked box36647_10_gram644_checked

def box36647_10_gram636 : Tree 11 := .split 2 0x8654a451 4 6 (-173895602054987) box36647_10_gram637 box36647_10_gram642
theorem box36647_10_gram636_checked : box36647_10_gram636.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram616_right = true :=
  Tree.checkToFrom_split_eq box36647_10_gram636_run box36647_10_gram636_left_eq box36647_10_gram636_right_eq box36647_10_gram637_checked box36647_10_gram642_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
