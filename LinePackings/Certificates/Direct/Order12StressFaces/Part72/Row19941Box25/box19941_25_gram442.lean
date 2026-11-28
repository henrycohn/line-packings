module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box25.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box25.Bounds

/-! # Gram checks for row 19941 on coherence interval 25

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box19941_25_gram442_run : box19941_25_gram406_right.bind (run row19941Orientation.signs 0 0x0) = box19941_25_gram406_right :=
  run_from_zero row19941Orientation.signs 0 box19941_25_gram406_right

private def box19941_25_gram442_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram406_right 0 0 3 11 (-80129160380116) false).map Grid.toRows)
private def box19941_25_gram442_left : Option (Grid 12) := box19941_25_gram442_leftRows.map Grid.ofRows
private theorem box19941_25_gram442_left_eq : splitChild? row19941Orientation.signs box19941_25_gram406_right 0 0 3 11 (-80129160380116) false = box19941_25_gram442_left := by decide +kernel

private def box19941_25_gram442_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram406_right 0 0 3 11 (-80129160380116) true).map Grid.toRows)
private def box19941_25_gram442_right : Option (Grid 12) := box19941_25_gram442_rightRows.map Grid.ofRows
private theorem box19941_25_gram442_right_eq : splitChild? row19941Orientation.signs box19941_25_gram406_right 0 0 3 11 (-80129160380116) true = box19941_25_gram442_right := by decide +kernel

private def box19941_25_gram443_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram442_left.bind (run row19941Orientation.signs 2 0x74bab731))).map Grid.toRows)
private def box19941_25_gram443_run0 : Option (Grid 12) := box19941_25_gram443_run0Rows.map Grid.ofRows
private theorem box19941_25_gram443_run0_eq : (box19941_25_gram442_left.bind (run row19941Orientation.signs 2 0x74bab731)) = box19941_25_gram443_run0 := by decide +kernel

private theorem box19941_25_gram443_run : box19941_25_gram442_left.bind (run row19941Orientation.signs 2 0x74bab731) = box19941_25_gram443_run0 :=
  box19941_25_gram443_run0_eq

private def box19941_25_gram443_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram443_run0 0 0 4 11 (163226658534249) false).map Grid.toRows)
private def box19941_25_gram443_left : Option (Grid 12) := box19941_25_gram443_leftRows.map Grid.ofRows
private theorem box19941_25_gram443_left_eq : splitChild? row19941Orientation.signs box19941_25_gram443_run0 0 0 4 11 (163226658534249) false = box19941_25_gram443_left := by decide +kernel

private def box19941_25_gram443_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram443_run0 0 0 4 11 (163226658534249) true).map Grid.toRows)
private def box19941_25_gram443_right : Option (Grid 12) := box19941_25_gram443_rightRows.map Grid.ofRows
private theorem box19941_25_gram443_right_eq : splitChild? row19941Orientation.signs box19941_25_gram443_run0 0 0 4 11 (163226658534249) true = box19941_25_gram443_right := by decide +kernel

private theorem box19941_25_gram444_run : box19941_25_gram443_left.bind (run row19941Orientation.signs 0 0x0) = box19941_25_gram443_left :=
  run_from_zero row19941Orientation.signs 0 box19941_25_gram443_left

private def box19941_25_gram444_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram443_left 0 0 1 11 (149799780522046) false).map Grid.toRows)
private def box19941_25_gram444_left : Option (Grid 12) := box19941_25_gram444_leftRows.map Grid.ofRows
private theorem box19941_25_gram444_left_eq : splitChild? row19941Orientation.signs box19941_25_gram443_left 0 0 1 11 (149799780522046) false = box19941_25_gram444_left := by decide +kernel

private def box19941_25_gram444_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram443_left 0 0 1 11 (149799780522046) true).map Grid.toRows)
private def box19941_25_gram444_right : Option (Grid 12) := box19941_25_gram444_rightRows.map Grid.ofRows
private theorem box19941_25_gram444_right_eq : splitChild? row19941Orientation.signs box19941_25_gram443_left 0 0 1 11 (149799780522046) true = box19941_25_gram444_right := by decide +kernel

private def box19941_25_gram445_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram444_left.bind (run row19941Orientation.signs 12 0x847164a78794b974874184b074ba81b343b1b351b051b731))).map Grid.toRows)
private def box19941_25_gram445_run0 : Option (Grid 12) := box19941_25_gram445_run0Rows.map Grid.ofRows
private theorem box19941_25_gram445_run0_eq : (box19941_25_gram444_left.bind (run row19941Orientation.signs 12 0x847164a78794b974874184b074ba81b343b1b351b051b731)) = box19941_25_gram445_run0 := by decide +kernel

private theorem box19941_25_gram445_run : box19941_25_gram444_left.bind (run row19941Orientation.signs 12 0x847164a78794b974874184b074ba81b343b1b351b051b731) = box19941_25_gram445_run0 :=
  box19941_25_gram445_run0_eq

private def box19941_25_gram445_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram445_run0 0 0 3 11 (-106595320005804) false).map Grid.toRows)
private def box19941_25_gram445_left : Option (Grid 12) := box19941_25_gram445_leftRows.map Grid.ofRows
private theorem box19941_25_gram445_left_eq : splitChild? row19941Orientation.signs box19941_25_gram445_run0 0 0 3 11 (-106595320005804) false = box19941_25_gram445_left := by decide +kernel

private def box19941_25_gram445_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram445_run0 0 0 3 11 (-106595320005804) true).map Grid.toRows)
private def box19941_25_gram445_right : Option (Grid 12) := box19941_25_gram445_rightRows.map Grid.ofRows
private theorem box19941_25_gram445_right_eq : splitChild? row19941Orientation.signs box19941_25_gram445_run0 0 0 3 11 (-106595320005804) true = box19941_25_gram445_right := by decide +kernel

private def box19941_25_gram446_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram445_left.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_25_gram446_run0 : Option (Grid 12) := box19941_25_gram446_run0Rows.map Grid.ofRows
private theorem box19941_25_gram446_run0_eq : (box19941_25_gram445_left.bind (run row19941Orientation.signs 1 0xb031)) = box19941_25_gram446_run0 := by decide +kernel

private theorem box19941_25_gram446_run : box19941_25_gram445_left.bind (run row19941Orientation.signs 1 0xb031) = box19941_25_gram446_run0 :=
  box19941_25_gram446_run0_eq

def box19941_25_gram446 : Tree 12 := .close 1 0xb031
private theorem box19941_25_gram446_checked : box19941_25_gram446.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram445_left = true :=
  Tree.checkToFrom_close_eq box19941_25_gram446_run (by decide +kernel)

private def box19941_25_gram447_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram445_right.bind (run row19941Orientation.signs 32 0x7192713272919261974072407230213032104296219670946184917490626152653286918491639164816081976192314231403184b02130321021966184917461526532869184916391439164819731403184b0917490748073615265328691849163914391937192719041973161949174978370818671874184b093b8918481b3b031))).map Grid.toRows)
private def box19941_25_gram447_run0 : Option (Grid 12) := box19941_25_gram447_run0Rows.map Grid.ofRows
private theorem box19941_25_gram447_run0_eq : (box19941_25_gram445_right.bind (run row19941Orientation.signs 32 0x7192713272919261974072407230213032104296219670946184917490626152653286918491639164816081976192314231403184b02130321021966184917461526532869184916391439164819731403184b0917490748073615265328691849163914391937192719041973161949174978370818671874184b093b8918481b3b031)) = box19941_25_gram447_run0 := by decide +kernel

private def box19941_25_gram447_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram447_run0.bind (run row19941Orientation.signs 32 0x7192713272919261974072407230213032104296219670946184917490626152653286918491639164816081976192314231403184b02130321021966184917461526532))).map Grid.toRows)
private def box19941_25_gram447_run32 : Option (Grid 12) := box19941_25_gram447_run32Rows.map Grid.ofRows
private theorem box19941_25_gram447_run32_eq : (box19941_25_gram447_run0.bind (run row19941Orientation.signs 32 0x7192713272919261974072407230213032104296219670946184917490626152653286918491639164816081976192314231403184b02130321021966184917461526532)) = box19941_25_gram447_run32 := by decide +kernel

private def box19941_25_gram447_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram447_run32.bind (run row19941Orientation.signs 2 0x71927132))).map Grid.toRows)
private def box19941_25_gram447_run64 : Option (Grid 12) := box19941_25_gram447_run64Rows.map Grid.ofRows
private theorem box19941_25_gram447_run64_eq : (box19941_25_gram447_run32.bind (run row19941Orientation.signs 2 0x71927132)) = box19941_25_gram447_run64 := by decide +kernel

private theorem box19941_25_gram447_run : box19941_25_gram445_right.bind (run row19941Orientation.signs 66 0x7192713272919261974072407230213032104296219670946184917490626152653286918491639164816081976192314231403184b02130321021966184917461526532869184916391439164819731403184b0917490748073615265328691849163914391937192719041973161949174978370818671874184b093b8918481b3b031) = box19941_25_gram447_run64 :=
  run_from_eq row19941Orientation.signs 32 34 0x7192713272919261974072407230213032104296219670946184917490626152653286918491639164816081976192314231403184b02130321021966184917461526532869184916391439164819731403184b0917490748073615265328691849163914391937192719041973161949174978370818671874184b093b8918481b3b031 box19941_25_gram447_run0_eq (run_from_eq row19941Orientation.signs 32 2 0x7192713272919261974072407230213032104296219670946184917490626152653286918491639164816081976192314231403184b02130321021966184917461526532 box19941_25_gram447_run32_eq (box19941_25_gram447_run64_eq))

def box19941_25_gram447 : Tree 12 := .close 66 0x7192713272919261974072407230213032104296219670946184917490626152653286918491639164816081976192314231403184b02130321021966184917461526532869184916391439164819731403184b0917490748073615265328691849163914391937192719041973161949174978370818671874184b093b8918481b3b031
private theorem box19941_25_gram447_checked : box19941_25_gram447.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram445_right = true :=
  Tree.checkToFrom_close_eq box19941_25_gram447_run (by decide +kernel)

def box19941_25_gram445 : Tree 12 := .split 12 0x847164a78794b974874184b074ba81b343b1b351b051b731 3 11 (-106595320005804) box19941_25_gram446 box19941_25_gram447
private theorem box19941_25_gram445_checked : box19941_25_gram445.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram444_left = true :=
  Tree.checkToFrom_split_eq box19941_25_gram445_run box19941_25_gram445_left_eq box19941_25_gram445_right_eq box19941_25_gram446_checked box19941_25_gram447_checked

private def box19941_25_gram448_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram444_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_25_gram448_run0 : Option (Grid 12) := box19941_25_gram448_run0Rows.map Grid.ofRows
private theorem box19941_25_gram448_run0_eq : (box19941_25_gram444_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_25_gram448_run0 := by decide +kernel

private theorem box19941_25_gram448_run : box19941_25_gram444_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_25_gram448_run0 :=
  box19941_25_gram448_run0_eq

def box19941_25_gram448 : Tree 12 := .close 1 0xb031
private theorem box19941_25_gram448_checked : box19941_25_gram448.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram444_right = true :=
  Tree.checkToFrom_close_eq box19941_25_gram448_run (by decide +kernel)

def box19941_25_gram444 : Tree 12 := .split 0 0x0 1 11 (149799780522046) box19941_25_gram445 box19941_25_gram448
private theorem box19941_25_gram444_checked : box19941_25_gram444.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram443_left = true :=
  Tree.checkToFrom_split_eq box19941_25_gram444_run box19941_25_gram444_left_eq box19941_25_gram444_right_eq box19941_25_gram445_checked box19941_25_gram448_checked

private def box19941_25_gram449_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram443_right.bind (run row19941Orientation.signs 5 0x74ba74b9b49797b4b794))).map Grid.toRows)
private def box19941_25_gram449_run0 : Option (Grid 12) := box19941_25_gram449_run0Rows.map Grid.ofRows
private theorem box19941_25_gram449_run0_eq : (box19941_25_gram443_right.bind (run row19941Orientation.signs 5 0x74ba74b9b49797b4b794)) = box19941_25_gram449_run0 := by decide +kernel

private theorem box19941_25_gram449_run : box19941_25_gram443_right.bind (run row19941Orientation.signs 5 0x74ba74b9b49797b4b794) = box19941_25_gram449_run0 :=
  box19941_25_gram449_run0_eq

def box19941_25_gram449 : Tree 12 := .close 5 0x74ba74b9b49797b4b794
private theorem box19941_25_gram449_checked : box19941_25_gram449.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram443_right = true :=
  Tree.checkToFrom_close_eq box19941_25_gram449_run (by decide +kernel)

def box19941_25_gram443 : Tree 12 := .split 2 0x74bab731 4 11 (163226658534249) box19941_25_gram444 box19941_25_gram449
private theorem box19941_25_gram443_checked : box19941_25_gram443.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram442_left = true :=
  Tree.checkToFrom_split_eq box19941_25_gram443_run box19941_25_gram443_left_eq box19941_25_gram443_right_eq box19941_25_gram444_checked box19941_25_gram449_checked

private def box19941_25_gram450_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram442_right.bind (run row19941Orientation.signs 2 0xb083b253))).map Grid.toRows)
private def box19941_25_gram450_run0 : Option (Grid 12) := box19941_25_gram450_run0Rows.map Grid.ofRows
private theorem box19941_25_gram450_run0_eq : (box19941_25_gram442_right.bind (run row19941Orientation.signs 2 0xb083b253)) = box19941_25_gram450_run0 := by decide +kernel

private theorem box19941_25_gram450_run : box19941_25_gram442_right.bind (run row19941Orientation.signs 2 0xb083b253) = box19941_25_gram450_run0 :=
  box19941_25_gram450_run0_eq

private def box19941_25_gram450_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram450_run0 0 0 1 11 (163226658534249) false).map Grid.toRows)
private def box19941_25_gram450_left : Option (Grid 12) := box19941_25_gram450_leftRows.map Grid.ofRows
private theorem box19941_25_gram450_left_eq : splitChild? row19941Orientation.signs box19941_25_gram450_run0 0 0 1 11 (163226658534249) false = box19941_25_gram450_left := by decide +kernel

private def box19941_25_gram450_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram450_run0 0 0 1 11 (163226658534249) true).map Grid.toRows)
private def box19941_25_gram450_right : Option (Grid 12) := box19941_25_gram450_rightRows.map Grid.ofRows
private theorem box19941_25_gram450_right_eq : splitChild? row19941Orientation.signs box19941_25_gram450_run0 0 0 1 11 (163226658534249) true = box19941_25_gram450_right := by decide +kernel

private def box19941_25_gram451_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram450_left.bind (run row19941Orientation.signs 1 0xb051))).map Grid.toRows)
private def box19941_25_gram451_run0 : Option (Grid 12) := box19941_25_gram451_run0Rows.map Grid.ofRows
private theorem box19941_25_gram451_run0_eq : (box19941_25_gram450_left.bind (run row19941Orientation.signs 1 0xb051)) = box19941_25_gram451_run0 := by decide +kernel

private theorem box19941_25_gram451_run : box19941_25_gram450_left.bind (run row19941Orientation.signs 1 0xb051) = box19941_25_gram451_run0 :=
  box19941_25_gram451_run0_eq

private def box19941_25_gram451_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram451_run0 0 0 4 11 (163226658534249) false).map Grid.toRows)
private def box19941_25_gram451_left : Option (Grid 12) := box19941_25_gram451_leftRows.map Grid.ofRows
private theorem box19941_25_gram451_left_eq : splitChild? row19941Orientation.signs box19941_25_gram451_run0 0 0 4 11 (163226658534249) false = box19941_25_gram451_left := by decide +kernel

private def box19941_25_gram451_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram451_run0 0 0 4 11 (163226658534249) true).map Grid.toRows)
private def box19941_25_gram451_right : Option (Grid 12) := box19941_25_gram451_rightRows.map Grid.ofRows
private theorem box19941_25_gram451_right_eq : splitChild? row19941Orientation.signs box19941_25_gram451_run0 0 0 4 11 (163226658534249) true = box19941_25_gram451_right := by decide +kernel

private theorem box19941_25_gram452_run : box19941_25_gram451_left.bind (run row19941Orientation.signs 0 0x0) = box19941_25_gram451_left :=
  run_from_zero row19941Orientation.signs 0 box19941_25_gram451_left

private def box19941_25_gram452_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram451_left 0 0 3 11 (-53632072365597) false).map Grid.toRows)
private def box19941_25_gram452_left : Option (Grid 12) := box19941_25_gram452_leftRows.map Grid.ofRows
private theorem box19941_25_gram452_left_eq : splitChild? row19941Orientation.signs box19941_25_gram451_left 0 0 3 11 (-53632072365597) false = box19941_25_gram452_left := by decide +kernel

private def box19941_25_gram452_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram451_left 0 0 3 11 (-53632072365597) true).map Grid.toRows)
private def box19941_25_gram452_right : Option (Grid 12) := box19941_25_gram452_rightRows.map Grid.ofRows
private theorem box19941_25_gram452_right_eq : splitChild? row19941Orientation.signs box19941_25_gram451_left 0 0 3 11 (-53632072365597) true = box19941_25_gram452_right := by decide +kernel

private def box19941_25_gram453_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram452_left.bind (run row19941Orientation.signs 5 0x708143ba87b381b3b253))).map Grid.toRows)
private def box19941_25_gram453_run0 : Option (Grid 12) := box19941_25_gram453_run0Rows.map Grid.ofRows
private theorem box19941_25_gram453_run0_eq : (box19941_25_gram452_left.bind (run row19941Orientation.signs 5 0x708143ba87b381b3b253)) = box19941_25_gram453_run0 := by decide +kernel

private theorem box19941_25_gram453_run : box19941_25_gram452_left.bind (run row19941Orientation.signs 5 0x708143ba87b381b3b253) = box19941_25_gram453_run0 :=
  box19941_25_gram453_run0_eq

private def box19941_25_gram453_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram453_run0 0 0 1 11 (140544712837054) false).map Grid.toRows)
private def box19941_25_gram453_left : Option (Grid 12) := box19941_25_gram453_leftRows.map Grid.ofRows
private theorem box19941_25_gram453_left_eq : splitChild? row19941Orientation.signs box19941_25_gram453_run0 0 0 1 11 (140544712837054) false = box19941_25_gram453_left := by decide +kernel

private def box19941_25_gram453_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram453_run0 0 0 1 11 (140544712837054) true).map Grid.toRows)
private def box19941_25_gram453_right : Option (Grid 12) := box19941_25_gram453_rightRows.map Grid.ofRows
private theorem box19941_25_gram453_right_eq : splitChild? row19941Orientation.signs box19941_25_gram453_run0 0 0 1 11 (140544712837054) true = box19941_25_gram453_right := by decide +kernel

private def box19941_25_gram454_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram453_left.bind (run row19941Orientation.signs 32 0x317661b563a5a365a39471946194a9749174a5b39173a653653264b1b6916391439193719731321074ba21b993b8a3b7b6a7a69764977194b974a974917492b397839173615361526532b74174ba63b993b8b6a7b974a67487b3b74174bab74174baa5b1b730a1b4b051b731))).map Grid.toRows)
private def box19941_25_gram454_run0 : Option (Grid 12) := box19941_25_gram454_run0Rows.map Grid.ofRows
private theorem box19941_25_gram454_run0_eq : (box19941_25_gram453_left.bind (run row19941Orientation.signs 32 0x317661b563a5a365a39471946194a9749174a5b39173a653653264b1b6916391439193719731321074ba21b993b8a3b7b6a7a69764977194b974a974917492b397839173615361526532b74174ba63b993b8b6a7b974a67487b3b74174bab74174baa5b1b730a1b4b051b731)) = box19941_25_gram454_run0 := by decide +kernel

private def box19941_25_gram454_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram454_run0.bind (run row19941Orientation.signs 22 0x317661b563a5a365a39471946194a9749174a5b39173a653653264b1b6916391439193719731321074ba21b9))).map Grid.toRows)
private def box19941_25_gram454_run32 : Option (Grid 12) := box19941_25_gram454_run32Rows.map Grid.ofRows
private theorem box19941_25_gram454_run32_eq : (box19941_25_gram454_run0.bind (run row19941Orientation.signs 22 0x317661b563a5a365a39471946194a9749174a5b39173a653653264b1b6916391439193719731321074ba21b9)) = box19941_25_gram454_run32 := by decide +kernel

private theorem box19941_25_gram454_run : box19941_25_gram453_left.bind (run row19941Orientation.signs 54 0x317661b563a5a365a39471946194a9749174a5b39173a653653264b1b6916391439193719731321074ba21b993b8a3b7b6a7a69764977194b974a974917492b397839173615361526532b74174ba63b993b8b6a7b974a67487b3b74174bab74174baa5b1b730a1b4b051b731) = box19941_25_gram454_run32 :=
  run_from_eq row19941Orientation.signs 32 22 0x317661b563a5a365a39471946194a9749174a5b39173a653653264b1b6916391439193719731321074ba21b993b8a3b7b6a7a69764977194b974a974917492b397839173615361526532b74174ba63b993b8b6a7b974a67487b3b74174bab74174baa5b1b730a1b4b051b731 box19941_25_gram454_run0_eq (box19941_25_gram454_run32_eq)

def box19941_25_gram454 : Tree 12 := .close 54 0x317661b563a5a365a39471946194a9749174a5b39173a653653264b1b6916391439193719731321074ba21b993b8a3b7b6a7a69764977194b974a974917492b397839173615361526532b74174ba63b993b8b6a7b974a67487b3b74174bab74174baa5b1b730a1b4b051b731
private theorem box19941_25_gram454_checked : box19941_25_gram454.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram453_left = true :=
  Tree.checkToFrom_close_eq box19941_25_gram454_run (by decide +kernel)

private def box19941_25_gram455_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram453_right.bind (run row19941Orientation.signs 32 0xa362a2b1a391b2512130321063b8a296a196219661b56184a9749174a9b3a6b3b632653292b1869184916391b98164819371973184b074ba93b8a3b7b6a76497b974a67491749783917380736152653264816381708186718471b741403184b074ba93b864a78794b9746183615265326381b08184714351b741873184b074baa1b481b354b1b051b731b031))).map Grid.toRows)
private def box19941_25_gram455_run0 : Option (Grid 12) := box19941_25_gram455_run0Rows.map Grid.ofRows
private theorem box19941_25_gram455_run0_eq : (box19941_25_gram453_right.bind (run row19941Orientation.signs 32 0xa362a2b1a391b2512130321063b8a296a196219661b56184a9749174a9b3a6b3b632653292b1869184916391b98164819371973184b074ba93b8a3b7b6a76497b974a67491749783917380736152653264816381708186718471b741403184b074ba93b864a78794b9746183615265326381b08184714351b741873184b074baa1b481b354b1b051b731b031)) = box19941_25_gram455_run0 := by decide +kernel

private def box19941_25_gram455_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram455_run0.bind (run row19941Orientation.signs 32 0xa362a2b1a391b2512130321063b8a296a196219661b56184a9749174a9b3a6b3b632653292b1869184916391b98164819371973184b074ba93b8a3b7b6a76497b974a6749174978391738073))).map Grid.toRows)
private def box19941_25_gram455_run32 : Option (Grid 12) := box19941_25_gram455_run32Rows.map Grid.ofRows
private theorem box19941_25_gram455_run32_eq : (box19941_25_gram455_run0.bind (run row19941Orientation.signs 32 0xa362a2b1a391b2512130321063b8a296a196219661b56184a9749174a9b3a6b3b632653292b1869184916391b98164819371973184b074ba93b8a3b7b6a76497b974a6749174978391738073)) = box19941_25_gram455_run32 := by decide +kernel

private def box19941_25_gram455_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram455_run32.bind (run row19941Orientation.signs 6 0xa362a2b1a391b25121303210))).map Grid.toRows)
private def box19941_25_gram455_run64 : Option (Grid 12) := box19941_25_gram455_run64Rows.map Grid.ofRows
private theorem box19941_25_gram455_run64_eq : (box19941_25_gram455_run32.bind (run row19941Orientation.signs 6 0xa362a2b1a391b25121303210)) = box19941_25_gram455_run64 := by decide +kernel

private theorem box19941_25_gram455_run : box19941_25_gram453_right.bind (run row19941Orientation.signs 70 0xa362a2b1a391b2512130321063b8a296a196219661b56184a9749174a9b3a6b3b632653292b1869184916391b98164819371973184b074ba93b8a3b7b6a76497b974a67491749783917380736152653264816381708186718471b741403184b074ba93b864a78794b9746183615265326381b08184714351b741873184b074baa1b481b354b1b051b731b031) = box19941_25_gram455_run64 :=
  run_from_eq row19941Orientation.signs 32 38 0xa362a2b1a391b2512130321063b8a296a196219661b56184a9749174a9b3a6b3b632653292b1869184916391b98164819371973184b074ba93b8a3b7b6a76497b974a67491749783917380736152653264816381708186718471b741403184b074ba93b864a78794b9746183615265326381b08184714351b741873184b074baa1b481b354b1b051b731b031 box19941_25_gram455_run0_eq (run_from_eq row19941Orientation.signs 32 6 0xa362a2b1a391b2512130321063b8a296a196219661b56184a9749174a9b3a6b3b632653292b1869184916391b98164819371973184b074ba93b8a3b7b6a76497b974a6749174978391738073 box19941_25_gram455_run32_eq (box19941_25_gram455_run64_eq))

def box19941_25_gram455 : Tree 12 := .close 70 0xa362a2b1a391b2512130321063b8a296a196219661b56184a9749174a9b3a6b3b632653292b1869184916391b98164819371973184b074ba93b8a3b7b6a76497b974a67491749783917380736152653264816381708186718471b741403184b074ba93b864a78794b9746183615265326381b08184714351b741873184b074baa1b481b354b1b051b731b031
private theorem box19941_25_gram455_checked : box19941_25_gram455.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram453_right = true :=
  Tree.checkToFrom_close_eq box19941_25_gram455_run (by decide +kernel)

def box19941_25_gram453 : Tree 12 := .split 5 0x708143ba87b381b3b253 1 11 (140544712837054) box19941_25_gram454 box19941_25_gram455
private theorem box19941_25_gram453_checked : box19941_25_gram453.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram452_left = true :=
  Tree.checkToFrom_split_eq box19941_25_gram453_run box19941_25_gram453_left_eq box19941_25_gram453_right_eq box19941_25_gram454_checked box19941_25_gram455_checked

private def box19941_25_gram456_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram452_right.bind (run row19941Orientation.signs 13 0xb63163b0b6306130632060b2605250b1b671b721b683b083b253))).map Grid.toRows)
private def box19941_25_gram456_run0 : Option (Grid 12) := box19941_25_gram456_run0Rows.map Grid.ofRows
private theorem box19941_25_gram456_run0_eq : (box19941_25_gram452_right.bind (run row19941Orientation.signs 13 0xb63163b0b6306130632060b2605250b1b671b721b683b083b253)) = box19941_25_gram456_run0 := by decide +kernel

private theorem box19941_25_gram456_run : box19941_25_gram452_right.bind (run row19941Orientation.signs 13 0xb63163b0b6306130632060b2605250b1b671b721b683b083b253) = box19941_25_gram456_run0 :=
  box19941_25_gram456_run0_eq

def box19941_25_gram456 : Tree 12 := .close 13 0xb63163b0b6306130632060b2605250b1b671b721b683b083b253
private theorem box19941_25_gram456_checked : box19941_25_gram456.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram452_right = true :=
  Tree.checkToFrom_close_eq box19941_25_gram456_run (by decide +kernel)

def box19941_25_gram452 : Tree 12 := .split 0 0x0 3 11 (-53632072365597) box19941_25_gram453 box19941_25_gram456
private theorem box19941_25_gram452_checked : box19941_25_gram452.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram451_left = true :=
  Tree.checkToFrom_split_eq box19941_25_gram452_run box19941_25_gram452_left_eq box19941_25_gram452_right_eq box19941_25_gram453_checked box19941_25_gram456_checked

private def box19941_25_gram457_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram451_right.bind (run row19941Orientation.signs 7 0xb652653263b993b8b694b98484b0))).map Grid.toRows)
private def box19941_25_gram457_run0 : Option (Grid 12) := box19941_25_gram457_run0Rows.map Grid.ofRows
private theorem box19941_25_gram457_run0_eq : (box19941_25_gram451_right.bind (run row19941Orientation.signs 7 0xb652653263b993b8b694b98484b0)) = box19941_25_gram457_run0 := by decide +kernel

private theorem box19941_25_gram457_run : box19941_25_gram451_right.bind (run row19941Orientation.signs 7 0xb652653263b993b8b694b98484b0) = box19941_25_gram457_run0 :=
  box19941_25_gram457_run0_eq

private def box19941_25_gram457_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram457_run0 0 0 3 11 (-53632072365597) false).map Grid.toRows)
private def box19941_25_gram457_left : Option (Grid 12) := box19941_25_gram457_leftRows.map Grid.ofRows
private theorem box19941_25_gram457_left_eq : splitChild? row19941Orientation.signs box19941_25_gram457_run0 0 0 3 11 (-53632072365597) false = box19941_25_gram457_left := by decide +kernel

private def box19941_25_gram457_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram457_run0 0 0 3 11 (-53632072365597) true).map Grid.toRows)
private def box19941_25_gram457_right : Option (Grid 12) := box19941_25_gram457_rightRows.map Grid.ofRows
private theorem box19941_25_gram457_right_eq : splitChild? row19941Orientation.signs box19941_25_gram457_run0 0 0 3 11 (-53632072365597) true = box19941_25_gram457_right := by decide +kernel

private def box19941_25_gram458_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram457_left.bind (run row19941Orientation.signs 2 0x708181b3))).map Grid.toRows)
private def box19941_25_gram458_run0 : Option (Grid 12) := box19941_25_gram458_run0Rows.map Grid.ofRows
private theorem box19941_25_gram458_run0_eq : (box19941_25_gram457_left.bind (run row19941Orientation.signs 2 0x708181b3)) = box19941_25_gram458_run0 := by decide +kernel

private theorem box19941_25_gram458_run : box19941_25_gram457_left.bind (run row19941Orientation.signs 2 0x708181b3) = box19941_25_gram458_run0 :=
  box19941_25_gram458_run0_eq

private def box19941_25_gram458_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram458_run0 0 0 1 11 (140544712837054) false).map Grid.toRows)
private def box19941_25_gram458_left : Option (Grid 12) := box19941_25_gram458_leftRows.map Grid.ofRows
private theorem box19941_25_gram458_left_eq : splitChild? row19941Orientation.signs box19941_25_gram458_run0 0 0 1 11 (140544712837054) false = box19941_25_gram458_left := by decide +kernel

private def box19941_25_gram458_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram458_run0 0 0 1 11 (140544712837054) true).map Grid.toRows)
private def box19941_25_gram458_right : Option (Grid 12) := box19941_25_gram458_rightRows.map Grid.ofRows
private theorem box19941_25_gram458_right_eq : splitChild? row19941Orientation.signs box19941_25_gram458_run0 0 0 1 11 (140544712837054) true = box19941_25_gram458_right := by decide +kernel

private def box19941_25_gram459_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram458_left.bind (run row19941Orientation.signs 13 0xb19491749783874174ba74b9b7a484b0b480b73074bab051b731))).map Grid.toRows)
private def box19941_25_gram459_run0 : Option (Grid 12) := box19941_25_gram459_run0Rows.map Grid.ofRows
private theorem box19941_25_gram459_run0_eq : (box19941_25_gram458_left.bind (run row19941Orientation.signs 13 0xb19491749783874174ba74b9b7a484b0b480b73074bab051b731)) = box19941_25_gram459_run0 := by decide +kernel

private theorem box19941_25_gram459_run : box19941_25_gram458_left.bind (run row19941Orientation.signs 13 0xb19491749783874174ba74b9b7a484b0b480b73074bab051b731) = box19941_25_gram459_run0 :=
  box19941_25_gram459_run0_eq

def box19941_25_gram459 : Tree 12 := .close 13 0xb19491749783874174ba74b9b7a484b0b480b73074bab051b731
private theorem box19941_25_gram459_checked : box19941_25_gram459.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram458_left = true :=
  Tree.checkToFrom_close_eq box19941_25_gram459_run (by decide +kernel)

private def box19941_25_gram460_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram458_right.bind (run row19941Orientation.signs 11 0x819491749783874184b074ba74b94081b051b731b031))).map Grid.toRows)
private def box19941_25_gram460_run0 : Option (Grid 12) := box19941_25_gram460_run0Rows.map Grid.ofRows
private theorem box19941_25_gram460_run0_eq : (box19941_25_gram458_right.bind (run row19941Orientation.signs 11 0x819491749783874184b074ba74b94081b051b731b031)) = box19941_25_gram460_run0 := by decide +kernel

private theorem box19941_25_gram460_run : box19941_25_gram458_right.bind (run row19941Orientation.signs 11 0x819491749783874184b074ba74b94081b051b731b031) = box19941_25_gram460_run0 :=
  box19941_25_gram460_run0_eq

def box19941_25_gram460 : Tree 12 := .close 11 0x819491749783874184b074ba74b94081b051b731b031
private theorem box19941_25_gram460_checked : box19941_25_gram460.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram458_right = true :=
  Tree.checkToFrom_close_eq box19941_25_gram460_run (by decide +kernel)

def box19941_25_gram458 : Tree 12 := .split 2 0x708181b3 1 11 (140544712837054) box19941_25_gram459 box19941_25_gram460
private theorem box19941_25_gram458_checked : box19941_25_gram458.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram457_left = true :=
  Tree.checkToFrom_split_eq box19941_25_gram458_run box19941_25_gram458_left_eq box19941_25_gram458_right_eq box19941_25_gram459_checked box19941_25_gram460_checked

private def box19941_25_gram461_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram457_right.bind (run row19941Orientation.signs 5 0xb63263b993b8b683b253))).map Grid.toRows)
private def box19941_25_gram461_run0 : Option (Grid 12) := box19941_25_gram461_run0Rows.map Grid.ofRows
private theorem box19941_25_gram461_run0_eq : (box19941_25_gram457_right.bind (run row19941Orientation.signs 5 0xb63263b993b8b683b253)) = box19941_25_gram461_run0 := by decide +kernel

private theorem box19941_25_gram461_run : box19941_25_gram457_right.bind (run row19941Orientation.signs 5 0xb63263b993b8b683b253) = box19941_25_gram461_run0 :=
  box19941_25_gram461_run0_eq

def box19941_25_gram461 : Tree 12 := .close 5 0xb63263b993b8b683b253
private theorem box19941_25_gram461_checked : box19941_25_gram461.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram457_right = true :=
  Tree.checkToFrom_close_eq box19941_25_gram461_run (by decide +kernel)

def box19941_25_gram457 : Tree 12 := .split 7 0xb652653263b993b8b694b98484b0 3 11 (-53632072365597) box19941_25_gram458 box19941_25_gram461
private theorem box19941_25_gram457_checked : box19941_25_gram457.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram451_right = true :=
  Tree.checkToFrom_split_eq box19941_25_gram457_run box19941_25_gram457_left_eq box19941_25_gram457_right_eq box19941_25_gram458_checked box19941_25_gram461_checked

def box19941_25_gram451 : Tree 12 := .split 1 0xb051 4 11 (163226658534249) box19941_25_gram452 box19941_25_gram457
private theorem box19941_25_gram451_checked : box19941_25_gram451.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram450_left = true :=
  Tree.checkToFrom_split_eq box19941_25_gram451_run box19941_25_gram451_left_eq box19941_25_gram451_right_eq box19941_25_gram452_checked box19941_25_gram457_checked

private def box19941_25_gram462_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram450_right.bind (run row19941Orientation.signs 20 0xb062b68160818671b1306183b652615265326381b081b0518731b13081b3b253b081b351b05181b0))).map Grid.toRows)
private def box19941_25_gram462_run0 : Option (Grid 12) := box19941_25_gram462_run0Rows.map Grid.ofRows
private theorem box19941_25_gram462_run0_eq : (box19941_25_gram450_right.bind (run row19941Orientation.signs 20 0xb062b68160818671b1306183b652615265326381b081b0518731b13081b3b253b081b351b05181b0)) = box19941_25_gram462_run0 := by decide +kernel

private theorem box19941_25_gram462_run : box19941_25_gram450_right.bind (run row19941Orientation.signs 20 0xb062b68160818671b1306183b652615265326381b081b0518731b13081b3b253b081b351b05181b0) = box19941_25_gram462_run0 :=
  box19941_25_gram462_run0_eq

def box19941_25_gram462 : Tree 12 := .close 20 0xb062b68160818671b1306183b652615265326381b081b0518731b13081b3b253b081b351b05181b0
private theorem box19941_25_gram462_checked : box19941_25_gram462.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram450_right = true :=
  Tree.checkToFrom_close_eq box19941_25_gram462_run (by decide +kernel)

def box19941_25_gram450 : Tree 12 := .split 2 0xb083b253 1 11 (163226658534249) box19941_25_gram451 box19941_25_gram462
private theorem box19941_25_gram450_checked : box19941_25_gram450.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram442_right = true :=
  Tree.checkToFrom_split_eq box19941_25_gram450_run box19941_25_gram450_left_eq box19941_25_gram450_right_eq box19941_25_gram451_checked box19941_25_gram462_checked

def box19941_25_gram442 : Tree 12 := .split 0 0x0 3 11 (-80129160380116) box19941_25_gram443 box19941_25_gram450
theorem box19941_25_gram442_checked : box19941_25_gram442.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram406_right = true :=
  Tree.checkToFrom_split_eq box19941_25_gram442_run box19941_25_gram442_left_eq box19941_25_gram442_right_eq box19941_25_gram443_checked box19941_25_gram450_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
