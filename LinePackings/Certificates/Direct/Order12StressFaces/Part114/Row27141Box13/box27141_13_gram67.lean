module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27141Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27141Box13.Bounds

/-! # Gram checks for row 27141 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27141_13_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_13_gram57_right.bind (run row27141Orientation.signs 4 0xb165b69150616041))).map Grid.toRows)
private def box27141_13_gram67_run0 : Option (Grid 12) := box27141_13_gram67_run0Rows.map Grid.ofRows
private theorem box27141_13_gram67_run0_eq : (box27141_13_gram57_right.bind (run row27141Orientation.signs 4 0xb165b69150616041)) = box27141_13_gram67_run0 := by decide +kernel

private theorem box27141_13_gram67_run : box27141_13_gram57_right.bind (run row27141Orientation.signs 4 0xb165b69150616041) = box27141_13_gram67_run0 :=
  box27141_13_gram67_run0_eq

private def box27141_13_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_13_gram67_run0 0 0 4 6 (-41143579110369) false).map Grid.toRows)
private def box27141_13_gram67_left : Option (Grid 12) := box27141_13_gram67_leftRows.map Grid.ofRows
private theorem box27141_13_gram67_left_eq : splitChild? row27141Orientation.signs box27141_13_gram67_run0 0 0 4 6 (-41143579110369) false = box27141_13_gram67_left := by decide +kernel

private def box27141_13_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_13_gram67_run0 0 0 4 6 (-41143579110369) true).map Grid.toRows)
private def box27141_13_gram67_right : Option (Grid 12) := box27141_13_gram67_rightRows.map Grid.ofRows
private theorem box27141_13_gram67_right_eq : splitChild? row27141Orientation.signs box27141_13_gram67_run0 0 0 4 6 (-41143579110369) true = box27141_13_gram67_right := by decide +kernel

private def box27141_13_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_13_gram67_left.bind (run row27141Orientation.signs 13 0x84a3a891526186b998b15041634074a693a4a964a16454616041))).map Grid.toRows)
private def box27141_13_gram68_run0 : Option (Grid 12) := box27141_13_gram68_run0Rows.map Grid.ofRows
private theorem box27141_13_gram68_run0_eq : (box27141_13_gram67_left.bind (run row27141Orientation.signs 13 0x84a3a891526186b998b15041634074a693a4a964a16454616041)) = box27141_13_gram68_run0 := by decide +kernel

private theorem box27141_13_gram68_run : box27141_13_gram67_left.bind (run row27141Orientation.signs 13 0x84a3a891526186b998b15041634074a693a4a964a16454616041) = box27141_13_gram68_run0 :=
  box27141_13_gram68_run0_eq

private def box27141_13_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_13_gram68_run0 0 0 1 6 (153561165931352) false).map Grid.toRows)
private def box27141_13_gram68_left : Option (Grid 12) := box27141_13_gram68_leftRows.map Grid.ofRows
private theorem box27141_13_gram68_left_eq : splitChild? row27141Orientation.signs box27141_13_gram68_run0 0 0 1 6 (153561165931352) false = box27141_13_gram68_left := by decide +kernel

private def box27141_13_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_13_gram68_run0 0 0 1 6 (153561165931352) true).map Grid.toRows)
private def box27141_13_gram68_right : Option (Grid 12) := box27141_13_gram68_rightRows.map Grid.ofRows
private theorem box27141_13_gram68_right_eq : splitChild? row27141Orientation.signs box27141_13_gram68_run0 0 0 1 6 (153561165931352) true = box27141_13_gram68_right := by decide +kernel

private def box27141_13_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_13_gram68_left.bind (run row27141Orientation.signs 5 0x84a33250b165a3646341))).map Grid.toRows)
private def box27141_13_gram69_run0 : Option (Grid 12) := box27141_13_gram69_run0Rows.map Grid.ofRows
private theorem box27141_13_gram69_run0_eq : (box27141_13_gram68_left.bind (run row27141Orientation.signs 5 0x84a33250b165a3646341)) = box27141_13_gram69_run0 := by decide +kernel

private theorem box27141_13_gram69_run : box27141_13_gram68_left.bind (run row27141Orientation.signs 5 0x84a33250b165a3646341) = box27141_13_gram69_run0 :=
  box27141_13_gram69_run0_eq

private def box27141_13_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_13_gram69_run0 0 0 4 6 (-47874222614389) false).map Grid.toRows)
private def box27141_13_gram69_left : Option (Grid 12) := box27141_13_gram69_leftRows.map Grid.ofRows
private theorem box27141_13_gram69_left_eq : splitChild? row27141Orientation.signs box27141_13_gram69_run0 0 0 4 6 (-47874222614389) false = box27141_13_gram69_left := by decide +kernel

private def box27141_13_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_13_gram69_run0 0 0 4 6 (-47874222614389) true).map Grid.toRows)
private def box27141_13_gram69_right : Option (Grid 12) := box27141_13_gram69_rightRows.map Grid.ofRows
private theorem box27141_13_gram69_right_eq : splitChild? row27141Orientation.signs box27141_13_gram69_run0 0 0 4 6 (-47874222614389) true = box27141_13_gram69_right := by decide +kernel

private def box27141_13_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_13_gram69_left.bind (run row27141Orientation.signs 32 0x716575a37632713070a973a673867062763297819740713071a970a986a797a674a673a673868694a8637563846386727062763273867163763282a7738686949764a863846376328640734070a48694809474a68463a263a6537062763232508640734070a486948094906484635263706298b15041634074a690a48694a964a3649164a0648463546150616341604186316340))).map Grid.toRows)
private def box27141_13_gram70_run0 : Option (Grid 12) := box27141_13_gram70_run0Rows.map Grid.ofRows
private theorem box27141_13_gram70_run0_eq : (box27141_13_gram69_left.bind (run row27141Orientation.signs 32 0x716575a37632713070a973a673867062763297819740713071a970a986a797a674a673a673868694a8637563846386727062763273867163763282a7738686949764a863846376328640734070a48694809474a68463a263a6537062763232508640734070a486948094906484635263706298b15041634074a690a48694a964a3649164a0648463546150616341604186316340)) = box27141_13_gram70_run0 := by decide +kernel

private def box27141_13_gram70_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_13_gram70_run0.bind (run row27141Orientation.signs 32 0x716575a37632713070a973a673867062763297819740713071a970a986a797a674a673a673868694a8637563846386727062763273867163763282a7738686949764a863846376328640734070a48694809474a6))).map Grid.toRows)
private def box27141_13_gram70_run32 : Option (Grid 12) := box27141_13_gram70_run32Rows.map Grid.ofRows
private theorem box27141_13_gram70_run32_eq : (box27141_13_gram70_run0.bind (run row27141Orientation.signs 32 0x716575a37632713070a973a673867062763297819740713071a970a986a797a674a673a673868694a8637563846386727062763273867163763282a7738686949764a863846376328640734070a48694809474a6)) = box27141_13_gram70_run32 := by decide +kernel

private def box27141_13_gram70_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_13_gram70_run32.bind (run row27141Orientation.signs 10 0x716575a37632713070a973a67386706276329781))).map Grid.toRows)
private def box27141_13_gram70_run64 : Option (Grid 12) := box27141_13_gram70_run64Rows.map Grid.ofRows
private theorem box27141_13_gram70_run64_eq : (box27141_13_gram70_run32.bind (run row27141Orientation.signs 10 0x716575a37632713070a973a67386706276329781)) = box27141_13_gram70_run64 := by decide +kernel

private theorem box27141_13_gram70_run : box27141_13_gram69_left.bind (run row27141Orientation.signs 74 0x716575a37632713070a973a673867062763297819740713071a970a986a797a674a673a673868694a8637563846386727062763273867163763282a7738686949764a863846376328640734070a48694809474a68463a263a6537062763232508640734070a486948094906484635263706298b15041634074a690a48694a964a3649164a0648463546150616341604186316340) = box27141_13_gram70_run64 :=
  run_from_eq row27141Orientation.signs 32 42 0x716575a37632713070a973a673867062763297819740713071a970a986a797a674a673a673868694a8637563846386727062763273867163763282a7738686949764a863846376328640734070a48694809474a68463a263a6537062763232508640734070a486948094906484635263706298b15041634074a690a48694a964a3649164a0648463546150616341604186316340 box27141_13_gram70_run0_eq (run_from_eq row27141Orientation.signs 32 10 0x716575a37632713070a973a673867062763297819740713071a970a986a797a674a673a673868694a8637563846386727062763273867163763282a7738686949764a863846376328640734070a48694809474a6 box27141_13_gram70_run32_eq (box27141_13_gram70_run64_eq))

def box27141_13_gram70 : Tree 12 := .close 74 0x716575a37632713070a973a673867062763297819740713071a970a986a797a674a673a673868694a8637563846386727062763273867163763282a7738686949764a863846376328640734070a48694809474a68463a263a6537062763232508640734070a486948094906484635263706298b15041634074a690a48694a964a3649164a0648463546150616341604186316340
private theorem box27141_13_gram70_checked : box27141_13_gram70.checkToFrom row27141Orientation.signs (fun _ => false) box27141_13_gram69_left = true :=
  Tree.checkToFrom_close_eq box27141_13_gram70_run (by decide +kernel)

private def box27141_13_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_13_gram69_right.bind (run row27141Orientation.signs 15 0x8694846386948463864086948043846386948463869498b1916486316340))).map Grid.toRows)
private def box27141_13_gram71_run0 : Option (Grid 12) := box27141_13_gram71_run0Rows.map Grid.ofRows
private theorem box27141_13_gram71_run0_eq : (box27141_13_gram69_right.bind (run row27141Orientation.signs 15 0x8694846386948463864086948043846386948463869498b1916486316340)) = box27141_13_gram71_run0 := by decide +kernel

private theorem box27141_13_gram71_run : box27141_13_gram69_right.bind (run row27141Orientation.signs 15 0x8694846386948463864086948043846386948463869498b1916486316340) = box27141_13_gram71_run0 :=
  box27141_13_gram71_run0_eq

private def box27141_13_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_13_gram71_run0 0 0 1 6 (148021283940930) false).map Grid.toRows)
private def box27141_13_gram71_left : Option (Grid 12) := box27141_13_gram71_leftRows.map Grid.ofRows
private theorem box27141_13_gram71_left_eq : splitChild? row27141Orientation.signs box27141_13_gram71_run0 0 0 1 6 (148021283940930) false = box27141_13_gram71_left := by decide +kernel

private def box27141_13_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_13_gram71_run0 0 0 1 6 (148021283940930) true).map Grid.toRows)
private def box27141_13_gram71_right : Option (Grid 12) := box27141_13_gram71_rightRows.map Grid.ofRows
private theorem box27141_13_gram71_right_eq : splitChild? row27141Orientation.signs box27141_13_gram71_run0 0 0 1 6 (148021283940930) true = box27141_13_gram71_right := by decide +kernel

private def box27141_13_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_13_gram71_left.bind (run row27141Orientation.signs 32 0x32a5a36452a35263a65363825341325082a7a2878694a364a8638463a26382635263a6535461534150413250864086948064846354635263546153615061634160418640))).map Grid.toRows)
private def box27141_13_gram72_run0 : Option (Grid 12) := box27141_13_gram72_run0Rows.map Grid.ofRows
private theorem box27141_13_gram72_run0_eq : (box27141_13_gram71_left.bind (run row27141Orientation.signs 32 0x32a5a36452a35263a65363825341325082a7a2878694a364a8638463a26382635263a6535461534150413250864086948064846354635263546153615061634160418640)) = box27141_13_gram72_run0 := by decide +kernel

private def box27141_13_gram72_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_13_gram72_run0.bind (run row27141Orientation.signs 2 0x32a5a364))).map Grid.toRows)
private def box27141_13_gram72_run32 : Option (Grid 12) := box27141_13_gram72_run32Rows.map Grid.ofRows
private theorem box27141_13_gram72_run32_eq : (box27141_13_gram72_run0.bind (run row27141Orientation.signs 2 0x32a5a364)) = box27141_13_gram72_run32 := by decide +kernel

private theorem box27141_13_gram72_run : box27141_13_gram71_left.bind (run row27141Orientation.signs 34 0x32a5a36452a35263a65363825341325082a7a2878694a364a8638463a26382635263a6535461534150413250864086948064846354635263546153615061634160418640) = box27141_13_gram72_run32 :=
  run_from_eq row27141Orientation.signs 32 2 0x32a5a36452a35263a65363825341325082a7a2878694a364a8638463a26382635263a6535461534150413250864086948064846354635263546153615061634160418640 box27141_13_gram72_run0_eq (box27141_13_gram72_run32_eq)

def box27141_13_gram72 : Tree 12 := .close 34 0x32a5a36452a35263a65363825341325082a7a2878694a364a8638463a26382635263a6535461534150413250864086948064846354635263546153615061634160418640
private theorem box27141_13_gram72_checked : box27141_13_gram72.checkToFrom row27141Orientation.signs (fun _ => false) box27141_13_gram71_left = true :=
  Tree.checkToFrom_close_eq box27141_13_gram72_run (by decide +kernel)

private def box27141_13_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_13_gram71_right.bind (run row27141Orientation.signs 32 0x6072603176a863a886a7a687a876869498647064a863846374638672763282a774a6738686949864a86384638672763282a773868694a8638463a263a6538632763282b15341862132507320541082a7b29686949264a8638463a263a6537062763298b1534150412160425032508640734063405410b1658694a36491648463526350437062b6915461506163416041))).map Grid.toRows)
private def box27141_13_gram73_run0 : Option (Grid 12) := box27141_13_gram73_run0Rows.map Grid.ofRows
private theorem box27141_13_gram73_run0_eq : (box27141_13_gram71_right.bind (run row27141Orientation.signs 32 0x6072603176a863a886a7a687a876869498647064a863846374638672763282a774a6738686949864a86384638672763282a773868694a8638463a263a6538632763282b15341862132507320541082a7b29686949264a8638463a263a6537062763298b1534150412160425032508640734063405410b1658694a36491648463526350437062b6915461506163416041)) = box27141_13_gram73_run0 := by decide +kernel

private def box27141_13_gram73_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_13_gram73_run0.bind (run row27141Orientation.signs 32 0x6072603176a863a886a7a687a876869498647064a863846374638672763282a774a6738686949864a86384638672763282a773868694a8638463a263a6538632763282b15341862132507320541082a7))).map Grid.toRows)
private def box27141_13_gram73_run32 : Option (Grid 12) := box27141_13_gram73_run32Rows.map Grid.ofRows
private theorem box27141_13_gram73_run32_eq : (box27141_13_gram73_run0.bind (run row27141Orientation.signs 32 0x6072603176a863a886a7a687a876869498647064a863846374638672763282a774a6738686949864a86384638672763282a773868694a8638463a263a6538632763282b15341862132507320541082a7)) = box27141_13_gram73_run32 := by decide +kernel

private def box27141_13_gram73_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_13_gram73_run32.bind (run row27141Orientation.signs 8 0x6072603176a863a886a7a687a8768694))).map Grid.toRows)
private def box27141_13_gram73_run64 : Option (Grid 12) := box27141_13_gram73_run64Rows.map Grid.ofRows
private theorem box27141_13_gram73_run64_eq : (box27141_13_gram73_run32.bind (run row27141Orientation.signs 8 0x6072603176a863a886a7a687a8768694)) = box27141_13_gram73_run64 := by decide +kernel

private theorem box27141_13_gram73_run : box27141_13_gram71_right.bind (run row27141Orientation.signs 72 0x6072603176a863a886a7a687a876869498647064a863846374638672763282a774a6738686949864a86384638672763282a773868694a8638463a263a6538632763282b15341862132507320541082a7b29686949264a8638463a263a6537062763298b1534150412160425032508640734063405410b1658694a36491648463526350437062b6915461506163416041) = box27141_13_gram73_run64 :=
  run_from_eq row27141Orientation.signs 32 40 0x6072603176a863a886a7a687a876869498647064a863846374638672763282a774a6738686949864a86384638672763282a773868694a8638463a263a6538632763282b15341862132507320541082a7b29686949264a8638463a263a6537062763298b1534150412160425032508640734063405410b1658694a36491648463526350437062b6915461506163416041 box27141_13_gram73_run0_eq (run_from_eq row27141Orientation.signs 32 8 0x6072603176a863a886a7a687a876869498647064a863846374638672763282a774a6738686949864a86384638672763282a773868694a8638463a263a6538632763282b15341862132507320541082a7 box27141_13_gram73_run32_eq (box27141_13_gram73_run64_eq))

def box27141_13_gram73 : Tree 12 := .close 72 0x6072603176a863a886a7a687a876869498647064a863846374638672763282a774a6738686949864a86384638672763282a773868694a8638463a263a6538632763282b15341862132507320541082a7b29686949264a8638463a263a6537062763298b1534150412160425032508640734063405410b1658694a36491648463526350437062b6915461506163416041
private theorem box27141_13_gram73_checked : box27141_13_gram73.checkToFrom row27141Orientation.signs (fun _ => false) box27141_13_gram71_right = true :=
  Tree.checkToFrom_close_eq box27141_13_gram73_run (by decide +kernel)

def box27141_13_gram71 : Tree 12 := .split 15 0x8694846386948463864086948043846386948463869498b1916486316340 1 6 (148021283940930) box27141_13_gram72 box27141_13_gram73
private theorem box27141_13_gram71_checked : box27141_13_gram71.checkToFrom row27141Orientation.signs (fun _ => false) box27141_13_gram69_right = true :=
  Tree.checkToFrom_split_eq box27141_13_gram71_run box27141_13_gram71_left_eq box27141_13_gram71_right_eq box27141_13_gram72_checked box27141_13_gram73_checked

def box27141_13_gram69 : Tree 12 := .split 5 0x84a33250b165a3646341 4 6 (-47874222614389) box27141_13_gram70 box27141_13_gram71
private theorem box27141_13_gram69_checked : box27141_13_gram69.checkToFrom row27141Orientation.signs (fun _ => false) box27141_13_gram68_left = true :=
  Tree.checkToFrom_split_eq box27141_13_gram69_run box27141_13_gram69_left_eq box27141_13_gram69_right_eq box27141_13_gram70_checked box27141_13_gram71_checked

private def box27141_13_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_13_gram68_right.bind (run row27141Orientation.signs 32 0x9781987197a0a9407130732071a970a932b882a790a7a08797a673a6a876b36571a470a4a964a86380729762746270628632763282b18091b28192815341425032507320541082a774a6b296869492649064a8638463a2635263a65390437062763298b186b15341a0415041863121604250325073406340541070a48694a36493649164a0648463526350437062b691546150616341604186313250))).map Grid.toRows)
private def box27141_13_gram74_run0 : Option (Grid 12) := box27141_13_gram74_run0Rows.map Grid.ofRows
private theorem box27141_13_gram74_run0_eq : (box27141_13_gram68_right.bind (run row27141Orientation.signs 32 0x9781987197a0a9407130732071a970a932b882a790a7a08797a673a6a876b36571a470a4a964a86380729762746270628632763282b18091b28192815341425032507320541082a774a6b296869492649064a8638463a2635263a65390437062763298b186b15341a0415041863121604250325073406340541070a48694a36493649164a0648463526350437062b691546150616341604186313250)) = box27141_13_gram74_run0 := by decide +kernel

private def box27141_13_gram74_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_13_gram74_run0.bind (run row27141Orientation.signs 32 0x9781987197a0a9407130732071a970a932b882a790a7a08797a673a6a876b36571a470a4a964a86380729762746270628632763282b18091b28192815341425032507320541082a774a6b296869492649064a8638463a2635263a653))).map Grid.toRows)
private def box27141_13_gram74_run32 : Option (Grid 12) := box27141_13_gram74_run32Rows.map Grid.ofRows
private theorem box27141_13_gram74_run32_eq : (box27141_13_gram74_run0.bind (run row27141Orientation.signs 32 0x9781987197a0a9407130732071a970a932b882a790a7a08797a673a6a876b36571a470a4a964a86380729762746270628632763282b18091b28192815341425032507320541082a774a6b296869492649064a8638463a2635263a653)) = box27141_13_gram74_run32 := by decide +kernel

private def box27141_13_gram74_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_13_gram74_run32.bind (run row27141Orientation.signs 14 0x9781987197a0a9407130732071a970a932b882a790a7a08797a673a6))).map Grid.toRows)
private def box27141_13_gram74_run64 : Option (Grid 12) := box27141_13_gram74_run64Rows.map Grid.ofRows
private theorem box27141_13_gram74_run64_eq : (box27141_13_gram74_run32.bind (run row27141Orientation.signs 14 0x9781987197a0a9407130732071a970a932b882a790a7a08797a673a6)) = box27141_13_gram74_run64 := by decide +kernel

private theorem box27141_13_gram74_run : box27141_13_gram68_right.bind (run row27141Orientation.signs 78 0x9781987197a0a9407130732071a970a932b882a790a7a08797a673a6a876b36571a470a4a964a86380729762746270628632763282b18091b28192815341425032507320541082a774a6b296869492649064a8638463a2635263a65390437062763298b186b15341a0415041863121604250325073406340541070a48694a36493649164a0648463526350437062b691546150616341604186313250) = box27141_13_gram74_run64 :=
  run_from_eq row27141Orientation.signs 32 46 0x9781987197a0a9407130732071a970a932b882a790a7a08797a673a6a876b36571a470a4a964a86380729762746270628632763282b18091b28192815341425032507320541082a774a6b296869492649064a8638463a2635263a65390437062763298b186b15341a0415041863121604250325073406340541070a48694a36493649164a0648463526350437062b691546150616341604186313250 box27141_13_gram74_run0_eq (run_from_eq row27141Orientation.signs 32 14 0x9781987197a0a9407130732071a970a932b882a790a7a08797a673a6a876b36571a470a4a964a86380729762746270628632763282b18091b28192815341425032507320541082a774a6b296869492649064a8638463a2635263a653 box27141_13_gram74_run32_eq (box27141_13_gram74_run64_eq))

def box27141_13_gram74 : Tree 12 := .close 78 0x9781987197a0a9407130732071a970a932b882a790a7a08797a673a6a876b36571a470a4a964a86380729762746270628632763282b18091b28192815341425032507320541082a774a6b296869492649064a8638463a2635263a65390437062763298b186b15341a0415041863121604250325073406340541070a48694a36493649164a0648463526350437062b691546150616341604186313250
private theorem box27141_13_gram74_checked : box27141_13_gram74.checkToFrom row27141Orientation.signs (fun _ => false) box27141_13_gram68_right = true :=
  Tree.checkToFrom_close_eq box27141_13_gram74_run (by decide +kernel)

def box27141_13_gram68 : Tree 12 := .split 13 0x84a3a891526186b998b15041634074a693a4a964a16454616041 1 6 (153561165931352) box27141_13_gram69 box27141_13_gram74
private theorem box27141_13_gram68_checked : box27141_13_gram68.checkToFrom row27141Orientation.signs (fun _ => false) box27141_13_gram67_left = true :=
  Tree.checkToFrom_split_eq box27141_13_gram68_run box27141_13_gram68_left_eq box27141_13_gram68_right_eq box27141_13_gram69_checked box27141_13_gram74_checked

private theorem box27141_13_gram75_run : box27141_13_gram67_right.bind (run row27141Orientation.signs 0 0x0) = box27141_13_gram67_right :=
  run_from_zero row27141Orientation.signs 0 box27141_13_gram67_right

private def box27141_13_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_13_gram67_right 0 0 1 6 (153561165931352) false).map Grid.toRows)
private def box27141_13_gram75_left : Option (Grid 12) := box27141_13_gram75_leftRows.map Grid.ofRows
private theorem box27141_13_gram75_left_eq : splitChild? row27141Orientation.signs box27141_13_gram67_right 0 0 1 6 (153561165931352) false = box27141_13_gram75_left := by decide +kernel

private def box27141_13_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_13_gram67_right 0 0 1 6 (153561165931352) true).map Grid.toRows)
private def box27141_13_gram75_right : Option (Grid 12) := box27141_13_gram75_rightRows.map Grid.ofRows
private theorem box27141_13_gram75_right_eq : splitChild? row27141Orientation.signs box27141_13_gram67_right 0 0 1 6 (153561165931352) true = box27141_13_gram75_right := by decide +kernel

private def box27141_13_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_13_gram75_left.bind (run row27141Orientation.signs 15 0x325086b9526398b1504186313250b1655461526150616341604163406310))).map Grid.toRows)
private def box27141_13_gram76_run0 : Option (Grid 12) := box27141_13_gram76_run0Rows.map Grid.ofRows
private theorem box27141_13_gram76_run0_eq : (box27141_13_gram75_left.bind (run row27141Orientation.signs 15 0x325086b9526398b1504186313250b1655461526150616341604163406310)) = box27141_13_gram76_run0 := by decide +kernel

private theorem box27141_13_gram76_run : box27141_13_gram75_left.bind (run row27141Orientation.signs 15 0x325086b9526398b1504186313250b1655461526150616341604163406310) = box27141_13_gram76_run0 :=
  box27141_13_gram76_run0_eq

private def box27141_13_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_13_gram76_run0 0 0 4 6 (-34412935606349) false).map Grid.toRows)
private def box27141_13_gram76_left : Option (Grid 12) := box27141_13_gram76_leftRows.map Grid.ofRows
private theorem box27141_13_gram76_left_eq : splitChild? row27141Orientation.signs box27141_13_gram76_run0 0 0 4 6 (-34412935606349) false = box27141_13_gram76_left := by decide +kernel

private def box27141_13_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_13_gram76_run0 0 0 4 6 (-34412935606349) true).map Grid.toRows)
private def box27141_13_gram76_right : Option (Grid 12) := box27141_13_gram76_rightRows.map Grid.ofRows
private theorem box27141_13_gram76_right_eq : splitChild? row27141Orientation.signs box27141_13_gram76_run0 0 0 4 6 (-34412935606349) true = box27141_13_gram76_right := by decide +kernel

private def box27141_13_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_13_gram76_left.bind (run row27141Orientation.signs 32 0x21b882a7b296b165b684a8648463a263a6536382863286b182b1b481b281b45182a7b296a864a364a653a253863282a7a864a364926452634263a653a2538632325082a7b165a864a3645263a653a25353415041b6959564526354615341864021305463534180648463546386b195b15341325086949164846354635461526163412130))).map Grid.toRows)
private def box27141_13_gram77_run0 : Option (Grid 12) := box27141_13_gram77_run0Rows.map Grid.ofRows
private theorem box27141_13_gram77_run0_eq : (box27141_13_gram76_left.bind (run row27141Orientation.signs 32 0x21b882a7b296b165b684a8648463a263a6536382863286b182b1b481b281b45182a7b296a864a364a653a253863282a7a864a364926452634263a653a2538632325082a7b165a864a3645263a653a25353415041b6959564526354615341864021305463534180648463546386b195b15341325086949164846354635461526163412130)) = box27141_13_gram77_run0 := by decide +kernel

private def box27141_13_gram77_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_13_gram77_run0.bind (run row27141Orientation.signs 32 0x21b882a7b296b165b684a8648463a263a6536382863286b182b1b481b281b45182a7b296a864a364a653a253863282a7a864a364926452634263a653a2538632325082a7))).map Grid.toRows)
private def box27141_13_gram77_run32 : Option (Grid 12) := box27141_13_gram77_run32Rows.map Grid.ofRows
private theorem box27141_13_gram77_run32_eq : (box27141_13_gram77_run0.bind (run row27141Orientation.signs 32 0x21b882a7b296b165b684a8648463a263a6536382863286b182b1b481b281b45182a7b296a864a364a653a253863282a7a864a364926452634263a653a2538632325082a7)) = box27141_13_gram77_run32 := by decide +kernel

private def box27141_13_gram77_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_13_gram77_run32.bind (run row27141Orientation.signs 2 0x21b882a7))).map Grid.toRows)
private def box27141_13_gram77_run64 : Option (Grid 12) := box27141_13_gram77_run64Rows.map Grid.ofRows
private theorem box27141_13_gram77_run64_eq : (box27141_13_gram77_run32.bind (run row27141Orientation.signs 2 0x21b882a7)) = box27141_13_gram77_run64 := by decide +kernel

private theorem box27141_13_gram77_run : box27141_13_gram76_left.bind (run row27141Orientation.signs 66 0x21b882a7b296b165b684a8648463a263a6536382863286b182b1b481b281b45182a7b296a864a364a653a253863282a7a864a364926452634263a653a2538632325082a7b165a864a3645263a653a25353415041b6959564526354615341864021305463534180648463546386b195b15341325086949164846354635461526163412130) = box27141_13_gram77_run64 :=
  run_from_eq row27141Orientation.signs 32 34 0x21b882a7b296b165b684a8648463a263a6536382863286b182b1b481b281b45182a7b296a864a364a653a253863282a7a864a364926452634263a653a2538632325082a7b165a864a3645263a653a25353415041b6959564526354615341864021305463534180648463546386b195b15341325086949164846354635461526163412130 box27141_13_gram77_run0_eq (run_from_eq row27141Orientation.signs 32 2 0x21b882a7b296b165b684a8648463a263a6536382863286b182b1b481b281b45182a7b296a864a364a653a253863282a7a864a364926452634263a653a2538632325082a7 box27141_13_gram77_run32_eq (box27141_13_gram77_run64_eq))

def box27141_13_gram77 : Tree 12 := .close 66 0x21b882a7b296b165b684a8648463a263a6536382863286b182b1b481b281b45182a7b296a864a364a653a253863282a7a864a364926452634263a653a2538632325082a7b165a864a3645263a653a25353415041b6959564526354615341864021305463534180648463546386b195b15341325086949164846354635461526163412130
private theorem box27141_13_gram77_checked : box27141_13_gram77.checkToFrom row27141Orientation.signs (fun _ => false) box27141_13_gram76_left = true :=
  Tree.checkToFrom_close_eq box27141_13_gram77_run (by decide +kernel)

private def box27141_13_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_13_gram76_right.bind (run row27141Orientation.signs 32 0x21b8b2a882a7a287b296b695b165a86495649264b6548463a26382632163a65386b195b1ba615461ba4186415341426032508640b496b6959564a364a1648463546352615061634160412130))).map Grid.toRows)
private def box27141_13_gram78_run0 : Option (Grid 12) := box27141_13_gram78_run0Rows.map Grid.ofRows
private theorem box27141_13_gram78_run0_eq : (box27141_13_gram76_right.bind (run row27141Orientation.signs 32 0x21b8b2a882a7a287b296b695b165a86495649264b6548463a26382632163a65386b195b1ba615461ba4186415341426032508640b496b6959564a364a1648463546352615061634160412130)) = box27141_13_gram78_run0 := by decide +kernel

private def box27141_13_gram78_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_13_gram78_run0.bind (run row27141Orientation.signs 6 0x21b8b2a882a7a287b296b695))).map Grid.toRows)
private def box27141_13_gram78_run32 : Option (Grid 12) := box27141_13_gram78_run32Rows.map Grid.ofRows
private theorem box27141_13_gram78_run32_eq : (box27141_13_gram78_run0.bind (run row27141Orientation.signs 6 0x21b8b2a882a7a287b296b695)) = box27141_13_gram78_run32 := by decide +kernel

private theorem box27141_13_gram78_run : box27141_13_gram76_right.bind (run row27141Orientation.signs 38 0x21b8b2a882a7a287b296b695b165a86495649264b6548463a26382632163a65386b195b1ba615461ba4186415341426032508640b496b6959564a364a1648463546352615061634160412130) = box27141_13_gram78_run32 :=
  run_from_eq row27141Orientation.signs 32 6 0x21b8b2a882a7a287b296b695b165a86495649264b6548463a26382632163a65386b195b1ba615461ba4186415341426032508640b496b6959564a364a1648463546352615061634160412130 box27141_13_gram78_run0_eq (box27141_13_gram78_run32_eq)

def box27141_13_gram78 : Tree 12 := .close 38 0x21b8b2a882a7a287b296b695b165a86495649264b6548463a26382632163a65386b195b1ba615461ba4186415341426032508640b496b6959564a364a1648463546352615061634160412130
private theorem box27141_13_gram78_checked : box27141_13_gram78.checkToFrom row27141Orientation.signs (fun _ => false) box27141_13_gram76_right = true :=
  Tree.checkToFrom_close_eq box27141_13_gram78_run (by decide +kernel)

def box27141_13_gram76 : Tree 12 := .split 15 0x325086b9526398b1504186313250b1655461526150616341604163406310 4 6 (-34412935606349) box27141_13_gram77 box27141_13_gram78
private theorem box27141_13_gram76_checked : box27141_13_gram76.checkToFrom row27141Orientation.signs (fun _ => false) box27141_13_gram75_left = true :=
  Tree.checkToFrom_split_eq box27141_13_gram76_run box27141_13_gram76_left_eq box27141_13_gram76_right_eq box27141_13_gram77_checked box27141_13_gram78_checked

private def box27141_13_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_13_gram75_right.bind (run row27141Orientation.signs 15 0x7320325086b9526398b15041325063407062b69154615261506163416041))).map Grid.toRows)
private def box27141_13_gram79_run0 : Option (Grid 12) := box27141_13_gram79_run0Rows.map Grid.ofRows
private theorem box27141_13_gram79_run0_eq : (box27141_13_gram75_right.bind (run row27141Orientation.signs 15 0x7320325086b9526398b15041325063407062b69154615261506163416041)) = box27141_13_gram79_run0 := by decide +kernel

private theorem box27141_13_gram79_run : box27141_13_gram75_right.bind (run row27141Orientation.signs 15 0x7320325086b9526398b15041325063407062b69154615261506163416041) = box27141_13_gram79_run0 :=
  box27141_13_gram79_run0_eq

private def box27141_13_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_13_gram79_run0 0 0 4 6 (-34412935606349) false).map Grid.toRows)
private def box27141_13_gram79_left : Option (Grid 12) := box27141_13_gram79_leftRows.map Grid.ofRows
private theorem box27141_13_gram79_left_eq : splitChild? row27141Orientation.signs box27141_13_gram79_run0 0 0 4 6 (-34412935606349) false = box27141_13_gram79_left := by decide +kernel

private def box27141_13_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_13_gram79_run0 0 0 4 6 (-34412935606349) true).map Grid.toRows)
private def box27141_13_gram79_right : Option (Grid 12) := box27141_13_gram79_rightRows.map Grid.ofRows
private theorem box27141_13_gram79_right_eq : splitChild? row27141Orientation.signs box27141_13_gram79_run0 0 0 4 6 (-34412935606349) true = box27141_13_gram79_right := by decide +kernel

private def box27141_13_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_13_gram79_left.bind (run row27141Orientation.signs 32 0x70646072706274a0764074a6a0647064a072607274a07640a2767064a072706274a0764074a6a2767064a653a07270625341764074a6a27670645463764074a67062764074a6a263a653706276325341325073205410706276325041325063407320a364504370627632546163416041))).map Grid.toRows)
private def box27141_13_gram80_run0 : Option (Grid 12) := box27141_13_gram80_run0Rows.map Grid.ofRows
private theorem box27141_13_gram80_run0_eq : (box27141_13_gram79_left.bind (run row27141Orientation.signs 32 0x70646072706274a0764074a6a0647064a072607274a07640a2767064a072706274a0764074a6a2767064a653a07270625341764074a6a27670645463764074a67062764074a6a263a653706276325341325073205410706276325041325063407320a364504370627632546163416041)) = box27141_13_gram80_run0 := by decide +kernel

private def box27141_13_gram80_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_13_gram80_run0.bind (run row27141Orientation.signs 24 0x70646072706274a0764074a6a0647064a072607274a07640a2767064a072706274a0764074a6a2767064a653a0727062))).map Grid.toRows)
private def box27141_13_gram80_run32 : Option (Grid 12) := box27141_13_gram80_run32Rows.map Grid.ofRows
private theorem box27141_13_gram80_run32_eq : (box27141_13_gram80_run0.bind (run row27141Orientation.signs 24 0x70646072706274a0764074a6a0647064a072607274a07640a2767064a072706274a0764074a6a2767064a653a0727062)) = box27141_13_gram80_run32 := by decide +kernel

private theorem box27141_13_gram80_run : box27141_13_gram79_left.bind (run row27141Orientation.signs 56 0x70646072706274a0764074a6a0647064a072607274a07640a2767064a072706274a0764074a6a2767064a653a07270625341764074a6a27670645463764074a67062764074a6a263a653706276325341325073205410706276325041325063407320a364504370627632546163416041) = box27141_13_gram80_run32 :=
  run_from_eq row27141Orientation.signs 32 24 0x70646072706274a0764074a6a0647064a072607274a07640a2767064a072706274a0764074a6a2767064a653a07270625341764074a6a27670645463764074a67062764074a6a263a653706276325341325073205410706276325041325063407320a364504370627632546163416041 box27141_13_gram80_run0_eq (box27141_13_gram80_run32_eq)

def box27141_13_gram80 : Tree 12 := .close 56 0x70646072706274a0764074a6a0647064a072607274a07640a2767064a072706274a0764074a6a2767064a653a07270625341764074a6a27670645463764074a67062764074a6a263a653706276325341325073205410706276325041325063407320a364504370627632546163416041
private theorem box27141_13_gram80_checked : box27141_13_gram80.checkToFrom row27141Orientation.signs (fun _ => false) box27141_13_gram79_left = true :=
  Tree.checkToFrom_close_eq box27141_13_gram80_run (by decide +kernel)

private theorem box27141_13_gram81_run : box27141_13_gram79_right.bind (run row27141Orientation.signs 0 0x0) = box27141_13_gram79_right :=
  run_from_zero row27141Orientation.signs 0 box27141_13_gram79_right

private def box27141_13_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_13_gram79_right 0 0 1 6 (159101047921774) false).map Grid.toRows)
private def box27141_13_gram81_left : Option (Grid 12) := box27141_13_gram81_leftRows.map Grid.ofRows
private theorem box27141_13_gram81_left_eq : splitChild? row27141Orientation.signs box27141_13_gram79_right 0 0 1 6 (159101047921774) false = box27141_13_gram81_left := by decide +kernel

private def box27141_13_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_13_gram79_right 0 0 1 6 (159101047921774) true).map Grid.toRows)
private def box27141_13_gram81_right : Option (Grid 12) := box27141_13_gram81_rightRows.map Grid.ofRows
private theorem box27141_13_gram81_right_eq : splitChild? row27141Orientation.signs box27141_13_gram79_right 0 0 1 6 (159101047921774) true = box27141_13_gram81_right := by decide +kernel

private def box27141_13_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_13_gram81_left.bind (run row27141Orientation.signs 30 0x21b882a7b296b695a864956492648463a2634263a65386b195b154615341216032508640b165a364846354635263a65386b154615361506163416041))).map Grid.toRows)
private def box27141_13_gram82_run0 : Option (Grid 12) := box27141_13_gram82_run0Rows.map Grid.ofRows
private theorem box27141_13_gram82_run0_eq : (box27141_13_gram81_left.bind (run row27141Orientation.signs 30 0x21b882a7b296b695a864956492648463a2634263a65386b195b154615341216032508640b165a364846354635263a65386b154615361506163416041)) = box27141_13_gram82_run0 := by decide +kernel

private theorem box27141_13_gram82_run : box27141_13_gram81_left.bind (run row27141Orientation.signs 30 0x21b882a7b296b695a864956492648463a2634263a65386b195b154615341216032508640b165a364846354635263a65386b154615361506163416041) = box27141_13_gram82_run0 :=
  box27141_13_gram82_run0_eq

def box27141_13_gram82 : Tree 12 := .close 30 0x21b882a7b296b695a864956492648463a2634263a65386b195b154615341216032508640b165a364846354635263a65386b154615361506163416041
private theorem box27141_13_gram82_checked : box27141_13_gram82.checkToFrom row27141Orientation.signs (fun _ => false) box27141_13_gram81_left = true :=
  Tree.checkToFrom_close_eq box27141_13_gram82_run (by decide +kernel)

private def box27141_13_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_13_gram81_right.bind (run row27141Orientation.signs 32 0x70646072706274a0764074a67064a0727462706274a04250764074a6a276a0647064a2635263a653706276325341325063407320541074a6a364a6537062763254615361506163416041))).map Grid.toRows)
private def box27141_13_gram83_run0 : Option (Grid 12) := box27141_13_gram83_run0Rows.map Grid.ofRows
private theorem box27141_13_gram83_run0_eq : (box27141_13_gram81_right.bind (run row27141Orientation.signs 32 0x70646072706274a0764074a67064a0727462706274a04250764074a6a276a0647064a2635263a653706276325341325063407320541074a6a364a6537062763254615361506163416041)) = box27141_13_gram83_run0 := by decide +kernel

private def box27141_13_gram83_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_13_gram83_run0.bind (run row27141Orientation.signs 5 0x70646072706274a07640))).map Grid.toRows)
private def box27141_13_gram83_run32 : Option (Grid 12) := box27141_13_gram83_run32Rows.map Grid.ofRows
private theorem box27141_13_gram83_run32_eq : (box27141_13_gram83_run0.bind (run row27141Orientation.signs 5 0x70646072706274a07640)) = box27141_13_gram83_run32 := by decide +kernel

private theorem box27141_13_gram83_run : box27141_13_gram81_right.bind (run row27141Orientation.signs 37 0x70646072706274a0764074a67064a0727462706274a04250764074a6a276a0647064a2635263a653706276325341325063407320541074a6a364a6537062763254615361506163416041) = box27141_13_gram83_run32 :=
  run_from_eq row27141Orientation.signs 32 5 0x70646072706274a0764074a67064a0727462706274a04250764074a6a276a0647064a2635263a653706276325341325063407320541074a6a364a6537062763254615361506163416041 box27141_13_gram83_run0_eq (box27141_13_gram83_run32_eq)

def box27141_13_gram83 : Tree 12 := .close 37 0x70646072706274a0764074a67064a0727462706274a04250764074a6a276a0647064a2635263a653706276325341325063407320541074a6a364a6537062763254615361506163416041
private theorem box27141_13_gram83_checked : box27141_13_gram83.checkToFrom row27141Orientation.signs (fun _ => false) box27141_13_gram81_right = true :=
  Tree.checkToFrom_close_eq box27141_13_gram83_run (by decide +kernel)

def box27141_13_gram81 : Tree 12 := .split 0 0x0 1 6 (159101047921774) box27141_13_gram82 box27141_13_gram83
private theorem box27141_13_gram81_checked : box27141_13_gram81.checkToFrom row27141Orientation.signs (fun _ => false) box27141_13_gram79_right = true :=
  Tree.checkToFrom_split_eq box27141_13_gram81_run box27141_13_gram81_left_eq box27141_13_gram81_right_eq box27141_13_gram82_checked box27141_13_gram83_checked

def box27141_13_gram79 : Tree 12 := .split 15 0x7320325086b9526398b15041325063407062b69154615261506163416041 4 6 (-34412935606349) box27141_13_gram80 box27141_13_gram81
private theorem box27141_13_gram79_checked : box27141_13_gram79.checkToFrom row27141Orientation.signs (fun _ => false) box27141_13_gram75_right = true :=
  Tree.checkToFrom_split_eq box27141_13_gram79_run box27141_13_gram79_left_eq box27141_13_gram79_right_eq box27141_13_gram80_checked box27141_13_gram81_checked

def box27141_13_gram75 : Tree 12 := .split 0 0x0 1 6 (153561165931352) box27141_13_gram76 box27141_13_gram79
private theorem box27141_13_gram75_checked : box27141_13_gram75.checkToFrom row27141Orientation.signs (fun _ => false) box27141_13_gram67_right = true :=
  Tree.checkToFrom_split_eq box27141_13_gram75_run box27141_13_gram75_left_eq box27141_13_gram75_right_eq box27141_13_gram76_checked box27141_13_gram79_checked

def box27141_13_gram67 : Tree 12 := .split 4 0xb165b69150616041 4 6 (-41143579110369) box27141_13_gram68 box27141_13_gram75
theorem box27141_13_gram67_checked : box27141_13_gram67.checkToFrom row27141Orientation.signs (fun _ => false) box27141_13_gram57_right = true :=
  Tree.checkToFrom_split_eq box27141_13_gram67_run box27141_13_gram67_left_eq box27141_13_gram67_right_eq box27141_13_gram68_checked box27141_13_gram75_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
