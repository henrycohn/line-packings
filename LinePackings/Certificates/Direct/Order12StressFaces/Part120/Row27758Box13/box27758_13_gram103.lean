module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27758Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27758Box13.Bounds

/-! # Gram checks for row 27758 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27758_13_gram103_run : box27758_13_gram102_left.bind (run row27758Orientation.signs 0 0x0) = box27758_13_gram102_left :=
  run_from_zero row27758Orientation.signs 0 box27758_13_gram102_left

private def box27758_13_gram103_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_13_gram102_left 0 0 1 9 (170760264365659) false).map Grid.toRows)
private def box27758_13_gram103_left : Option (Grid 12) := box27758_13_gram103_leftRows.map Grid.ofRows
private theorem box27758_13_gram103_left_eq : splitChild? row27758Orientation.signs box27758_13_gram102_left 0 0 1 9 (170760264365659) false = box27758_13_gram103_left := by decide +kernel

private def box27758_13_gram103_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_13_gram102_left 0 0 1 9 (170760264365659) true).map Grid.toRows)
private def box27758_13_gram103_right : Option (Grid 12) := box27758_13_gram103_rightRows.map Grid.ofRows
private theorem box27758_13_gram103_right_eq : splitChild? row27758Orientation.signs box27758_13_gram102_left 0 0 1 9 (170760264365659) true = box27758_13_gram103_right := by decide +kernel

private def box27758_13_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_13_gram103_left.bind (run row27758Orientation.signs 2 0x43818193))).map Grid.toRows)
private def box27758_13_gram104_run0 : Option (Grid 12) := box27758_13_gram104_run0Rows.map Grid.ofRows
private theorem box27758_13_gram104_run0_eq : (box27758_13_gram103_left.bind (run row27758Orientation.signs 2 0x43818193)) = box27758_13_gram104_run0 := by decide +kernel

private theorem box27758_13_gram104_run : box27758_13_gram103_left.bind (run row27758Orientation.signs 2 0x43818193) = box27758_13_gram104_run0 :=
  box27758_13_gram104_run0_eq

private def box27758_13_gram104_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_13_gram104_run0 0 0 4 6 (-98162346027133) false).map Grid.toRows)
private def box27758_13_gram104_left : Option (Grid 12) := box27758_13_gram104_leftRows.map Grid.ofRows
private theorem box27758_13_gram104_left_eq : splitChild? row27758Orientation.signs box27758_13_gram104_run0 0 0 4 6 (-98162346027133) false = box27758_13_gram104_left := by decide +kernel

private def box27758_13_gram104_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_13_gram104_run0 0 0 4 6 (-98162346027133) true).map Grid.toRows)
private def box27758_13_gram104_right : Option (Grid 12) := box27758_13_gram104_rightRows.map Grid.ofRows
private theorem box27758_13_gram104_right_eq : splitChild? row27758Orientation.signs box27758_13_gram104_run0 0 0 4 6 (-98162346027133) true = box27758_13_gram104_right := by decide +kernel

private theorem box27758_13_gram105_run : box27758_13_gram104_left.bind (run row27758Orientation.signs 0 0x0) = box27758_13_gram104_left :=
  run_from_zero row27758Orientation.signs 0 box27758_13_gram104_left

private def box27758_13_gram105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_13_gram104_left 0 0 1 9 (151660403630702) false).map Grid.toRows)
private def box27758_13_gram105_left : Option (Grid 12) := box27758_13_gram105_leftRows.map Grid.ofRows
private theorem box27758_13_gram105_left_eq : splitChild? row27758Orientation.signs box27758_13_gram104_left 0 0 1 9 (151660403630702) false = box27758_13_gram105_left := by decide +kernel

private def box27758_13_gram105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_13_gram104_left 0 0 1 9 (151660403630702) true).map Grid.toRows)
private def box27758_13_gram105_right : Option (Grid 12) := box27758_13_gram105_rightRows.map Grid.ofRows
private theorem box27758_13_gram105_right_eq : splitChild? row27758Orientation.signs box27758_13_gram104_left 0 0 1 9 (151660403630702) true = box27758_13_gram105_right := by decide +kernel

private def box27758_13_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_13_gram105_left.bind (run row27758Orientation.signs 9 0x708187414031823080434391509195419031))).map Grid.toRows)
private def box27758_13_gram106_run0 : Option (Grid 12) := box27758_13_gram106_run0Rows.map Grid.ofRows
private theorem box27758_13_gram106_run0_eq : (box27758_13_gram105_left.bind (run row27758Orientation.signs 9 0x708187414031823080434391509195419031)) = box27758_13_gram106_run0 := by decide +kernel

private theorem box27758_13_gram106_run : box27758_13_gram105_left.bind (run row27758Orientation.signs 9 0x708187414031823080434391509195419031) = box27758_13_gram106_run0 :=
  box27758_13_gram106_run0_eq

private def box27758_13_gram106_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_13_gram106_run0 0 0 4 6 (-109242110007977) false).map Grid.toRows)
private def box27758_13_gram106_left : Option (Grid 12) := box27758_13_gram106_leftRows.map Grid.ofRows
private theorem box27758_13_gram106_left_eq : splitChild? row27758Orientation.signs box27758_13_gram106_run0 0 0 4 6 (-109242110007977) false = box27758_13_gram106_left := by decide +kernel

private def box27758_13_gram106_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_13_gram106_run0 0 0 4 6 (-109242110007977) true).map Grid.toRows)
private def box27758_13_gram106_right : Option (Grid 12) := box27758_13_gram106_rightRows.map Grid.ofRows
private theorem box27758_13_gram106_right_eq : splitChild? row27758Orientation.signs box27758_13_gram106_run0 0 0 4 6 (-109242110007977) true = box27758_13_gram106_right := by decide +kernel

private def box27758_13_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_13_gram106_left.bind (run row27758Orientation.signs 9 0x762070547594976476207062764161946094))).map Grid.toRows)
private def box27758_13_gram107_run0 : Option (Grid 12) := box27758_13_gram107_run0Rows.map Grid.ofRows
private theorem box27758_13_gram107_run0_eq : (box27758_13_gram106_left.bind (run row27758Orientation.signs 9 0x762070547594976476207062764161946094)) = box27758_13_gram107_run0 := by decide +kernel

private theorem box27758_13_gram107_run : box27758_13_gram106_left.bind (run row27758Orientation.signs 9 0x762070547594976476207062764161946094) = box27758_13_gram107_run0 :=
  box27758_13_gram107_run0_eq

private def box27758_13_gram107_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_13_gram107_run0 0 0 1 9 (142110473263224) false).map Grid.toRows)
private def box27758_13_gram107_left : Option (Grid 12) := box27758_13_gram107_leftRows.map Grid.ofRows
private theorem box27758_13_gram107_left_eq : splitChild? row27758Orientation.signs box27758_13_gram107_run0 0 0 1 9 (142110473263224) false = box27758_13_gram107_left := by decide +kernel

private def box27758_13_gram107_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_13_gram107_run0 0 0 1 9 (142110473263224) true).map Grid.toRows)
private def box27758_13_gram107_right : Option (Grid 12) := box27758_13_gram107_rightRows.map Grid.ofRows
private theorem box27758_13_gram107_right_eq : splitChild? row27758Orientation.signs box27758_13_gram107_run0 0 0 1 9 (142110473263224) true = box27758_13_gram107_right := by decide +kernel

private def box27758_13_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_13_gram107_left.bind (run row27758Orientation.signs 12 0x974171309710736470547062764161946094439150919031))).map Grid.toRows)
private def box27758_13_gram108_run0 : Option (Grid 12) := box27758_13_gram108_run0Rows.map Grid.ofRows
private theorem box27758_13_gram108_run0_eq : (box27758_13_gram107_left.bind (run row27758Orientation.signs 12 0x974171309710736470547062764161946094439150919031)) = box27758_13_gram108_run0 := by decide +kernel

private theorem box27758_13_gram108_run : box27758_13_gram107_left.bind (run row27758Orientation.signs 12 0x974171309710736470547062764161946094439150919031) = box27758_13_gram108_run0 :=
  box27758_13_gram108_run0_eq

def box27758_13_gram108 : Tree 12 := .close 12 0x974171309710736470547062764161946094439150919031
private theorem box27758_13_gram108_checked : box27758_13_gram108.checkToFrom row27758Orientation.signs (fun _ => false) box27758_13_gram107_left = true :=
  Tree.checkToFrom_close_eq box27758_13_gram108_run (by decide +kernel)

private def box27758_13_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_13_gram107_right.bind (run row27758Orientation.signs 24 0x85bab574a8418541b48075407530a164b073b072706284917081a4618741764180314031a16565946194736481934391))).map Grid.toRows)
private def box27758_13_gram109_run0 : Option (Grid 12) := box27758_13_gram109_run0Rows.map Grid.ofRows
private theorem box27758_13_gram109_run0_eq : (box27758_13_gram107_right.bind (run row27758Orientation.signs 24 0x85bab574a8418541b48075407530a164b073b072706284917081a4618741764180314031a16565946194736481934391)) = box27758_13_gram109_run0 := by decide +kernel

private theorem box27758_13_gram109_run : box27758_13_gram107_right.bind (run row27758Orientation.signs 24 0x85bab574a8418541b48075407530a164b073b072706284917081a4618741764180314031a16565946194736481934391) = box27758_13_gram109_run0 :=
  box27758_13_gram109_run0_eq

def box27758_13_gram109 : Tree 12 := .close 24 0x85bab574a8418541b48075407530a164b073b072706284917081a4618741764180314031a16565946194736481934391
private theorem box27758_13_gram109_checked : box27758_13_gram109.checkToFrom row27758Orientation.signs (fun _ => false) box27758_13_gram107_right = true :=
  Tree.checkToFrom_close_eq box27758_13_gram109_run (by decide +kernel)

def box27758_13_gram107 : Tree 12 := .split 9 0x762070547594976476207062764161946094 1 9 (142110473263224) box27758_13_gram108 box27758_13_gram109
private theorem box27758_13_gram107_checked : box27758_13_gram107.checkToFrom row27758Orientation.signs (fun _ => false) box27758_13_gram106_left = true :=
  Tree.checkToFrom_split_eq box27758_13_gram107_run box27758_13_gram107_left_eq box27758_13_gram107_right_eq box27758_13_gram108_checked box27758_13_gram109_checked

private def box27758_13_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_13_gram106_right.bind (run row27758Orientation.signs 4 0x9764762070946094))).map Grid.toRows)
private def box27758_13_gram110_run0 : Option (Grid 12) := box27758_13_gram110_run0Rows.map Grid.ofRows
private theorem box27758_13_gram110_run0_eq : (box27758_13_gram106_right.bind (run row27758Orientation.signs 4 0x9764762070946094)) = box27758_13_gram110_run0 := by decide +kernel

private theorem box27758_13_gram110_run : box27758_13_gram106_right.bind (run row27758Orientation.signs 4 0x9764762070946094) = box27758_13_gram110_run0 :=
  box27758_13_gram110_run0_eq

private def box27758_13_gram110_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_13_gram110_run0 0 0 1 9 (142110473263224) false).map Grid.toRows)
private def box27758_13_gram110_left : Option (Grid 12) := box27758_13_gram110_leftRows.map Grid.ofRows
private theorem box27758_13_gram110_left_eq : splitChild? row27758Orientation.signs box27758_13_gram110_run0 0 0 1 9 (142110473263224) false = box27758_13_gram110_left := by decide +kernel

private def box27758_13_gram110_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_13_gram110_run0 0 0 1 9 (142110473263224) true).map Grid.toRows)
private def box27758_13_gram110_right : Option (Grid 12) := box27758_13_gram110_rightRows.map Grid.ofRows
private theorem box27758_13_gram110_right_eq : splitChild? row27758Orientation.signs box27758_13_gram110_run0 0 0 1 9 (142110473263224) true = box27758_13_gram110_right := by decide +kernel

private def box27758_13_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_13_gram110_left.bind (run row27758Orientation.signs 32 0x85bab584a841b480a450a1656574b073b072a061a4517620b398a165b9846574736470627620b485759460949764a164a06470548593706275617641534180314031762121607620659461947094609470548493819375914391509195419031))).map Grid.toRows)
private def box27758_13_gram111_run0 : Option (Grid 12) := box27758_13_gram111_run0Rows.map Grid.ofRows
private theorem box27758_13_gram111_run0_eq : (box27758_13_gram110_left.bind (run row27758Orientation.signs 32 0x85bab584a841b480a450a1656574b073b072a061a4517620b398a165b9846574736470627620b485759460949764a164a06470548593706275617641534180314031762121607620659461947094609470548493819375914391509195419031)) = box27758_13_gram111_run0 := by decide +kernel

private def box27758_13_gram111_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_13_gram111_run0.bind (run row27758Orientation.signs 16 0x85bab584a841b480a450a1656574b073b072a061a4517620b398a165b9846574))).map Grid.toRows)
private def box27758_13_gram111_run32 : Option (Grid 12) := box27758_13_gram111_run32Rows.map Grid.ofRows
private theorem box27758_13_gram111_run32_eq : (box27758_13_gram111_run0.bind (run row27758Orientation.signs 16 0x85bab584a841b480a450a1656574b073b072a061a4517620b398a165b9846574)) = box27758_13_gram111_run32 := by decide +kernel

private theorem box27758_13_gram111_run : box27758_13_gram110_left.bind (run row27758Orientation.signs 48 0x85bab584a841b480a450a1656574b073b072a061a4517620b398a165b9846574736470627620b485759460949764a164a06470548593706275617641534180314031762121607620659461947094609470548493819375914391509195419031) = box27758_13_gram111_run32 :=
  run_from_eq row27758Orientation.signs 32 16 0x85bab584a841b480a450a1656574b073b072a061a4517620b398a165b9846574736470627620b485759460949764a164a06470548593706275617641534180314031762121607620659461947094609470548493819375914391509195419031 box27758_13_gram111_run0_eq (box27758_13_gram111_run32_eq)

def box27758_13_gram111 : Tree 12 := .close 48 0x85bab584a841b480a450a1656574b073b072a061a4517620b398a165b9846574736470627620b485759460949764a164a06470548593706275617641534180314031762121607620659461947094609470548493819375914391509195419031
private theorem box27758_13_gram111_checked : box27758_13_gram111.checkToFrom row27758Orientation.signs (fun _ => false) box27758_13_gram110_left = true :=
  Tree.checkToFrom_close_eq box27758_13_gram111_run (by decide +kernel)

private def box27758_13_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_13_gram110_right.bind (run row27758Orientation.signs 32 0x85bab574a821b48075949764b083b0727081408182718761a261762184902180b398a16582618641854165418031403121606194b98484938193439195419031))).map Grid.toRows)
private def box27758_13_gram112_run0 : Option (Grid 12) := box27758_13_gram112_run0Rows.map Grid.ofRows
private theorem box27758_13_gram112_run0_eq : (box27758_13_gram110_right.bind (run row27758Orientation.signs 32 0x85bab574a821b48075949764b083b0727081408182718761a261762184902180b398a16582618641854165418031403121606194b98484938193439195419031)) = box27758_13_gram112_run0 := by decide +kernel

private theorem box27758_13_gram112_run : box27758_13_gram110_right.bind (run row27758Orientation.signs 32 0x85bab574a821b48075949764b083b0727081408182718761a261762184902180b398a16582618641854165418031403121606194b98484938193439195419031) = box27758_13_gram112_run0 :=
  box27758_13_gram112_run0_eq

def box27758_13_gram112 : Tree 12 := .close 32 0x85bab574a821b48075949764b083b0727081408182718761a261762184902180b398a16582618641854165418031403121606194b98484938193439195419031
private theorem box27758_13_gram112_checked : box27758_13_gram112.checkToFrom row27758Orientation.signs (fun _ => false) box27758_13_gram110_right = true :=
  Tree.checkToFrom_close_eq box27758_13_gram112_run (by decide +kernel)

def box27758_13_gram110 : Tree 12 := .split 4 0x9764762070946094 1 9 (142110473263224) box27758_13_gram111 box27758_13_gram112
private theorem box27758_13_gram110_checked : box27758_13_gram110.checkToFrom row27758Orientation.signs (fun _ => false) box27758_13_gram106_right = true :=
  Tree.checkToFrom_split_eq box27758_13_gram110_run box27758_13_gram110_left_eq box27758_13_gram110_right_eq box27758_13_gram111_checked box27758_13_gram112_checked

def box27758_13_gram106 : Tree 12 := .split 9 0x708187414031823080434391509195419031 4 6 (-109242110007977) box27758_13_gram107 box27758_13_gram110
private theorem box27758_13_gram106_checked : box27758_13_gram106.checkToFrom row27758Orientation.signs (fun _ => false) box27758_13_gram105_left = true :=
  Tree.checkToFrom_split_eq box27758_13_gram106_run box27758_13_gram106_left_eq box27758_13_gram106_right_eq box27758_13_gram107_checked box27758_13_gram110_checked

private def box27758_13_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_13_gram105_right.bind (run row27758Orientation.signs 19 0x216060944281408185418490408184908230b072708140818741803161948193809195419031))).map Grid.toRows)
private def box27758_13_gram113_run0 : Option (Grid 12) := box27758_13_gram113_run0Rows.map Grid.ofRows
private theorem box27758_13_gram113_run0_eq : (box27758_13_gram105_right.bind (run row27758Orientation.signs 19 0x216060944281408185418490408184908230b072708140818741803161948193809195419031)) = box27758_13_gram113_run0 := by decide +kernel

private theorem box27758_13_gram113_run : box27758_13_gram105_right.bind (run row27758Orientation.signs 19 0x216060944281408185418490408184908230b072708140818741803161948193809195419031) = box27758_13_gram113_run0 :=
  box27758_13_gram113_run0_eq

private def box27758_13_gram113_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_13_gram113_run0 0 0 4 6 (-109242110007977) false).map Grid.toRows)
private def box27758_13_gram113_left : Option (Grid 12) := box27758_13_gram113_leftRows.map Grid.ofRows
private theorem box27758_13_gram113_left_eq : splitChild? row27758Orientation.signs box27758_13_gram113_run0 0 0 4 6 (-109242110007977) false = box27758_13_gram113_left := by decide +kernel

private def box27758_13_gram113_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_13_gram113_run0 0 0 4 6 (-109242110007977) true).map Grid.toRows)
private def box27758_13_gram113_right : Option (Grid 12) := box27758_13_gram113_rightRows.map Grid.ofRows
private theorem box27758_13_gram113_right_eq : splitChild? row27758Orientation.signs box27758_13_gram113_run0 0 0 4 6 (-109242110007977) true = box27758_13_gram113_right := by decide +kernel

private def box27758_13_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_13_gram113_left.bind (run row27758Orientation.signs 29 0x85bab574a861a821a1657594657497648271a2617621b4802180a16575949764b083826186416541762121807620b3986194b984826442608640))).map Grid.toRows)
private def box27758_13_gram114_run0 : Option (Grid 12) := box27758_13_gram114_run0Rows.map Grid.ofRows
private theorem box27758_13_gram114_run0_eq : (box27758_13_gram113_left.bind (run row27758Orientation.signs 29 0x85bab574a861a821a1657594657497648271a2617621b4802180a16575949764b083826186416541762121807620b3986194b984826442608640)) = box27758_13_gram114_run0 := by decide +kernel

private theorem box27758_13_gram114_run : box27758_13_gram113_left.bind (run row27758Orientation.signs 29 0x85bab574a861a821a1657594657497648271a2617621b4802180a16575949764b083826186416541762121807620b3986194b984826442608640) = box27758_13_gram114_run0 :=
  box27758_13_gram114_run0_eq

def box27758_13_gram114 : Tree 12 := .close 29 0x85bab574a861a821a1657594657497648271a2617621b4802180a16575949764b083826186416541762121807620b3986194b984826442608640
private theorem box27758_13_gram114_checked : box27758_13_gram114.checkToFrom row27758Orientation.signs (fun _ => false) box27758_13_gram113_left = true :=
  Tree.checkToFrom_close_eq box27758_13_gram114_run (by decide +kernel)

private def box27758_13_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_13_gram113_right.bind (run row27758Orientation.signs 24 0x85baa861a821a165b5846574a2617621b4802180a16575949764b08382618641654176212180b3986194b98482618641))).map Grid.toRows)
private def box27758_13_gram115_run0 : Option (Grid 12) := box27758_13_gram115_run0Rows.map Grid.ofRows
private theorem box27758_13_gram115_run0_eq : (box27758_13_gram113_right.bind (run row27758Orientation.signs 24 0x85baa861a821a165b5846574a2617621b4802180a16575949764b08382618641654176212180b3986194b98482618641)) = box27758_13_gram115_run0 := by decide +kernel

private theorem box27758_13_gram115_run : box27758_13_gram113_right.bind (run row27758Orientation.signs 24 0x85baa861a821a165b5846574a2617621b4802180a16575949764b08382618641654176212180b3986194b98482618641) = box27758_13_gram115_run0 :=
  box27758_13_gram115_run0_eq

def box27758_13_gram115 : Tree 12 := .close 24 0x85baa861a821a165b5846574a2617621b4802180a16575949764b08382618641654176212180b3986194b98482618641
private theorem box27758_13_gram115_checked : box27758_13_gram115.checkToFrom row27758Orientation.signs (fun _ => false) box27758_13_gram113_right = true :=
  Tree.checkToFrom_close_eq box27758_13_gram115_run (by decide +kernel)

def box27758_13_gram113 : Tree 12 := .split 19 0x216060944281408185418490408184908230b072708140818741803161948193809195419031 4 6 (-109242110007977) box27758_13_gram114 box27758_13_gram115
private theorem box27758_13_gram113_checked : box27758_13_gram113.checkToFrom row27758Orientation.signs (fun _ => false) box27758_13_gram105_right = true :=
  Tree.checkToFrom_split_eq box27758_13_gram113_run box27758_13_gram113_left_eq box27758_13_gram113_right_eq box27758_13_gram114_checked box27758_13_gram115_checked

def box27758_13_gram105 : Tree 12 := .split 0 0x0 1 9 (151660403630702) box27758_13_gram106 box27758_13_gram113
private theorem box27758_13_gram105_checked : box27758_13_gram105.checkToFrom row27758Orientation.signs (fun _ => false) box27758_13_gram104_left = true :=
  Tree.checkToFrom_split_eq box27758_13_gram105_run box27758_13_gram105_left_eq box27758_13_gram105_right_eq box27758_13_gram106_checked box27758_13_gram113_checked

private theorem box27758_13_gram116_run : box27758_13_gram104_right.bind (run row27758Orientation.signs 0 0x0) = box27758_13_gram104_right :=
  run_from_zero row27758Orientation.signs 0 box27758_13_gram104_right

private def box27758_13_gram116_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_13_gram104_right 0 0 1 9 (151660403630702) false).map Grid.toRows)
private def box27758_13_gram116_left : Option (Grid 12) := box27758_13_gram116_leftRows.map Grid.ofRows
private theorem box27758_13_gram116_left_eq : splitChild? row27758Orientation.signs box27758_13_gram104_right 0 0 1 9 (151660403630702) false = box27758_13_gram116_left := by decide +kernel

private def box27758_13_gram116_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_13_gram104_right 0 0 1 9 (151660403630702) true).map Grid.toRows)
private def box27758_13_gram116_right : Option (Grid 12) := box27758_13_gram116_rightRows.map Grid.ofRows
private theorem box27758_13_gram116_right_eq : splitChild? row27758Orientation.signs box27758_13_gram104_right 0 0 1 9 (151660403630702) true = box27758_13_gram116_right := by decide +kernel

private def box27758_13_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_13_gram116_left.bind (run row27758Orientation.signs 6 0x534143814031823081934391))).map Grid.toRows)
private def box27758_13_gram117_run0 : Option (Grid 12) := box27758_13_gram117_run0Rows.map Grid.ofRows
private theorem box27758_13_gram117_run0_eq : (box27758_13_gram116_left.bind (run row27758Orientation.signs 6 0x534143814031823081934391)) = box27758_13_gram117_run0 := by decide +kernel

private theorem box27758_13_gram117_run : box27758_13_gram116_left.bind (run row27758Orientation.signs 6 0x534143814031823081934391) = box27758_13_gram117_run0 :=
  box27758_13_gram117_run0_eq

private def box27758_13_gram117_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_13_gram117_run0 0 0 4 6 (-87082582046289) false).map Grid.toRows)
private def box27758_13_gram117_left : Option (Grid 12) := box27758_13_gram117_leftRows.map Grid.ofRows
private theorem box27758_13_gram117_left_eq : splitChild? row27758Orientation.signs box27758_13_gram117_run0 0 0 4 6 (-87082582046289) false = box27758_13_gram117_left := by decide +kernel

private def box27758_13_gram117_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_13_gram117_run0 0 0 4 6 (-87082582046289) true).map Grid.toRows)
private def box27758_13_gram117_right : Option (Grid 12) := box27758_13_gram117_rightRows.map Grid.ofRows
private theorem box27758_13_gram117_right_eq : splitChild? row27758Orientation.signs box27758_13_gram117_run0 0 0 4 6 (-87082582046289) true = box27758_13_gram117_right := by decide +kernel

private theorem box27758_13_gram118_run : box27758_13_gram117_left.bind (run row27758Orientation.signs 0 0x0) = box27758_13_gram117_left :=
  run_from_zero row27758Orientation.signs 0 box27758_13_gram117_left

private def box27758_13_gram118_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_13_gram117_left 0 0 1 9 (142110473263224) false).map Grid.toRows)
private def box27758_13_gram118_left : Option (Grid 12) := box27758_13_gram118_leftRows.map Grid.ofRows
private theorem box27758_13_gram118_left_eq : splitChild? row27758Orientation.signs box27758_13_gram117_left 0 0 1 9 (142110473263224) false = box27758_13_gram118_left := by decide +kernel

private def box27758_13_gram118_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_13_gram117_left 0 0 1 9 (142110473263224) true).map Grid.toRows)
private def box27758_13_gram118_right : Option (Grid 12) := box27758_13_gram118_rightRows.map Grid.ofRows
private theorem box27758_13_gram118_right_eq : splitChild? row27758Orientation.signs box27758_13_gram117_left 0 0 1 9 (142110473263224) true = box27758_13_gram118_right := by decide +kernel

private def box27758_13_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_13_gram118_left.bind (run row27758Orientation.signs 32 0x41a5a185a184a851a4518451a84185baa184a154a861a841a450a085a084a154a841a450a084a450a064a461a061a1656094b58485936541534180314031869461948493819343918091509195419031))).map Grid.toRows)
private def box27758_13_gram119_run0 : Option (Grid 12) := box27758_13_gram119_run0Rows.map Grid.ofRows
private theorem box27758_13_gram119_run0_eq : (box27758_13_gram118_left.bind (run row27758Orientation.signs 32 0x41a5a185a184a851a4518451a84185baa184a154a861a841a450a085a084a154a841a450a084a450a064a461a061a1656094b58485936541534180314031869461948493819343918091509195419031)) = box27758_13_gram119_run0 := by decide +kernel

private def box27758_13_gram119_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_13_gram119_run0.bind (run row27758Orientation.signs 8 0x41a5a185a184a851a4518451a84185ba))).map Grid.toRows)
private def box27758_13_gram119_run32 : Option (Grid 12) := box27758_13_gram119_run32Rows.map Grid.ofRows
private theorem box27758_13_gram119_run32_eq : (box27758_13_gram119_run0.bind (run row27758Orientation.signs 8 0x41a5a185a184a851a4518451a84185ba)) = box27758_13_gram119_run32 := by decide +kernel

private theorem box27758_13_gram119_run : box27758_13_gram118_left.bind (run row27758Orientation.signs 40 0x41a5a185a184a851a4518451a84185baa184a154a861a841a450a085a084a154a841a450a084a450a064a461a061a1656094b58485936541534180314031869461948493819343918091509195419031) = box27758_13_gram119_run32 :=
  run_from_eq row27758Orientation.signs 32 8 0x41a5a185a184a851a4518451a84185baa184a154a861a841a450a085a084a154a841a450a084a450a064a461a061a1656094b58485936541534180314031869461948493819343918091509195419031 box27758_13_gram119_run0_eq (box27758_13_gram119_run32_eq)

def box27758_13_gram119 : Tree 12 := .close 40 0x41a5a185a184a851a4518451a84185baa184a154a861a841a450a085a084a154a841a450a084a450a064a461a061a1656094b58485936541534180314031869461948493819343918091509195419031
private theorem box27758_13_gram119_checked : box27758_13_gram119.checkToFrom row27758Orientation.signs (fun _ => false) box27758_13_gram118_left = true :=
  Tree.checkToFrom_close_eq box27758_13_gram119_run (by decide +kernel)

private def box27758_13_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_13_gram118_right.bind (run row27758Orientation.signs 15 0x85bab584a861a84186418541a1656541a495659461948493819343919541))).map Grid.toRows)
private def box27758_13_gram120_run0 : Option (Grid 12) := box27758_13_gram120_run0Rows.map Grid.ofRows
private theorem box27758_13_gram120_run0_eq : (box27758_13_gram118_right.bind (run row27758Orientation.signs 15 0x85bab584a861a84186418541a1656541a495659461948493819343919541)) = box27758_13_gram120_run0 := by decide +kernel

private theorem box27758_13_gram120_run : box27758_13_gram118_right.bind (run row27758Orientation.signs 15 0x85bab584a861a84186418541a1656541a495659461948493819343919541) = box27758_13_gram120_run0 :=
  box27758_13_gram120_run0_eq

def box27758_13_gram120 : Tree 12 := .close 15 0x85bab584a861a84186418541a1656541a495659461948493819343919541
private theorem box27758_13_gram120_checked : box27758_13_gram120.checkToFrom row27758Orientation.signs (fun _ => false) box27758_13_gram118_right = true :=
  Tree.checkToFrom_close_eq box27758_13_gram120_run (by decide +kernel)

def box27758_13_gram118 : Tree 12 := .split 0 0x0 1 9 (142110473263224) box27758_13_gram119 box27758_13_gram120
private theorem box27758_13_gram118_checked : box27758_13_gram118.checkToFrom row27758Orientation.signs (fun _ => false) box27758_13_gram117_left = true :=
  Tree.checkToFrom_split_eq box27758_13_gram118_run box27758_13_gram118_left_eq box27758_13_gram118_right_eq box27758_13_gram119_checked box27758_13_gram120_checked

private def box27758_13_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_13_gram117_right.bind (run row27758Orientation.signs 1 0x6394))).map Grid.toRows)
private def box27758_13_gram121_run0 : Option (Grid 12) := box27758_13_gram121_run0Rows.map Grid.ofRows
private theorem box27758_13_gram121_run0_eq : (box27758_13_gram117_right.bind (run row27758Orientation.signs 1 0x6394)) = box27758_13_gram121_run0 := by decide +kernel

private theorem box27758_13_gram121_run : box27758_13_gram117_right.bind (run row27758Orientation.signs 1 0x6394) = box27758_13_gram121_run0 :=
  box27758_13_gram121_run0_eq

private def box27758_13_gram121_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_13_gram121_run0 0 0 1 9 (142110473263224) false).map Grid.toRows)
private def box27758_13_gram121_left : Option (Grid 12) := box27758_13_gram121_leftRows.map Grid.ofRows
private theorem box27758_13_gram121_left_eq : splitChild? row27758Orientation.signs box27758_13_gram121_run0 0 0 1 9 (142110473263224) false = box27758_13_gram121_left := by decide +kernel

private def box27758_13_gram121_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_13_gram121_run0 0 0 1 9 (142110473263224) true).map Grid.toRows)
private def box27758_13_gram121_right : Option (Grid 12) := box27758_13_gram121_rightRows.map Grid.ofRows
private theorem box27758_13_gram121_right_eq : splitChild? row27758Orientation.signs box27758_13_gram121_run0 0 0 1 9 (142110473263224) true = box27758_13_gram121_right := by decide +kernel

private def box27758_13_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_13_gram121_left.bind (run row27758Orientation.signs 25 0x958185baa861a841a450a165b5848593a062a061864165415341a495a1656594619460948493819365434391509195419031))).map Grid.toRows)
private def box27758_13_gram122_run0 : Option (Grid 12) := box27758_13_gram122_run0Rows.map Grid.ofRows
private theorem box27758_13_gram122_run0_eq : (box27758_13_gram121_left.bind (run row27758Orientation.signs 25 0x958185baa861a841a450a165b5848593a062a061864165415341a495a1656594619460948493819365434391509195419031)) = box27758_13_gram122_run0 := by decide +kernel

private theorem box27758_13_gram122_run : box27758_13_gram121_left.bind (run row27758Orientation.signs 25 0x958185baa861a841a450a165b5848593a062a061864165415341a495a1656594619460948493819365434391509195419031) = box27758_13_gram122_run0 :=
  box27758_13_gram122_run0_eq

def box27758_13_gram122 : Tree 12 := .close 25 0x958185baa861a841a450a165b5848593a062a061864165415341a495a1656594619460948493819365434391509195419031
private theorem box27758_13_gram122_checked : box27758_13_gram122.checkToFrom row27758Orientation.signs (fun _ => false) box27758_13_gram121_left = true :=
  Tree.checkToFrom_close_eq box27758_13_gram122_run (by decide +kernel)

private def box27758_13_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_13_gram121_right.bind (run row27758Orientation.signs 30 0xa064a062a481a2818261a45184902160a186a16560946593a84186416541534180314031a495a1656594639461948493819365438043439195419031))).map Grid.toRows)
private def box27758_13_gram123_run0 : Option (Grid 12) := box27758_13_gram123_run0Rows.map Grid.ofRows
private theorem box27758_13_gram123_run0_eq : (box27758_13_gram121_right.bind (run row27758Orientation.signs 30 0xa064a062a481a2818261a45184902160a186a16560946593a84186416541534180314031a495a1656594639461948493819365438043439195419031)) = box27758_13_gram123_run0 := by decide +kernel

private theorem box27758_13_gram123_run : box27758_13_gram121_right.bind (run row27758Orientation.signs 30 0xa064a062a481a2818261a45184902160a186a16560946593a84186416541534180314031a495a1656594639461948493819365438043439195419031) = box27758_13_gram123_run0 :=
  box27758_13_gram123_run0_eq

def box27758_13_gram123 : Tree 12 := .close 30 0xa064a062a481a2818261a45184902160a186a16560946593a84186416541534180314031a495a1656594639461948493819365438043439195419031
private theorem box27758_13_gram123_checked : box27758_13_gram123.checkToFrom row27758Orientation.signs (fun _ => false) box27758_13_gram121_right = true :=
  Tree.checkToFrom_close_eq box27758_13_gram123_run (by decide +kernel)

def box27758_13_gram121 : Tree 12 := .split 1 0x6394 1 9 (142110473263224) box27758_13_gram122 box27758_13_gram123
private theorem box27758_13_gram121_checked : box27758_13_gram121.checkToFrom row27758Orientation.signs (fun _ => false) box27758_13_gram117_right = true :=
  Tree.checkToFrom_split_eq box27758_13_gram121_run box27758_13_gram121_left_eq box27758_13_gram121_right_eq box27758_13_gram122_checked box27758_13_gram123_checked

def box27758_13_gram117 : Tree 12 := .split 6 0x534143814031823081934391 4 6 (-87082582046289) box27758_13_gram118 box27758_13_gram121
private theorem box27758_13_gram117_checked : box27758_13_gram117.checkToFrom row27758Orientation.signs (fun _ => false) box27758_13_gram116_left = true :=
  Tree.checkToFrom_split_eq box27758_13_gram117_run box27758_13_gram117_left_eq box27758_13_gram117_right_eq box27758_13_gram118_checked box27758_13_gram121_checked

private def box27758_13_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_13_gram116_right.bind (run row27758Orientation.signs 32 0x85bab584a8618541a821b4802180a186a16561846574b0838271a2618261a8217621849021808640b398a1656094b9847584618487644081a2618261854165417621b48021808640762082618490218061846084826465934281408184904260216086408230a165639460946084b0836543b0727081408187418641534180316194849381934391809195419031))).map Grid.toRows)
private def box27758_13_gram124_run0 : Option (Grid 12) := box27758_13_gram124_run0Rows.map Grid.ofRows
private theorem box27758_13_gram124_run0_eq : (box27758_13_gram116_right.bind (run row27758Orientation.signs 32 0x85bab584a8618541a821b4802180a186a16561846574b0838271a2618261a8217621849021808640b398a1656094b9847584618487644081a2618261854165417621b48021808640762082618490218061846084826465934281408184904260216086408230a165639460946084b0836543b0727081408187418641534180316194849381934391809195419031)) = box27758_13_gram124_run0 := by decide +kernel

private def box27758_13_gram124_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_13_gram124_run0.bind (run row27758Orientation.signs 32 0x85bab584a8618541a821b4802180a186a16561846574b0838271a2618261a8217621849021808640b398a1656094b9847584618487644081a2618261854165417621b48021808640762082618490))).map Grid.toRows)
private def box27758_13_gram124_run32 : Option (Grid 12) := box27758_13_gram124_run32Rows.map Grid.ofRows
private theorem box27758_13_gram124_run32_eq : (box27758_13_gram124_run0.bind (run row27758Orientation.signs 32 0x85bab584a8618541a821b4802180a186a16561846574b0838271a2618261a8217621849021808640b398a1656094b9847584618487644081a2618261854165417621b48021808640762082618490)) = box27758_13_gram124_run32 := by decide +kernel

private def box27758_13_gram124_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_13_gram124_run32.bind (run row27758Orientation.signs 7 0x85bab584a8618541a821b4802180))).map Grid.toRows)
private def box27758_13_gram124_run64 : Option (Grid 12) := box27758_13_gram124_run64Rows.map Grid.ofRows
private theorem box27758_13_gram124_run64_eq : (box27758_13_gram124_run32.bind (run row27758Orientation.signs 7 0x85bab584a8618541a821b4802180)) = box27758_13_gram124_run64 := by decide +kernel

private theorem box27758_13_gram124_run : box27758_13_gram116_right.bind (run row27758Orientation.signs 71 0x85bab584a8618541a821b4802180a186a16561846574b0838271a2618261a8217621849021808640b398a1656094b9847584618487644081a2618261854165417621b48021808640762082618490218061846084826465934281408184904260216086408230a165639460946084b0836543b0727081408187418641534180316194849381934391809195419031) = box27758_13_gram124_run64 :=
  run_from_eq row27758Orientation.signs 32 39 0x85bab584a8618541a821b4802180a186a16561846574b0838271a2618261a8217621849021808640b398a1656094b9847584618487644081a2618261854165417621b48021808640762082618490218061846084826465934281408184904260216086408230a165639460946084b0836543b0727081408187418641534180316194849381934391809195419031 box27758_13_gram124_run0_eq (run_from_eq row27758Orientation.signs 32 7 0x85bab584a8618541a821b4802180a186a16561846574b0838271a2618261a8217621849021808640b398a1656094b9847584618487644081a2618261854165417621b48021808640762082618490 box27758_13_gram124_run32_eq (box27758_13_gram124_run64_eq))

def box27758_13_gram124 : Tree 12 := .close 71 0x85bab584a8618541a821b4802180a186a16561846574b0838271a2618261a8217621849021808640b398a1656094b9847584618487644081a2618261854165417621b48021808640762082618490218061846084826465934281408184904260216086408230a165639460946084b0836543b0727081408187418641534180316194849381934391809195419031
private theorem box27758_13_gram124_checked : box27758_13_gram124.checkToFrom row27758Orientation.signs (fun _ => false) box27758_13_gram116_right = true :=
  Tree.checkToFrom_close_eq box27758_13_gram124_run (by decide +kernel)

def box27758_13_gram116 : Tree 12 := .split 0 0x0 1 9 (151660403630702) box27758_13_gram117 box27758_13_gram124
private theorem box27758_13_gram116_checked : box27758_13_gram116.checkToFrom row27758Orientation.signs (fun _ => false) box27758_13_gram104_right = true :=
  Tree.checkToFrom_split_eq box27758_13_gram116_run box27758_13_gram116_left_eq box27758_13_gram116_right_eq box27758_13_gram117_checked box27758_13_gram124_checked

def box27758_13_gram104 : Tree 12 := .split 2 0x43818193 4 6 (-98162346027133) box27758_13_gram105 box27758_13_gram116
private theorem box27758_13_gram104_checked : box27758_13_gram104.checkToFrom row27758Orientation.signs (fun _ => false) box27758_13_gram103_left = true :=
  Tree.checkToFrom_split_eq box27758_13_gram104_run box27758_13_gram104_left_eq box27758_13_gram104_right_eq box27758_13_gram105_checked box27758_13_gram116_checked

private def box27758_13_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_13_gram103_right.bind (run row27758Orientation.signs 8 0x40818490408182718031819380919031))).map Grid.toRows)
private def box27758_13_gram125_run0 : Option (Grid 12) := box27758_13_gram125_run0Rows.map Grid.ofRows
private theorem box27758_13_gram125_run0_eq : (box27758_13_gram103_right.bind (run row27758Orientation.signs 8 0x40818490408182718031819380919031)) = box27758_13_gram125_run0 := by decide +kernel

private theorem box27758_13_gram125_run : box27758_13_gram103_right.bind (run row27758Orientation.signs 8 0x40818490408182718031819380919031) = box27758_13_gram125_run0 :=
  box27758_13_gram125_run0_eq

private def box27758_13_gram125_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_13_gram125_run0 0 0 4 6 (-98162346027133) false).map Grid.toRows)
private def box27758_13_gram125_left : Option (Grid 12) := box27758_13_gram125_leftRows.map Grid.ofRows
private theorem box27758_13_gram125_left_eq : splitChild? row27758Orientation.signs box27758_13_gram125_run0 0 0 4 6 (-98162346027133) false = box27758_13_gram125_left := by decide +kernel

private def box27758_13_gram125_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_13_gram125_run0 0 0 4 6 (-98162346027133) true).map Grid.toRows)
private def box27758_13_gram125_right : Option (Grid 12) := box27758_13_gram125_rightRows.map Grid.ofRows
private theorem box27758_13_gram125_right_eq : splitChild? row27758Orientation.signs box27758_13_gram125_run0 0 0 4 6 (-98162346027133) true = box27758_13_gram125_right := by decide +kernel

private theorem box27758_13_gram126_run : box27758_13_gram125_left.bind (run row27758Orientation.signs 0 0x0) = box27758_13_gram125_left :=
  run_from_zero row27758Orientation.signs 0 box27758_13_gram125_left

private def box27758_13_gram126_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_13_gram125_left 0 0 1 9 (189860125100616) false).map Grid.toRows)
private def box27758_13_gram126_left : Option (Grid 12) := box27758_13_gram126_leftRows.map Grid.ofRows
private theorem box27758_13_gram126_left_eq : splitChild? row27758Orientation.signs box27758_13_gram125_left 0 0 1 9 (189860125100616) false = box27758_13_gram126_left := by decide +kernel

private def box27758_13_gram126_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_13_gram125_left 0 0 1 9 (189860125100616) true).map Grid.toRows)
private def box27758_13_gram126_right : Option (Grid 12) := box27758_13_gram126_rightRows.map Grid.ofRows
private theorem box27758_13_gram126_right_eq : splitChild? row27758Orientation.signs box27758_13_gram125_left 0 0 1 9 (189860125100616) true = box27758_13_gram126_right := by decide +kernel

private def box27758_13_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_13_gram126_left.bind (run row27758Orientation.signs 32 0x7584b083a261826153412180b398a165b9848261854121808264438142815041849042608640b07270814081826187418641803184906594619460948193439195419031))).map Grid.toRows)
private def box27758_13_gram127_run0 : Option (Grid 12) := box27758_13_gram127_run0Rows.map Grid.ofRows
private theorem box27758_13_gram127_run0_eq : (box27758_13_gram126_left.bind (run row27758Orientation.signs 32 0x7584b083a261826153412180b398a165b9848261854121808264438142815041849042608640b07270814081826187418641803184906594619460948193439195419031)) = box27758_13_gram127_run0 := by decide +kernel

private def box27758_13_gram127_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_13_gram127_run0.bind (run row27758Orientation.signs 2 0x7584b083))).map Grid.toRows)
private def box27758_13_gram127_run32 : Option (Grid 12) := box27758_13_gram127_run32Rows.map Grid.ofRows
private theorem box27758_13_gram127_run32_eq : (box27758_13_gram127_run0.bind (run row27758Orientation.signs 2 0x7584b083)) = box27758_13_gram127_run32 := by decide +kernel

private theorem box27758_13_gram127_run : box27758_13_gram126_left.bind (run row27758Orientation.signs 34 0x7584b083a261826153412180b398a165b9848261854121808264438142815041849042608640b07270814081826187418641803184906594619460948193439195419031) = box27758_13_gram127_run32 :=
  run_from_eq row27758Orientation.signs 32 2 0x7584b083a261826153412180b398a165b9848261854121808264438142815041849042608640b07270814081826187418641803184906594619460948193439195419031 box27758_13_gram127_run0_eq (box27758_13_gram127_run32_eq)

private def box27758_13_gram127_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_13_gram127_run32 0 0 4 6 (-109242110007977) false).map Grid.toRows)
private def box27758_13_gram127_left : Option (Grid 12) := box27758_13_gram127_leftRows.map Grid.ofRows
private theorem box27758_13_gram127_left_eq : splitChild? row27758Orientation.signs box27758_13_gram127_run32 0 0 4 6 (-109242110007977) false = box27758_13_gram127_left := by decide +kernel

private def box27758_13_gram127_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_13_gram127_run32 0 0 4 6 (-109242110007977) true).map Grid.toRows)
private def box27758_13_gram127_right : Option (Grid 12) := box27758_13_gram127_rightRows.map Grid.ofRows
private theorem box27758_13_gram127_right_eq : splitChild? row27758Orientation.signs box27758_13_gram127_run32 0 0 4 6 (-109242110007977) true = box27758_13_gram127_right := by decide +kernel

private def box27758_13_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_13_gram127_left.bind (run row27758Orientation.signs 21 0x3210b0727081a26182613261874121807164a8618261a82176212180a165a261826186416541a1656194))).map Grid.toRows)
private def box27758_13_gram128_run0 : Option (Grid 12) := box27758_13_gram128_run0Rows.map Grid.ofRows
private theorem box27758_13_gram128_run0_eq : (box27758_13_gram127_left.bind (run row27758Orientation.signs 21 0x3210b0727081a26182613261874121807164a8618261a82176212180a165a261826186416541a1656194)) = box27758_13_gram128_run0 := by decide +kernel

private theorem box27758_13_gram128_run : box27758_13_gram127_left.bind (run row27758Orientation.signs 21 0x3210b0727081a26182613261874121807164a8618261a82176212180a165a261826186416541a1656194) = box27758_13_gram128_run0 :=
  box27758_13_gram128_run0_eq

private def box27758_13_gram128_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_13_gram128_run0 0 0 1 9 (180310194733137) false).map Grid.toRows)
private def box27758_13_gram128_left : Option (Grid 12) := box27758_13_gram128_leftRows.map Grid.ofRows
private theorem box27758_13_gram128_left_eq : splitChild? row27758Orientation.signs box27758_13_gram128_run0 0 0 1 9 (180310194733137) false = box27758_13_gram128_left := by decide +kernel

private def box27758_13_gram128_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_13_gram128_run0 0 0 1 9 (180310194733137) true).map Grid.toRows)
private def box27758_13_gram128_right : Option (Grid 12) := box27758_13_gram128_rightRows.map Grid.ofRows
private theorem box27758_13_gram128_right_eq : splitChild? row27758Orientation.signs box27758_13_gram128_run0 0 0 1 9 (180310194733137) true = box27758_13_gram128_right := by decide +kernel

private def box27758_13_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_13_gram128_left.bind (run row27758Orientation.signs 13 0x61a5a18282a1a281a261826186412180a1656594619481939541))).map Grid.toRows)
private def box27758_13_gram129_run0 : Option (Grid 12) := box27758_13_gram129_run0Rows.map Grid.ofRows
private theorem box27758_13_gram129_run0_eq : (box27758_13_gram128_left.bind (run row27758Orientation.signs 13 0x61a5a18282a1a281a261826186412180a1656594619481939541)) = box27758_13_gram129_run0 := by decide +kernel

private theorem box27758_13_gram129_run : box27758_13_gram128_left.bind (run row27758Orientation.signs 13 0x61a5a18282a1a281a261826186412180a1656594619481939541) = box27758_13_gram129_run0 :=
  box27758_13_gram129_run0_eq

def box27758_13_gram129 : Tree 12 := .close 13 0x61a5a18282a1a281a261826186412180a1656594619481939541
private theorem box27758_13_gram129_checked : box27758_13_gram129.checkToFrom row27758Orientation.signs (fun _ => false) box27758_13_gram128_left = true :=
  Tree.checkToFrom_close_eq box27758_13_gram129_run (by decide +kernel)

private def box27758_13_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_13_gram128_right.bind (run row27758Orientation.signs 27 0x615465a3a38282a1a281a861a361a261826132618641a3212180a3b8b398a186a165659463946194b98481938093439195419031b480))).map Grid.toRows)
private def box27758_13_gram130_run0 : Option (Grid 12) := box27758_13_gram130_run0Rows.map Grid.ofRows
private theorem box27758_13_gram130_run0_eq : (box27758_13_gram128_right.bind (run row27758Orientation.signs 27 0x615465a3a38282a1a281a861a361a261826132618641a3212180a3b8b398a186a165659463946194b98481938093439195419031b480)) = box27758_13_gram130_run0 := by decide +kernel

private theorem box27758_13_gram130_run : box27758_13_gram128_right.bind (run row27758Orientation.signs 27 0x615465a3a38282a1a281a861a361a261826132618641a3212180a3b8b398a186a165659463946194b98481938093439195419031b480) = box27758_13_gram130_run0 :=
  box27758_13_gram130_run0_eq

def box27758_13_gram130 : Tree 12 := .close 27 0x615465a3a38282a1a281a861a361a261826132618641a3212180a3b8b398a186a165659463946194b98481938093439195419031b480
private theorem box27758_13_gram130_checked : box27758_13_gram130.checkToFrom row27758Orientation.signs (fun _ => false) box27758_13_gram128_right = true :=
  Tree.checkToFrom_close_eq box27758_13_gram130_run (by decide +kernel)

def box27758_13_gram128 : Tree 12 := .split 21 0x3210b0727081a26182613261874121807164a8618261a82176212180a165a261826186416541a1656194 1 9 (180310194733137) box27758_13_gram129 box27758_13_gram130
private theorem box27758_13_gram128_checked : box27758_13_gram128.checkToFrom row27758Orientation.signs (fun _ => false) box27758_13_gram127_left = true :=
  Tree.checkToFrom_split_eq box27758_13_gram128_run box27758_13_gram128_left_eq box27758_13_gram128_right_eq box27758_13_gram129_checked box27758_13_gram130_checked

private def box27758_13_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_13_gram127_right.bind (run row27758Orientation.signs 32 0x9084805490535081845185bab563b671a861a821b698b1a5a1656184b563b67186416541b398a186b1a5a165659463946194b984618465748641a8217621b4802180))).map Grid.toRows)
private def box27758_13_gram131_run0 : Option (Grid 12) := box27758_13_gram131_run0Rows.map Grid.ofRows
private theorem box27758_13_gram131_run0_eq : (box27758_13_gram127_right.bind (run row27758Orientation.signs 32 0x9084805490535081845185bab563b671a861a821b698b1a5a1656184b563b67186416541b398a186b1a5a165659463946194b984618465748641a8217621b4802180)) = box27758_13_gram131_run0 := by decide +kernel

private def box27758_13_gram131_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_13_gram131_run0.bind (run row27758Orientation.signs 1 0x9084))).map Grid.toRows)
private def box27758_13_gram131_run32 : Option (Grid 12) := box27758_13_gram131_run32Rows.map Grid.ofRows
private theorem box27758_13_gram131_run32_eq : (box27758_13_gram131_run0.bind (run row27758Orientation.signs 1 0x9084)) = box27758_13_gram131_run32 := by decide +kernel

private theorem box27758_13_gram131_run : box27758_13_gram127_right.bind (run row27758Orientation.signs 33 0x9084805490535081845185bab563b671a861a821b698b1a5a1656184b563b67186416541b398a186b1a5a165659463946194b984618465748641a8217621b4802180) = box27758_13_gram131_run32 :=
  run_from_eq row27758Orientation.signs 32 1 0x9084805490535081845185bab563b671a861a821b698b1a5a1656184b563b67186416541b398a186b1a5a165659463946194b984618465748641a8217621b4802180 box27758_13_gram131_run0_eq (box27758_13_gram131_run32_eq)

def box27758_13_gram131 : Tree 12 := .close 33 0x9084805490535081845185bab563b671a861a821b698b1a5a1656184b563b67186416541b398a186b1a5a165659463946194b984618465748641a8217621b4802180
private theorem box27758_13_gram131_checked : box27758_13_gram131.checkToFrom row27758Orientation.signs (fun _ => false) box27758_13_gram127_right = true :=
  Tree.checkToFrom_close_eq box27758_13_gram131_run (by decide +kernel)

def box27758_13_gram127 : Tree 12 := .split 34 0x7584b083a261826153412180b398a165b9848261854121808264438142815041849042608640b07270814081826187418641803184906594619460948193439195419031 4 6 (-109242110007977) box27758_13_gram128 box27758_13_gram131
private theorem box27758_13_gram127_checked : box27758_13_gram127.checkToFrom row27758Orientation.signs (fun _ => false) box27758_13_gram126_left = true :=
  Tree.checkToFrom_split_eq box27758_13_gram127_run box27758_13_gram127_left_eq box27758_13_gram127_right_eq box27758_13_gram128_checked box27758_13_gram131_checked

private def box27758_13_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_13_gram126_right.bind (run row27758Orientation.signs 32 0x845185bab593b980b398b083b082a8618231a821b98021803210b398b984b083b082a26182618231b48021803210b398b287a165b9846593b0828761826153417621b480218086406184b083b0828261849021808640b3986094b984618460848264438142814081826186418031849042602160659461946094608481938093439195419031))).map Grid.toRows)
private def box27758_13_gram132_run0 : Option (Grid 12) := box27758_13_gram132_run0Rows.map Grid.ofRows
private theorem box27758_13_gram132_run0_eq : (box27758_13_gram126_right.bind (run row27758Orientation.signs 32 0x845185bab593b980b398b083b082a8618231a821b98021803210b398b984b083b082a26182618231b48021803210b398b287a165b9846593b0828761826153417621b480218086406184b083b0828261849021808640b3986094b984618460848264438142814081826186418031849042602160659461946094608481938093439195419031)) = box27758_13_gram132_run0 := by decide +kernel

private def box27758_13_gram132_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_13_gram132_run0.bind (run row27758Orientation.signs 32 0x845185bab593b980b398b083b082a8618231a821b98021803210b398b984b083b082a26182618231b48021803210b398b287a165b9846593b0828761826153417621b4802180))).map Grid.toRows)
private def box27758_13_gram132_run32 : Option (Grid 12) := box27758_13_gram132_run32Rows.map Grid.ofRows
private theorem box27758_13_gram132_run32_eq : (box27758_13_gram132_run0.bind (run row27758Orientation.signs 32 0x845185bab593b980b398b083b082a8618231a821b98021803210b398b984b083b082a26182618231b48021803210b398b287a165b9846593b0828761826153417621b4802180)) = box27758_13_gram132_run32 := by decide +kernel

private def box27758_13_gram132_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_13_gram132_run32.bind (run row27758Orientation.signs 3 0x845185bab593))).map Grid.toRows)
private def box27758_13_gram132_run64 : Option (Grid 12) := box27758_13_gram132_run64Rows.map Grid.ofRows
private theorem box27758_13_gram132_run64_eq : (box27758_13_gram132_run32.bind (run row27758Orientation.signs 3 0x845185bab593)) = box27758_13_gram132_run64 := by decide +kernel

private theorem box27758_13_gram132_run : box27758_13_gram126_right.bind (run row27758Orientation.signs 67 0x845185bab593b980b398b083b082a8618231a821b98021803210b398b984b083b082a26182618231b48021803210b398b287a165b9846593b0828761826153417621b480218086406184b083b0828261849021808640b3986094b984618460848264438142814081826186418031849042602160659461946094608481938093439195419031) = box27758_13_gram132_run64 :=
  run_from_eq row27758Orientation.signs 32 35 0x845185bab593b980b398b083b082a8618231a821b98021803210b398b984b083b082a26182618231b48021803210b398b287a165b9846593b0828761826153417621b480218086406184b083b0828261849021808640b3986094b984618460848264438142814081826186418031849042602160659461946094608481938093439195419031 box27758_13_gram132_run0_eq (run_from_eq row27758Orientation.signs 32 3 0x845185bab593b980b398b083b082a8618231a821b98021803210b398b984b083b082a26182618231b48021803210b398b287a165b9846593b0828761826153417621b4802180 box27758_13_gram132_run32_eq (box27758_13_gram132_run64_eq))

def box27758_13_gram132 : Tree 12 := .close 67 0x845185bab593b980b398b083b082a8618231a821b98021803210b398b984b083b082a26182618231b48021803210b398b287a165b9846593b0828761826153417621b480218086406184b083b0828261849021808640b3986094b984618460848264438142814081826186418031849042602160659461946094608481938093439195419031
private theorem box27758_13_gram132_checked : box27758_13_gram132.checkToFrom row27758Orientation.signs (fun _ => false) box27758_13_gram126_right = true :=
  Tree.checkToFrom_close_eq box27758_13_gram132_run (by decide +kernel)

def box27758_13_gram126 : Tree 12 := .split 0 0x0 1 9 (189860125100616) box27758_13_gram127 box27758_13_gram132
private theorem box27758_13_gram126_checked : box27758_13_gram126.checkToFrom row27758Orientation.signs (fun _ => false) box27758_13_gram125_left = true :=
  Tree.checkToFrom_split_eq box27758_13_gram126_run box27758_13_gram126_left_eq box27758_13_gram126_right_eq box27758_13_gram127_checked box27758_13_gram132_checked

private def box27758_13_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_13_gram125_right.bind (run row27758Orientation.signs 8 0x53414396639461844361864143966194))).map Grid.toRows)
private def box27758_13_gram133_run0 : Option (Grid 12) := box27758_13_gram133_run0Rows.map Grid.ofRows
private theorem box27758_13_gram133_run0_eq : (box27758_13_gram125_right.bind (run row27758Orientation.signs 8 0x53414396639461844361864143966194)) = box27758_13_gram133_run0 := by decide +kernel

private theorem box27758_13_gram133_run : box27758_13_gram125_right.bind (run row27758Orientation.signs 8 0x53414396639461844361864143966194) = box27758_13_gram133_run0 :=
  box27758_13_gram133_run0_eq

private def box27758_13_gram133_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_13_gram133_run0 0 0 1 9 (189860125100616) false).map Grid.toRows)
private def box27758_13_gram133_left : Option (Grid 12) := box27758_13_gram133_leftRows.map Grid.ofRows
private theorem box27758_13_gram133_left_eq : splitChild? row27758Orientation.signs box27758_13_gram133_run0 0 0 1 9 (189860125100616) false = box27758_13_gram133_left := by decide +kernel

private def box27758_13_gram133_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_13_gram133_run0 0 0 1 9 (189860125100616) true).map Grid.toRows)
private def box27758_13_gram133_right : Option (Grid 12) := box27758_13_gram133_rightRows.map Grid.ofRows
private theorem box27758_13_gram133_right_eq : splitChild? row27758Orientation.signs box27758_13_gram133_run0 0 0 1 9 (189860125100616) true = box27758_13_gram133_right := by decide +kernel

private def box27758_13_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_13_gram133_left.bind (run row27758Orientation.signs 30 0x61a5a18282a1a281a861a2618261a8212180a16561846593a2618261864165415341803184902160a165639460946184608465938193439195419031))).map Grid.toRows)
private def box27758_13_gram134_run0 : Option (Grid 12) := box27758_13_gram134_run0Rows.map Grid.ofRows
private theorem box27758_13_gram134_run0_eq : (box27758_13_gram133_left.bind (run row27758Orientation.signs 30 0x61a5a18282a1a281a861a2618261a8212180a16561846593a2618261864165415341803184902160a165639460946184608465938193439195419031)) = box27758_13_gram134_run0 := by decide +kernel

private theorem box27758_13_gram134_run : box27758_13_gram133_left.bind (run row27758Orientation.signs 30 0x61a5a18282a1a281a861a2618261a8212180a16561846593a2618261864165415341803184902160a165639460946184608465938193439195419031) = box27758_13_gram134_run0 :=
  box27758_13_gram134_run0_eq

def box27758_13_gram134 : Tree 12 := .close 30 0x61a5a18282a1a281a861a2618261a8212180a16561846593a2618261864165415341803184902160a165639460946184608465938193439195419031
private theorem box27758_13_gram134_checked : box27758_13_gram134.checkToFrom row27758Orientation.signs (fun _ => false) box27758_13_gram133_left = true :=
  Tree.checkToFrom_close_eq box27758_13_gram134_run (by decide +kernel)

private def box27758_13_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_13_gram133_right.bind (run row27758Orientation.signs 31 0x8493845385a282a1a281a8614361a26182615261a84186416541534121604396a465a1656594639461946094618460846593819380938691439195419031))).map Grid.toRows)
private def box27758_13_gram135_run0 : Option (Grid 12) := box27758_13_gram135_run0Rows.map Grid.ofRows
private theorem box27758_13_gram135_run0_eq : (box27758_13_gram133_right.bind (run row27758Orientation.signs 31 0x8493845385a282a1a281a8614361a26182615261a84186416541534121604396a465a1656594639461946094618460846593819380938691439195419031)) = box27758_13_gram135_run0 := by decide +kernel

private theorem box27758_13_gram135_run : box27758_13_gram133_right.bind (run row27758Orientation.signs 31 0x8493845385a282a1a281a8614361a26182615261a84186416541534121604396a465a1656594639461946094618460846593819380938691439195419031) = box27758_13_gram135_run0 :=
  box27758_13_gram135_run0_eq

def box27758_13_gram135 : Tree 12 := .close 31 0x8493845385a282a1a281a8614361a26182615261a84186416541534121604396a465a1656594639461946094618460846593819380938691439195419031
private theorem box27758_13_gram135_checked : box27758_13_gram135.checkToFrom row27758Orientation.signs (fun _ => false) box27758_13_gram133_right = true :=
  Tree.checkToFrom_close_eq box27758_13_gram135_run (by decide +kernel)

def box27758_13_gram133 : Tree 12 := .split 8 0x53414396639461844361864143966194 1 9 (189860125100616) box27758_13_gram134 box27758_13_gram135
private theorem box27758_13_gram133_checked : box27758_13_gram133.checkToFrom row27758Orientation.signs (fun _ => false) box27758_13_gram125_right = true :=
  Tree.checkToFrom_split_eq box27758_13_gram133_run box27758_13_gram133_left_eq box27758_13_gram133_right_eq box27758_13_gram134_checked box27758_13_gram135_checked

def box27758_13_gram125 : Tree 12 := .split 8 0x40818490408182718031819380919031 4 6 (-98162346027133) box27758_13_gram126 box27758_13_gram133
private theorem box27758_13_gram125_checked : box27758_13_gram125.checkToFrom row27758Orientation.signs (fun _ => false) box27758_13_gram103_right = true :=
  Tree.checkToFrom_split_eq box27758_13_gram125_run box27758_13_gram125_left_eq box27758_13_gram125_right_eq box27758_13_gram126_checked box27758_13_gram133_checked

def box27758_13_gram103 : Tree 12 := .split 0 0x0 1 9 (170760264365659) box27758_13_gram104 box27758_13_gram125
theorem box27758_13_gram103_checked : box27758_13_gram103.checkToFrom row27758Orientation.signs (fun _ => false) box27758_13_gram102_left = true :=
  Tree.checkToFrom_split_eq box27758_13_gram103_run box27758_13_gram103_left_eq box27758_13_gram103_right_eq box27758_13_gram104_checked box27758_13_gram125_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
