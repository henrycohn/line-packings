module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27758Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27758Box14.Bounds

/-! # Gram checks for row 27758 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27758_14_gram104_run : box27758_14_gram103_left.bind (run row27758Orientation.signs 0 0x0) = box27758_14_gram103_left :=
  run_from_zero row27758Orientation.signs 0 box27758_14_gram103_left

private def box27758_14_gram104_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_14_gram103_left 0 0 4 6 (-98946982422611) false).map Grid.toRows)
private def box27758_14_gram104_left : Option (Grid 12) := box27758_14_gram104_leftRows.map Grid.ofRows
private theorem box27758_14_gram104_left_eq : splitChild? row27758Orientation.signs box27758_14_gram103_left 0 0 4 6 (-98946982422611) false = box27758_14_gram104_left := by decide +kernel

private def box27758_14_gram104_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_14_gram103_left 0 0 4 6 (-98946982422611) true).map Grid.toRows)
private def box27758_14_gram104_right : Option (Grid 12) := box27758_14_gram104_rightRows.map Grid.ofRows
private theorem box27758_14_gram104_right_eq : splitChild? row27758Orientation.signs box27758_14_gram103_left 0 0 4 6 (-98946982422611) true = box27758_14_gram104_right := by decide +kernel

private theorem box27758_14_gram105_run : box27758_14_gram104_left.bind (run row27758Orientation.signs 0 0x0) = box27758_14_gram104_left :=
  run_from_zero row27758Orientation.signs 0 box27758_14_gram104_left

private def box27758_14_gram105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_14_gram104_left 0 0 1 9 (152233888484568) false).map Grid.toRows)
private def box27758_14_gram105_left : Option (Grid 12) := box27758_14_gram105_leftRows.map Grid.ofRows
private theorem box27758_14_gram105_left_eq : splitChild? row27758Orientation.signs box27758_14_gram104_left 0 0 1 9 (152233888484568) false = box27758_14_gram105_left := by decide +kernel

private def box27758_14_gram105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_14_gram104_left 0 0 1 9 (152233888484568) true).map Grid.toRows)
private def box27758_14_gram105_right : Option (Grid 12) := box27758_14_gram105_rightRows.map Grid.ofRows
private theorem box27758_14_gram105_right_eq : splitChild? row27758Orientation.signs box27758_14_gram104_left 0 0 1 9 (152233888484568) true = box27758_14_gram105_right := by decide +kernel

private def box27758_14_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_14_gram105_left.bind (run row27758Orientation.signs 9 0x708187418031403182308193804343919031))).map Grid.toRows)
private def box27758_14_gram106_run0 : Option (Grid 12) := box27758_14_gram106_run0Rows.map Grid.ofRows
private theorem box27758_14_gram106_run0_eq : (box27758_14_gram105_left.bind (run row27758Orientation.signs 9 0x708187418031403182308193804343919031)) = box27758_14_gram106_run0 := by decide +kernel

private theorem box27758_14_gram106_run : box27758_14_gram105_left.bind (run row27758Orientation.signs 9 0x708187418031403182308193804343919031) = box27758_14_gram106_run0 :=
  box27758_14_gram106_run0_eq

private def box27758_14_gram106_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_14_gram106_run0 0 0 4 6 (-109985226354601) false).map Grid.toRows)
private def box27758_14_gram106_left : Option (Grid 12) := box27758_14_gram106_leftRows.map Grid.ofRows
private theorem box27758_14_gram106_left_eq : splitChild? row27758Orientation.signs box27758_14_gram106_run0 0 0 4 6 (-109985226354601) false = box27758_14_gram106_left := by decide +kernel

private def box27758_14_gram106_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_14_gram106_run0 0 0 4 6 (-109985226354601) true).map Grid.toRows)
private def box27758_14_gram106_right : Option (Grid 12) := box27758_14_gram106_rightRows.map Grid.ofRows
private theorem box27758_14_gram106_right_eq : splitChild? row27758Orientation.signs box27758_14_gram106_run0 0 0 4 6 (-109985226354601) true = box27758_14_gram106_right := by decide +kernel

private def box27758_14_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_14_gram106_left.bind (run row27758Orientation.signs 6 0x976476207062764161946094))).map Grid.toRows)
private def box27758_14_gram107_run0 : Option (Grid 12) := box27758_14_gram107_run0Rows.map Grid.ofRows
private theorem box27758_14_gram107_run0_eq : (box27758_14_gram106_left.bind (run row27758Orientation.signs 6 0x976476207062764161946094)) = box27758_14_gram107_run0 := by decide +kernel

private theorem box27758_14_gram107_run : box27758_14_gram106_left.bind (run row27758Orientation.signs 6 0x976476207062764161946094) = box27758_14_gram107_run0 :=
  box27758_14_gram107_run0_eq

private def box27758_14_gram107_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_14_gram107_run0 0 0 1 9 (142717966274912) false).map Grid.toRows)
private def box27758_14_gram107_left : Option (Grid 12) := box27758_14_gram107_leftRows.map Grid.ofRows
private theorem box27758_14_gram107_left_eq : splitChild? row27758Orientation.signs box27758_14_gram107_run0 0 0 1 9 (142717966274912) false = box27758_14_gram107_left := by decide +kernel

private def box27758_14_gram107_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_14_gram107_run0 0 0 1 9 (142717966274912) true).map Grid.toRows)
private def box27758_14_gram107_right : Option (Grid 12) := box27758_14_gram107_rightRows.map Grid.ofRows
private theorem box27758_14_gram107_right_eq : splitChild? row27758Orientation.signs box27758_14_gram107_run0 0 0 1 9 (142717966274912) true = box27758_14_gram107_right := by decide +kernel

private def box27758_14_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_14_gram107_left.bind (run row27758Orientation.signs 32 0xa176a785a765a165719465746174a754a45187417621217021607530713097107310a8957364a16470546072706276418541534140317620619460948493819375914391709150919031))).map Grid.toRows)
private def box27758_14_gram108_run0 : Option (Grid 12) := box27758_14_gram108_run0Rows.map Grid.ofRows
private theorem box27758_14_gram108_run0_eq : (box27758_14_gram107_left.bind (run row27758Orientation.signs 32 0xa176a785a765a165719465746174a754a45187417621217021607530713097107310a8957364a16470546072706276418541534140317620619460948493819375914391709150919031)) = box27758_14_gram108_run0 := by decide +kernel

private def box27758_14_gram108_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_14_gram108_run0.bind (run row27758Orientation.signs 5 0xa176a785a765a1657194))).map Grid.toRows)
private def box27758_14_gram108_run32 : Option (Grid 12) := box27758_14_gram108_run32Rows.map Grid.ofRows
private theorem box27758_14_gram108_run32_eq : (box27758_14_gram108_run0.bind (run row27758Orientation.signs 5 0xa176a785a765a1657194)) = box27758_14_gram108_run32 := by decide +kernel

private theorem box27758_14_gram108_run : box27758_14_gram107_left.bind (run row27758Orientation.signs 37 0xa176a785a765a165719465746174a754a45187417621217021607530713097107310a8957364a16470546072706276418541534140317620619460948493819375914391709150919031) = box27758_14_gram108_run32 :=
  run_from_eq row27758Orientation.signs 32 5 0xa176a785a765a165719465746174a754a45187417621217021607530713097107310a8957364a16470546072706276418541534140317620619460948493819375914391709150919031 box27758_14_gram108_run0_eq (box27758_14_gram108_run32_eq)

def box27758_14_gram108 : Tree 12 := .close 37 0xa176a785a765a165719465746174a754a45187417621217021607530713097107310a8957364a16470546072706276418541534140317620619460948493819375914391709150919031
private theorem box27758_14_gram108_checked : box27758_14_gram108.checkToFrom row27758Orientation.signs (fun _ => false) box27758_14_gram107_left = true :=
  Tree.checkToFrom_close_eq box27758_14_gram108_run (by decide +kernel)

private def box27758_14_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_14_gram107_right.bind (run row27758Orientation.signs 32 0x85bab574a861a84185418490b4807540a164b073b0727062869184917081a461764180314031b398a1657594659461946094b9847364849381934391509195419031))).map Grid.toRows)
private def box27758_14_gram109_run0 : Option (Grid 12) := box27758_14_gram109_run0Rows.map Grid.ofRows
private theorem box27758_14_gram109_run0_eq : (box27758_14_gram107_right.bind (run row27758Orientation.signs 32 0x85bab574a861a84185418490b4807540a164b073b0727062869184917081a461764180314031b398a1657594659461946094b9847364849381934391509195419031)) = box27758_14_gram109_run0 := by decide +kernel

private def box27758_14_gram109_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_14_gram109_run0.bind (run row27758Orientation.signs 1 0x85ba))).map Grid.toRows)
private def box27758_14_gram109_run32 : Option (Grid 12) := box27758_14_gram109_run32Rows.map Grid.ofRows
private theorem box27758_14_gram109_run32_eq : (box27758_14_gram109_run0.bind (run row27758Orientation.signs 1 0x85ba)) = box27758_14_gram109_run32 := by decide +kernel

private theorem box27758_14_gram109_run : box27758_14_gram107_right.bind (run row27758Orientation.signs 33 0x85bab574a861a84185418490b4807540a164b073b0727062869184917081a461764180314031b398a1657594659461946094b9847364849381934391509195419031) = box27758_14_gram109_run32 :=
  run_from_eq row27758Orientation.signs 32 1 0x85bab574a861a84185418490b4807540a164b073b0727062869184917081a461764180314031b398a1657594659461946094b9847364849381934391509195419031 box27758_14_gram109_run0_eq (box27758_14_gram109_run32_eq)

def box27758_14_gram109 : Tree 12 := .close 33 0x85bab574a861a84185418490b4807540a164b073b0727062869184917081a461764180314031b398a1657594659461946094b9847364849381934391509195419031
private theorem box27758_14_gram109_checked : box27758_14_gram109.checkToFrom row27758Orientation.signs (fun _ => false) box27758_14_gram107_right = true :=
  Tree.checkToFrom_close_eq box27758_14_gram109_run (by decide +kernel)

def box27758_14_gram107 : Tree 12 := .split 6 0x976476207062764161946094 1 9 (142717966274912) box27758_14_gram108 box27758_14_gram109
private theorem box27758_14_gram107_checked : box27758_14_gram107.checkToFrom row27758Orientation.signs (fun _ => false) box27758_14_gram106_left = true :=
  Tree.checkToFrom_split_eq box27758_14_gram107_run box27758_14_gram107_left_eq box27758_14_gram107_right_eq box27758_14_gram108_checked box27758_14_gram109_checked

private theorem box27758_14_gram110_run : box27758_14_gram106_right.bind (run row27758Orientation.signs 0 0x0) = box27758_14_gram106_right :=
  run_from_zero row27758Orientation.signs 0 box27758_14_gram106_right

private def box27758_14_gram110_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_14_gram106_right 0 0 1 9 (142717966274912) false).map Grid.toRows)
private def box27758_14_gram110_left : Option (Grid 12) := box27758_14_gram110_leftRows.map Grid.ofRows
private theorem box27758_14_gram110_left_eq : splitChild? row27758Orientation.signs box27758_14_gram106_right 0 0 1 9 (142717966274912) false = box27758_14_gram110_left := by decide +kernel

private def box27758_14_gram110_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_14_gram106_right 0 0 1 9 (142717966274912) true).map Grid.toRows)
private def box27758_14_gram110_right : Option (Grid 12) := box27758_14_gram110_rightRows.map Grid.ofRows
private theorem box27758_14_gram110_right_eq : splitChild? row27758Orientation.signs box27758_14_gram106_right 0 0 1 9 (142717966274912) true = box27758_14_gram110_right := by decide +kernel

private def box27758_14_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_14_gram110_left.bind (run row27758Orientation.signs 32 0x85bab584a841b480b0a5a085a184a154a45085baa861a061a841a154a450a085a061a841a450a1656574b072a461a0617620a165759465749764a064705470627621216076206094b5847584a1648593869180917641854165415341803140316194849381934391509195419031))).map Grid.toRows)
private def box27758_14_gram111_run0 : Option (Grid 12) := box27758_14_gram111_run0Rows.map Grid.ofRows
private theorem box27758_14_gram111_run0_eq : (box27758_14_gram110_left.bind (run row27758Orientation.signs 32 0x85bab584a841b480b0a5a085a184a154a45085baa861a061a841a154a450a085a061a841a450a1656574b072a461a0617620a165759465749764a064705470627621216076206094b5847584a1648593869180917641854165415341803140316194849381934391509195419031)) = box27758_14_gram111_run0 := by decide +kernel

private def box27758_14_gram111_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_14_gram111_run0.bind (run row27758Orientation.signs 23 0x85bab584a841b480b0a5a085a184a154a45085baa861a061a841a154a450a085a061a841a450a1656574b072a461))).map Grid.toRows)
private def box27758_14_gram111_run32 : Option (Grid 12) := box27758_14_gram111_run32Rows.map Grid.ofRows
private theorem box27758_14_gram111_run32_eq : (box27758_14_gram111_run0.bind (run row27758Orientation.signs 23 0x85bab584a841b480b0a5a085a184a154a45085baa861a061a841a154a450a085a061a841a450a1656574b072a461)) = box27758_14_gram111_run32 := by decide +kernel

private theorem box27758_14_gram111_run : box27758_14_gram110_left.bind (run row27758Orientation.signs 55 0x85bab584a841b480b0a5a085a184a154a45085baa861a061a841a154a450a085a061a841a450a1656574b072a461a0617620a165759465749764a064705470627621216076206094b5847584a1648593869180917641854165415341803140316194849381934391509195419031) = box27758_14_gram111_run32 :=
  run_from_eq row27758Orientation.signs 32 23 0x85bab584a841b480b0a5a085a184a154a45085baa861a061a841a154a450a085a061a841a450a1656574b072a461a0617620a165759465749764a064705470627621216076206094b5847584a1648593869180917641854165415341803140316194849381934391509195419031 box27758_14_gram111_run0_eq (box27758_14_gram111_run32_eq)

def box27758_14_gram111 : Tree 12 := .close 55 0x85bab584a841b480b0a5a085a184a154a45085baa861a061a841a154a450a085a061a841a450a1656574b072a461a0617620a165759465749764a064705470627621216076206094b5847584a1648593869180917641854165415341803140316194849381934391509195419031
private theorem box27758_14_gram111_checked : box27758_14_gram111.checkToFrom row27758Orientation.signs (fun _ => false) box27758_14_gram110_left = true :=
  Tree.checkToFrom_close_eq box27758_14_gram111_run (by decide +kernel)

private def box27758_14_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_14_gram110_right.bind (run row27758Orientation.signs 32 0x85bab574a86186418541a8218490b48075949764b083b072708140818271a261762184902180b398a1657194b98497648261864165418031403176212160762061947094609484938193439195419031))).map Grid.toRows)
private def box27758_14_gram112_run0 : Option (Grid 12) := box27758_14_gram112_run0Rows.map Grid.ofRows
private theorem box27758_14_gram112_run0_eq : (box27758_14_gram110_right.bind (run row27758Orientation.signs 32 0x85bab574a86186418541a8218490b48075949764b083b072708140818271a261762184902180b398a1657194b98497648261864165418031403176212160762061947094609484938193439195419031)) = box27758_14_gram112_run0 := by decide +kernel

private def box27758_14_gram112_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_14_gram112_run0.bind (run row27758Orientation.signs 8 0x85bab574a86186418541a8218490b480))).map Grid.toRows)
private def box27758_14_gram112_run32 : Option (Grid 12) := box27758_14_gram112_run32Rows.map Grid.ofRows
private theorem box27758_14_gram112_run32_eq : (box27758_14_gram112_run0.bind (run row27758Orientation.signs 8 0x85bab574a86186418541a8218490b480)) = box27758_14_gram112_run32 := by decide +kernel

private theorem box27758_14_gram112_run : box27758_14_gram110_right.bind (run row27758Orientation.signs 40 0x85bab574a86186418541a8218490b48075949764b083b072708140818271a261762184902180b398a1657194b98497648261864165418031403176212160762061947094609484938193439195419031) = box27758_14_gram112_run32 :=
  run_from_eq row27758Orientation.signs 32 8 0x85bab574a86186418541a8218490b48075949764b083b072708140818271a261762184902180b398a1657194b98497648261864165418031403176212160762061947094609484938193439195419031 box27758_14_gram112_run0_eq (box27758_14_gram112_run32_eq)

def box27758_14_gram112 : Tree 12 := .close 40 0x85bab574a86186418541a8218490b48075949764b083b072708140818271a261762184902180b398a1657194b98497648261864165418031403176212160762061947094609484938193439195419031
private theorem box27758_14_gram112_checked : box27758_14_gram112.checkToFrom row27758Orientation.signs (fun _ => false) box27758_14_gram110_right = true :=
  Tree.checkToFrom_close_eq box27758_14_gram112_run (by decide +kernel)

def box27758_14_gram110 : Tree 12 := .split 0 0x0 1 9 (142717966274912) box27758_14_gram111 box27758_14_gram112
private theorem box27758_14_gram110_checked : box27758_14_gram110.checkToFrom row27758Orientation.signs (fun _ => false) box27758_14_gram106_right = true :=
  Tree.checkToFrom_split_eq box27758_14_gram110_run box27758_14_gram110_left_eq box27758_14_gram110_right_eq box27758_14_gram111_checked box27758_14_gram112_checked

def box27758_14_gram106 : Tree 12 := .split 9 0x708187418031403182308193804343919031 4 6 (-109985226354601) box27758_14_gram107 box27758_14_gram110
private theorem box27758_14_gram106_checked : box27758_14_gram106.checkToFrom row27758Orientation.signs (fun _ => false) box27758_14_gram105_left = true :=
  Tree.checkToFrom_split_eq box27758_14_gram106_run box27758_14_gram106_left_eq box27758_14_gram106_right_eq box27758_14_gram107_checked box27758_14_gram110_checked

private def box27758_14_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_14_gram105_right.bind (run row27758Orientation.signs 26 0xb0834281854150418490b3984081849021606094b98440818490408184908230b072708140818741803161948193809195419031))).map Grid.toRows)
private def box27758_14_gram113_run0 : Option (Grid 12) := box27758_14_gram113_run0Rows.map Grid.ofRows
private theorem box27758_14_gram113_run0_eq : (box27758_14_gram105_right.bind (run row27758Orientation.signs 26 0xb0834281854150418490b3984081849021606094b98440818490408184908230b072708140818741803161948193809195419031)) = box27758_14_gram113_run0 := by decide +kernel

private theorem box27758_14_gram113_run : box27758_14_gram105_right.bind (run row27758Orientation.signs 26 0xb0834281854150418490b3984081849021606094b98440818490408184908230b072708140818741803161948193809195419031) = box27758_14_gram113_run0 :=
  box27758_14_gram113_run0_eq

private def box27758_14_gram113_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_14_gram113_run0 0 0 4 6 (-109985226354601) false).map Grid.toRows)
private def box27758_14_gram113_left : Option (Grid 12) := box27758_14_gram113_leftRows.map Grid.ofRows
private theorem box27758_14_gram113_left_eq : splitChild? row27758Orientation.signs box27758_14_gram113_run0 0 0 4 6 (-109985226354601) false = box27758_14_gram113_left := by decide +kernel

private def box27758_14_gram113_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_14_gram113_run0 0 0 4 6 (-109985226354601) true).map Grid.toRows)
private def box27758_14_gram113_right : Option (Grid 12) := box27758_14_gram113_rightRows.map Grid.ofRows
private theorem box27758_14_gram113_right_eq : splitChild? row27758Orientation.signs box27758_14_gram113_run0 0 0 4 6 (-109985226354601) true = box27758_14_gram113_right := by decide +kernel

private def box27758_14_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_14_gram113_left.bind (run row27758Orientation.signs 32 0x85bab574a861b480a165759465749764b083b07276212180b3987594b984976471647054508182617621b480218085bab485b584b0727081a86182618741a821b480218085baa16565747164b083b072708182618741a82176212180b3987594b984b584976471648271a26182617621b4802180a165b0838261864165412180b3986194b9848264b48042608640))).map Grid.toRows)
private def box27758_14_gram114_run0 : Option (Grid 12) := box27758_14_gram114_run0Rows.map Grid.ofRows
private theorem box27758_14_gram114_run0_eq : (box27758_14_gram113_left.bind (run row27758Orientation.signs 32 0x85bab574a861b480a165759465749764b083b07276212180b3987594b984976471647054508182617621b480218085bab485b584b0727081a86182618741a821b480218085baa16565747164b083b072708182618741a82176212180b3987594b984b584976471648271a26182617621b4802180a165b0838261864165412180b3986194b9848264b48042608640)) = box27758_14_gram114_run0 := by decide +kernel

private def box27758_14_gram114_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_14_gram114_run0.bind (run row27758Orientation.signs 32 0x85bab574a861b480a165759465749764b083b07276212180b3987594b984976471647054508182617621b480218085bab485b584b0727081a86182618741a821b480218085baa16565747164b083))).map Grid.toRows)
private def box27758_14_gram114_run32 : Option (Grid 12) := box27758_14_gram114_run32Rows.map Grid.ofRows
private theorem box27758_14_gram114_run32_eq : (box27758_14_gram114_run0.bind (run row27758Orientation.signs 32 0x85bab574a861b480a165759465749764b083b07276212180b3987594b984976471647054508182617621b480218085bab485b584b0727081a86182618741a821b480218085baa16565747164b083)) = box27758_14_gram114_run32 := by decide +kernel

private def box27758_14_gram114_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_14_gram114_run32.bind (run row27758Orientation.signs 7 0x85bab574a861b480a16575946574))).map Grid.toRows)
private def box27758_14_gram114_run64 : Option (Grid 12) := box27758_14_gram114_run64Rows.map Grid.ofRows
private theorem box27758_14_gram114_run64_eq : (box27758_14_gram114_run32.bind (run row27758Orientation.signs 7 0x85bab574a861b480a16575946574)) = box27758_14_gram114_run64 := by decide +kernel

private theorem box27758_14_gram114_run : box27758_14_gram113_left.bind (run row27758Orientation.signs 71 0x85bab574a861b480a165759465749764b083b07276212180b3987594b984976471647054508182617621b480218085bab485b584b0727081a86182618741a821b480218085baa16565747164b083b072708182618741a82176212180b3987594b984b584976471648271a26182617621b4802180a165b0838261864165412180b3986194b9848264b48042608640) = box27758_14_gram114_run64 :=
  run_from_eq row27758Orientation.signs 32 39 0x85bab574a861b480a165759465749764b083b07276212180b3987594b984976471647054508182617621b480218085bab485b584b0727081a86182618741a821b480218085baa16565747164b083b072708182618741a82176212180b3987594b984b584976471648271a26182617621b4802180a165b0838261864165412180b3986194b9848264b48042608640 box27758_14_gram114_run0_eq (run_from_eq row27758Orientation.signs 32 7 0x85bab574a861b480a165759465749764b083b07276212180b3987594b984976471647054508182617621b480218085bab485b584b0727081a86182618741a821b480218085baa16565747164b083 box27758_14_gram114_run32_eq (box27758_14_gram114_run64_eq))

def box27758_14_gram114 : Tree 12 := .close 71 0x85bab574a861b480a165759465749764b083b07276212180b3987594b984976471647054508182617621b480218085bab485b584b0727081a86182618741a821b480218085baa16565747164b083b072708182618741a82176212180b3987594b984b584976471648271a26182617621b4802180a165b0838261864165412180b3986194b9848264b48042608640
private theorem box27758_14_gram114_checked : box27758_14_gram114.checkToFrom row27758Orientation.signs (fun _ => false) box27758_14_gram113_left = true :=
  Tree.checkToFrom_close_eq box27758_14_gram114_run (by decide +kernel)

private def box27758_14_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_14_gram113_right.bind (run row27758Orientation.signs 32 0x85bab5848451a841b480a45085baa085a165b584a08450846574a182b072708150818271a861a461a261a0618741b48085baa1657594657497647164b083b0727081a8618741a82176212180b398a1657594b984b584657497647164a26182617621b4802180a16575949764a0648261864165417621218076206194609482618641))).map Grid.toRows)
private def box27758_14_gram115_run0 : Option (Grid 12) := box27758_14_gram115_run0Rows.map Grid.ofRows
private theorem box27758_14_gram115_run0_eq : (box27758_14_gram113_right.bind (run row27758Orientation.signs 32 0x85bab5848451a841b480a45085baa085a165b584a08450846574a182b072708150818271a861a461a261a0618741b48085baa1657594657497647164b083b0727081a8618741a82176212180b398a1657594b984b584657497647164a26182617621b4802180a16575949764a0648261864165417621218076206194609482618641)) = box27758_14_gram115_run0 := by decide +kernel

private def box27758_14_gram115_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_14_gram115_run0.bind (run row27758Orientation.signs 32 0x85bab5848451a841b480a45085baa085a165b584a08450846574a182b072708150818271a861a461a261a0618741b48085baa1657594657497647164b083b0727081))).map Grid.toRows)
private def box27758_14_gram115_run32 : Option (Grid 12) := box27758_14_gram115_run32Rows.map Grid.ofRows
private theorem box27758_14_gram115_run32_eq : (box27758_14_gram115_run0.bind (run row27758Orientation.signs 32 0x85bab5848451a841b480a45085baa085a165b584a08450846574a182b072708150818271a861a461a261a0618741b48085baa1657594657497647164b083b0727081)) = box27758_14_gram115_run32 := by decide +kernel

private def box27758_14_gram115_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_14_gram115_run32.bind (run row27758Orientation.signs 1 0x85ba))).map Grid.toRows)
private def box27758_14_gram115_run64 : Option (Grid 12) := box27758_14_gram115_run64Rows.map Grid.ofRows
private theorem box27758_14_gram115_run64_eq : (box27758_14_gram115_run32.bind (run row27758Orientation.signs 1 0x85ba)) = box27758_14_gram115_run64 := by decide +kernel

private theorem box27758_14_gram115_run : box27758_14_gram113_right.bind (run row27758Orientation.signs 65 0x85bab5848451a841b480a45085baa085a165b584a08450846574a182b072708150818271a861a461a261a0618741b48085baa1657594657497647164b083b0727081a8618741a82176212180b398a1657594b984b584657497647164a26182617621b4802180a16575949764a0648261864165417621218076206194609482618641) = box27758_14_gram115_run64 :=
  run_from_eq row27758Orientation.signs 32 33 0x85bab5848451a841b480a45085baa085a165b584a08450846574a182b072708150818271a861a461a261a0618741b48085baa1657594657497647164b083b0727081a8618741a82176212180b398a1657594b984b584657497647164a26182617621b4802180a16575949764a0648261864165417621218076206194609482618641 box27758_14_gram115_run0_eq (run_from_eq row27758Orientation.signs 32 1 0x85bab5848451a841b480a45085baa085a165b584a08450846574a182b072708150818271a861a461a261a0618741b48085baa1657594657497647164b083b0727081 box27758_14_gram115_run32_eq (box27758_14_gram115_run64_eq))

def box27758_14_gram115 : Tree 12 := .close 65 0x85bab5848451a841b480a45085baa085a165b584a08450846574a182b072708150818271a861a461a261a0618741b48085baa1657594657497647164b083b0727081a8618741a82176212180b398a1657594b984b584657497647164a26182617621b4802180a16575949764a0648261864165417621218076206194609482618641
private theorem box27758_14_gram115_checked : box27758_14_gram115.checkToFrom row27758Orientation.signs (fun _ => false) box27758_14_gram113_right = true :=
  Tree.checkToFrom_close_eq box27758_14_gram115_run (by decide +kernel)

def box27758_14_gram113 : Tree 12 := .split 26 0xb0834281854150418490b3984081849021606094b98440818490408184908230b072708140818741803161948193809195419031 4 6 (-109985226354601) box27758_14_gram114 box27758_14_gram115
private theorem box27758_14_gram113_checked : box27758_14_gram113.checkToFrom row27758Orientation.signs (fun _ => false) box27758_14_gram105_right = true :=
  Tree.checkToFrom_split_eq box27758_14_gram113_run box27758_14_gram113_left_eq box27758_14_gram113_right_eq box27758_14_gram114_checked box27758_14_gram115_checked

def box27758_14_gram105 : Tree 12 := .split 0 0x0 1 9 (152233888484568) box27758_14_gram106 box27758_14_gram113
private theorem box27758_14_gram105_checked : box27758_14_gram105.checkToFrom row27758Orientation.signs (fun _ => false) box27758_14_gram104_left = true :=
  Tree.checkToFrom_split_eq box27758_14_gram105_run box27758_14_gram105_left_eq box27758_14_gram105_right_eq box27758_14_gram106_checked box27758_14_gram113_checked

private theorem box27758_14_gram116_run : box27758_14_gram104_right.bind (run row27758Orientation.signs 0 0x0) = box27758_14_gram104_right :=
  run_from_zero row27758Orientation.signs 0 box27758_14_gram104_right

private def box27758_14_gram116_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_14_gram104_right 0 0 1 9 (152233888484568) false).map Grid.toRows)
private def box27758_14_gram116_left : Option (Grid 12) := box27758_14_gram116_leftRows.map Grid.ofRows
private theorem box27758_14_gram116_left_eq : splitChild? row27758Orientation.signs box27758_14_gram104_right 0 0 1 9 (152233888484568) false = box27758_14_gram116_left := by decide +kernel

private def box27758_14_gram116_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_14_gram104_right 0 0 1 9 (152233888484568) true).map Grid.toRows)
private def box27758_14_gram116_right : Option (Grid 12) := box27758_14_gram116_rightRows.map Grid.ofRows
private theorem box27758_14_gram116_right_eq : splitChild? row27758Orientation.signs box27758_14_gram104_right 0 0 1 9 (152233888484568) true = box27758_14_gram116_right := by decide +kernel

private def box27758_14_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_14_gram116_left.bind (run row27758Orientation.signs 3 0x403182304391))).map Grid.toRows)
private def box27758_14_gram117_run0 : Option (Grid 12) := box27758_14_gram117_run0Rows.map Grid.ofRows
private theorem box27758_14_gram117_run0_eq : (box27758_14_gram116_left.bind (run row27758Orientation.signs 3 0x403182304391)) = box27758_14_gram117_run0 := by decide +kernel

private theorem box27758_14_gram117_run : box27758_14_gram116_left.bind (run row27758Orientation.signs 3 0x403182304391) = box27758_14_gram117_run0 :=
  box27758_14_gram117_run0_eq

private def box27758_14_gram117_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_14_gram117_run0 0 0 4 6 (-87908738490622) false).map Grid.toRows)
private def box27758_14_gram117_left : Option (Grid 12) := box27758_14_gram117_leftRows.map Grid.ofRows
private theorem box27758_14_gram117_left_eq : splitChild? row27758Orientation.signs box27758_14_gram117_run0 0 0 4 6 (-87908738490622) false = box27758_14_gram117_left := by decide +kernel

private def box27758_14_gram117_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_14_gram117_run0 0 0 4 6 (-87908738490622) true).map Grid.toRows)
private def box27758_14_gram117_right : Option (Grid 12) := box27758_14_gram117_rightRows.map Grid.ofRows
private theorem box27758_14_gram117_right_eq : splitChild? row27758Orientation.signs box27758_14_gram117_run0 0 0 4 6 (-87908738490622) true = box27758_14_gram117_right := by decide +kernel

private theorem box27758_14_gram118_run : box27758_14_gram117_left.bind (run row27758Orientation.signs 0 0x0) = box27758_14_gram117_left :=
  run_from_zero row27758Orientation.signs 0 box27758_14_gram117_left

private def box27758_14_gram118_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_14_gram117_left 0 0 1 9 (142717966274912) false).map Grid.toRows)
private def box27758_14_gram118_left : Option (Grid 12) := box27758_14_gram118_leftRows.map Grid.ofRows
private theorem box27758_14_gram118_left_eq : splitChild? row27758Orientation.signs box27758_14_gram117_left 0 0 1 9 (142717966274912) false = box27758_14_gram118_left := by decide +kernel

private def box27758_14_gram118_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_14_gram117_left 0 0 1 9 (142717966274912) true).map Grid.toRows)
private def box27758_14_gram118_right : Option (Grid 12) := box27758_14_gram118_rightRows.map Grid.ofRows
private theorem box27758_14_gram118_right_eq : splitChild? row27758Orientation.signs box27758_14_gram117_left 0 0 1 9 (142717966274912) true = box27758_14_gram118_right := by decide +kernel

private def box27758_14_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_14_gram118_left.bind (run row27758Orientation.signs 32 0x41a5a185a184a851a451845185baa841a184a154a450a085a084a061a841a450a084a154a450a084a450a064a461a061a1656094b5848593809185416541534140316194849381934391509195419031))).map Grid.toRows)
private def box27758_14_gram119_run0 : Option (Grid 12) := box27758_14_gram119_run0Rows.map Grid.ofRows
private theorem box27758_14_gram119_run0_eq : (box27758_14_gram118_left.bind (run row27758Orientation.signs 32 0x41a5a185a184a851a451845185baa841a184a154a450a085a084a061a841a450a084a154a450a084a450a064a461a061a1656094b5848593809185416541534140316194849381934391509195419031)) = box27758_14_gram119_run0 := by decide +kernel

private def box27758_14_gram119_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_14_gram119_run0.bind (run row27758Orientation.signs 8 0x41a5a185a184a851a451845185baa841))).map Grid.toRows)
private def box27758_14_gram119_run32 : Option (Grid 12) := box27758_14_gram119_run32Rows.map Grid.ofRows
private theorem box27758_14_gram119_run32_eq : (box27758_14_gram119_run0.bind (run row27758Orientation.signs 8 0x41a5a185a184a851a451845185baa841)) = box27758_14_gram119_run32 := by decide +kernel

private theorem box27758_14_gram119_run : box27758_14_gram118_left.bind (run row27758Orientation.signs 40 0x41a5a185a184a851a451845185baa841a184a154a450a085a084a061a841a450a084a154a450a084a450a064a461a061a1656094b5848593809185416541534140316194849381934391509195419031) = box27758_14_gram119_run32 :=
  run_from_eq row27758Orientation.signs 32 8 0x41a5a185a184a851a451845185baa841a184a154a450a085a084a061a841a450a084a154a450a084a450a064a461a061a1656094b5848593809185416541534140316194849381934391509195419031 box27758_14_gram119_run0_eq (box27758_14_gram119_run32_eq)

def box27758_14_gram119 : Tree 12 := .close 40 0x41a5a185a184a851a451845185baa841a184a154a450a085a084a061a841a450a084a154a450a084a450a064a461a061a1656094b5848593809185416541534140316194849381934391509195419031
private theorem box27758_14_gram119_checked : box27758_14_gram119.checkToFrom row27758Orientation.signs (fun _ => false) box27758_14_gram118_left = true :=
  Tree.checkToFrom_close_eq box27758_14_gram119_run (by decide +kernel)

private def box27758_14_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_14_gram118_right.bind (run row27758Orientation.signs 22 0x85bab584a861a84185418490a186a895a16586418541654180314031a4956194849381934391809195419031))).map Grid.toRows)
private def box27758_14_gram120_run0 : Option (Grid 12) := box27758_14_gram120_run0Rows.map Grid.ofRows
private theorem box27758_14_gram120_run0_eq : (box27758_14_gram118_right.bind (run row27758Orientation.signs 22 0x85bab584a861a84185418490a186a895a16586418541654180314031a4956194849381934391809195419031)) = box27758_14_gram120_run0 := by decide +kernel

private theorem box27758_14_gram120_run : box27758_14_gram118_right.bind (run row27758Orientation.signs 22 0x85bab584a861a84185418490a186a895a16586418541654180314031a4956194849381934391809195419031) = box27758_14_gram120_run0 :=
  box27758_14_gram120_run0_eq

def box27758_14_gram120 : Tree 12 := .close 22 0x85bab584a861a84185418490a186a895a16586418541654180314031a4956194849381934391809195419031
private theorem box27758_14_gram120_checked : box27758_14_gram120.checkToFrom row27758Orientation.signs (fun _ => false) box27758_14_gram118_right = true :=
  Tree.checkToFrom_close_eq box27758_14_gram120_run (by decide +kernel)

def box27758_14_gram118 : Tree 12 := .split 0 0x0 1 9 (142717966274912) box27758_14_gram119 box27758_14_gram120
private theorem box27758_14_gram118_checked : box27758_14_gram118.checkToFrom row27758Orientation.signs (fun _ => false) box27758_14_gram117_left = true :=
  Tree.checkToFrom_split_eq box27758_14_gram118_run box27758_14_gram118_left_eq box27758_14_gram118_right_eq box27758_14_gram119_checked box27758_14_gram120_checked

private def box27758_14_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_14_gram117_right.bind (run row27758Orientation.signs 2 0x65416194))).map Grid.toRows)
private def box27758_14_gram121_run0 : Option (Grid 12) := box27758_14_gram121_run0Rows.map Grid.ofRows
private theorem box27758_14_gram121_run0_eq : (box27758_14_gram117_right.bind (run row27758Orientation.signs 2 0x65416194)) = box27758_14_gram121_run0 := by decide +kernel

private theorem box27758_14_gram121_run : box27758_14_gram117_right.bind (run row27758Orientation.signs 2 0x65416194) = box27758_14_gram121_run0 :=
  box27758_14_gram121_run0_eq

private def box27758_14_gram121_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_14_gram121_run0 0 0 1 9 (142717966274912) false).map Grid.toRows)
private def box27758_14_gram121_left : Option (Grid 12) := box27758_14_gram121_leftRows.map Grid.ofRows
private theorem box27758_14_gram121_left_eq : splitChild? row27758Orientation.signs box27758_14_gram121_run0 0 0 1 9 (142717966274912) false = box27758_14_gram121_left := by decide +kernel

private def box27758_14_gram121_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_14_gram121_run0 0 0 1 9 (142717966274912) true).map Grid.toRows)
private def box27758_14_gram121_right : Option (Grid 12) := box27758_14_gram121_rightRows.map Grid.ofRows
private theorem box27758_14_gram121_right_eq : splitChild? row27758Orientation.signs box27758_14_gram121_run0 0 0 1 9 (142717966274912) true = box27758_14_gram121_right := by decide +kernel

private def box27758_14_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_14_gram121_left.bind (run row27758Orientation.signs 26 0x9154958185baa861a841a450a165b584a0648593a0618641654153414031a495a165659461946094849381934391509195419031))).map Grid.toRows)
private def box27758_14_gram122_run0 : Option (Grid 12) := box27758_14_gram122_run0Rows.map Grid.ofRows
private theorem box27758_14_gram122_run0_eq : (box27758_14_gram121_left.bind (run row27758Orientation.signs 26 0x9154958185baa861a841a450a165b584a0648593a0618641654153414031a495a165659461946094849381934391509195419031)) = box27758_14_gram122_run0 := by decide +kernel

private theorem box27758_14_gram122_run : box27758_14_gram121_left.bind (run row27758Orientation.signs 26 0x9154958185baa861a841a450a165b584a0648593a0618641654153414031a495a165659461946094849381934391509195419031) = box27758_14_gram122_run0 :=
  box27758_14_gram122_run0_eq

def box27758_14_gram122 : Tree 12 := .close 26 0x9154958185baa861a841a450a165b584a0648593a0618641654153414031a495a165659461946094849381934391509195419031
private theorem box27758_14_gram122_checked : box27758_14_gram122.checkToFrom row27758Orientation.signs (fun _ => false) box27758_14_gram121_left = true :=
  Tree.checkToFrom_close_eq box27758_14_gram122_run (by decide +kernel)

private def box27758_14_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_14_gram121_right.bind (run row27758Orientation.signs 31 0x61a5a185a18282a1a281a861a2618261a8412180a186a895a16565938261864185416541534180312160a495639461946094849381938043439195419031))).map Grid.toRows)
private def box27758_14_gram123_run0 : Option (Grid 12) := box27758_14_gram123_run0Rows.map Grid.ofRows
private theorem box27758_14_gram123_run0_eq : (box27758_14_gram121_right.bind (run row27758Orientation.signs 31 0x61a5a185a18282a1a281a861a2618261a8412180a186a895a16565938261864185416541534180312160a495639461946094849381938043439195419031)) = box27758_14_gram123_run0 := by decide +kernel

private theorem box27758_14_gram123_run : box27758_14_gram121_right.bind (run row27758Orientation.signs 31 0x61a5a185a18282a1a281a861a2618261a8412180a186a895a16565938261864185416541534180312160a495639461946094849381938043439195419031) = box27758_14_gram123_run0 :=
  box27758_14_gram123_run0_eq

def box27758_14_gram123 : Tree 12 := .close 31 0x61a5a185a18282a1a281a861a2618261a8412180a186a895a16565938261864185416541534180312160a495639461946094849381938043439195419031
private theorem box27758_14_gram123_checked : box27758_14_gram123.checkToFrom row27758Orientation.signs (fun _ => false) box27758_14_gram121_right = true :=
  Tree.checkToFrom_close_eq box27758_14_gram123_run (by decide +kernel)

def box27758_14_gram121 : Tree 12 := .split 2 0x65416194 1 9 (142717966274912) box27758_14_gram122 box27758_14_gram123
private theorem box27758_14_gram121_checked : box27758_14_gram121.checkToFrom row27758Orientation.signs (fun _ => false) box27758_14_gram117_right = true :=
  Tree.checkToFrom_split_eq box27758_14_gram121_run box27758_14_gram121_left_eq box27758_14_gram121_right_eq box27758_14_gram122_checked box27758_14_gram123_checked

def box27758_14_gram117 : Tree 12 := .split 3 0x403182304391 4 6 (-87908738490622) box27758_14_gram118 box27758_14_gram121
private theorem box27758_14_gram117_checked : box27758_14_gram117.checkToFrom row27758Orientation.signs (fun _ => false) box27758_14_gram116_left = true :=
  Tree.checkToFrom_split_eq box27758_14_gram117_run box27758_14_gram117_left_eq box27758_14_gram117_right_eq box27758_14_gram118_checked box27758_14_gram121_checked

private def box27758_14_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_14_gram116_right.bind (run row27758Orientation.signs 32 0xb398b98475848764a26182617621218082612180a165408182618541654184902160864076206094618460846593408153418490b07243817081408182718741864180316194849381934391809195419031))).map Grid.toRows)
private def box27758_14_gram124_run0 : Option (Grid 12) := box27758_14_gram124_run0Rows.map Grid.ofRows
private theorem box27758_14_gram124_run0_eq : (box27758_14_gram116_right.bind (run row27758Orientation.signs 32 0xb398b98475848764a26182617621218082612180a165408182618541654184902160864076206094618460846593408153418490b07243817081408182718741864180316194849381934391809195419031)) = box27758_14_gram124_run0 := by decide +kernel

private def box27758_14_gram124_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_14_gram124_run0.bind (run row27758Orientation.signs 9 0xb398b98475848764a2618261762121808261))).map Grid.toRows)
private def box27758_14_gram124_run32 : Option (Grid 12) := box27758_14_gram124_run32Rows.map Grid.ofRows
private theorem box27758_14_gram124_run32_eq : (box27758_14_gram124_run0.bind (run row27758Orientation.signs 9 0xb398b98475848764a2618261762121808261)) = box27758_14_gram124_run32 := by decide +kernel

private theorem box27758_14_gram124_run : box27758_14_gram116_right.bind (run row27758Orientation.signs 41 0xb398b98475848764a26182617621218082612180a165408182618541654184902160864076206094618460846593408153418490b07243817081408182718741864180316194849381934391809195419031) = box27758_14_gram124_run32 :=
  run_from_eq row27758Orientation.signs 32 9 0xb398b98475848764a26182617621218082612180a165408182618541654184902160864076206094618460846593408153418490b07243817081408182718741864180316194849381934391809195419031 box27758_14_gram124_run0_eq (box27758_14_gram124_run32_eq)

private def box27758_14_gram124_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_14_gram124_run32 0 0 4 6 (-87908738490622) false).map Grid.toRows)
private def box27758_14_gram124_left : Option (Grid 12) := box27758_14_gram124_leftRows.map Grid.ofRows
private theorem box27758_14_gram124_left_eq : splitChild? row27758Orientation.signs box27758_14_gram124_run32 0 0 4 6 (-87908738490622) false = box27758_14_gram124_left := by decide +kernel

private def box27758_14_gram124_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_14_gram124_run32 0 0 4 6 (-87908738490622) true).map Grid.toRows)
private def box27758_14_gram124_right : Option (Grid 12) := box27758_14_gram124_rightRows.map Grid.ofRows
private theorem box27758_14_gram124_right_eq : splitChild? row27758Orientation.signs box27758_14_gram124_run32 0 0 4 6 (-87908738490622) true = box27758_14_gram124_right := by decide +kernel

private def box27758_14_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_14_gram124_left.bind (run row27758Orientation.signs 13 0x8154845185bab584a8618641a821b480a165619461846574b083))).map Grid.toRows)
private def box27758_14_gram125_run0 : Option (Grid 12) := box27758_14_gram125_run0Rows.map Grid.ofRows
private theorem box27758_14_gram125_run0_eq : (box27758_14_gram124_left.bind (run row27758Orientation.signs 13 0x8154845185bab584a8618641a821b480a165619461846574b083)) = box27758_14_gram125_run0 := by decide +kernel

private theorem box27758_14_gram125_run : box27758_14_gram124_left.bind (run row27758Orientation.signs 13 0x8154845185bab584a8618641a821b480a165619461846574b083) = box27758_14_gram125_run0 :=
  box27758_14_gram125_run0_eq

def box27758_14_gram125 : Tree 12 := .close 13 0x8154845185bab584a8618641a821b480a165619461846574b083
private theorem box27758_14_gram125_checked : box27758_14_gram125.checkToFrom row27758Orientation.signs (fun _ => false) box27758_14_gram124_left = true :=
  Tree.checkToFrom_close_eq box27758_14_gram125_run (by decide +kernel)

private def box27758_14_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_14_gram124_right.bind (run row27758Orientation.signs 28 0x65a3a38282a1a281a861a361a261826186416541a341a3213210a3964396a986a186a465a1656394619461846574a3518641a82176212180))).map Grid.toRows)
private def box27758_14_gram126_run0 : Option (Grid 12) := box27758_14_gram126_run0Rows.map Grid.ofRows
private theorem box27758_14_gram126_run0_eq : (box27758_14_gram124_right.bind (run row27758Orientation.signs 28 0x65a3a38282a1a281a861a361a261826186416541a341a3213210a3964396a986a186a465a1656394619461846574a3518641a82176212180)) = box27758_14_gram126_run0 := by decide +kernel

private theorem box27758_14_gram126_run : box27758_14_gram124_right.bind (run row27758Orientation.signs 28 0x65a3a38282a1a281a861a361a261826186416541a341a3213210a3964396a986a186a465a1656394619461846574a3518641a82176212180) = box27758_14_gram126_run0 :=
  box27758_14_gram126_run0_eq

def box27758_14_gram126 : Tree 12 := .close 28 0x65a3a38282a1a281a861a361a261826186416541a341a3213210a3964396a986a186a465a1656394619461846574a3518641a82176212180
private theorem box27758_14_gram126_checked : box27758_14_gram126.checkToFrom row27758Orientation.signs (fun _ => false) box27758_14_gram124_right = true :=
  Tree.checkToFrom_close_eq box27758_14_gram126_run (by decide +kernel)

def box27758_14_gram124 : Tree 12 := .split 41 0xb398b98475848764a26182617621218082612180a165408182618541654184902160864076206094618460846593408153418490b07243817081408182718741864180316194849381934391809195419031 4 6 (-87908738490622) box27758_14_gram125 box27758_14_gram126
private theorem box27758_14_gram124_checked : box27758_14_gram124.checkToFrom row27758Orientation.signs (fun _ => false) box27758_14_gram116_right = true :=
  Tree.checkToFrom_split_eq box27758_14_gram124_run box27758_14_gram124_left_eq box27758_14_gram124_right_eq box27758_14_gram125_checked box27758_14_gram126_checked

def box27758_14_gram116 : Tree 12 := .split 0 0x0 1 9 (152233888484568) box27758_14_gram117 box27758_14_gram124
private theorem box27758_14_gram116_checked : box27758_14_gram116.checkToFrom row27758Orientation.signs (fun _ => false) box27758_14_gram104_right = true :=
  Tree.checkToFrom_split_eq box27758_14_gram116_run box27758_14_gram116_left_eq box27758_14_gram116_right_eq box27758_14_gram117_checked box27758_14_gram124_checked

def box27758_14_gram104 : Tree 12 := .split 0 0x0 4 6 (-98946982422611) box27758_14_gram105 box27758_14_gram116
theorem box27758_14_gram104_checked : box27758_14_gram104.checkToFrom row27758Orientation.signs (fun _ => false) box27758_14_gram103_left = true :=
  Tree.checkToFrom_split_eq box27758_14_gram104_run box27758_14_gram104_left_eq box27758_14_gram104_right_eq box27758_14_gram105_checked box27758_14_gram116_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
