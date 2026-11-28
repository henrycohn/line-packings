module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box14.Bounds

/-! # Gram checks for row 5620 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box5620_14_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram2_right.bind (run row5620Orientation.signs 6 0x213032102130321021303296))).map Grid.toRows)
private def box5620_14_gram112_run0 : Option (Grid 12) := box5620_14_gram112_run0Rows.map Grid.ofRows
private theorem box5620_14_gram112_run0_eq : (box5620_14_gram2_right.bind (run row5620Orientation.signs 6 0x213032102130321021303296)) = box5620_14_gram112_run0 := by decide +kernel

private theorem box5620_14_gram112_run : box5620_14_gram2_right.bind (run row5620Orientation.signs 6 0x213032102130321021303296) = box5620_14_gram112_run0 :=
  box5620_14_gram112_run0_eq

private def box5620_14_gram112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_14_gram112_run0 0 0 7 9 (-164191656871557) false).map Grid.toRows)
private def box5620_14_gram112_left : Option (Grid 12) := box5620_14_gram112_leftRows.map Grid.ofRows
private theorem box5620_14_gram112_left_eq : splitChild? row5620Orientation.signs box5620_14_gram112_run0 0 0 7 9 (-164191656871557) false = box5620_14_gram112_left := by decide +kernel

private def box5620_14_gram112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_14_gram112_run0 0 0 7 9 (-164191656871557) true).map Grid.toRows)
private def box5620_14_gram112_right : Option (Grid 12) := box5620_14_gram112_rightRows.map Grid.ofRows
private theorem box5620_14_gram112_right_eq : splitChild? row5620Orientation.signs box5620_14_gram112_run0 0 0 7 9 (-164191656871557) true = box5620_14_gram112_right := by decide +kernel

private def box5620_14_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram112_left.bind (run row5620Orientation.signs 8 0x918481628293983293218194918481629832913293219184829381629321918482938162983293218293))).map Grid.toRows)
private def box5620_14_gram113_run0 : Option (Grid 12) := box5620_14_gram113_run0Rows.map Grid.ofRows
private theorem box5620_14_gram113_run0_eq : (box5620_14_gram112_left.bind (run row5620Orientation.signs 8 0x918481628293983293218194918481629832913293219184829381629321918482938162983293218293)) = box5620_14_gram113_run0 := by decide +kernel

private def box5620_14_gram113_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram113_run0.bind (run row5620Orientation.signs 8 0x9184816282939832932181949184816298329132932191848293))).map Grid.toRows)
private def box5620_14_gram113_run8 : Option (Grid 12) := box5620_14_gram113_run8Rows.map Grid.ofRows
private theorem box5620_14_gram113_run8_eq : (box5620_14_gram113_run0.bind (run row5620Orientation.signs 8 0x9184816282939832932181949184816298329132932191848293)) = box5620_14_gram113_run8 := by decide +kernel

private def box5620_14_gram113_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram113_run8.bind (run row5620Orientation.signs 5 0x91848162829398329321))).map Grid.toRows)
private def box5620_14_gram113_run16 : Option (Grid 12) := box5620_14_gram113_run16Rows.map Grid.ofRows
private theorem box5620_14_gram113_run16_eq : (box5620_14_gram113_run8.bind (run row5620Orientation.signs 5 0x91848162829398329321)) = box5620_14_gram113_run16 := by decide +kernel

private theorem box5620_14_gram113_run : box5620_14_gram112_left.bind (run row5620Orientation.signs 21 0x918481628293983293218194918481629832913293219184829381629321918482938162983293218293) = box5620_14_gram113_run16 :=
  run_from_eq row5620Orientation.signs 8 13 0x918481628293983293218194918481629832913293219184829381629321918482938162983293218293 box5620_14_gram113_run0_eq (run_from_eq row5620Orientation.signs 8 5 0x9184816282939832932181949184816298329132932191848293 box5620_14_gram113_run8_eq (box5620_14_gram113_run16_eq))

private def box5620_14_gram113_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_14_gram113_run16 0 0 1 9 (61594422813605) false).map Grid.toRows)
private def box5620_14_gram113_left : Option (Grid 12) := box5620_14_gram113_leftRows.map Grid.ofRows
private theorem box5620_14_gram113_left_eq : splitChild? row5620Orientation.signs box5620_14_gram113_run16 0 0 1 9 (61594422813605) false = box5620_14_gram113_left := by decide +kernel

private def box5620_14_gram113_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_14_gram113_run16 0 0 1 9 (61594422813605) true).map Grid.toRows)
private def box5620_14_gram113_right : Option (Grid 12) := box5620_14_gram113_rightRows.map Grid.ofRows
private theorem box5620_14_gram113_right_eq : splitChild? row5620Orientation.signs box5620_14_gram113_run16 0 0 1 9 (61594422813605) true = box5620_14_gram113_right := by decide +kernel

private def box5620_14_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram113_left.bind (run row5620Orientation.signs 8 0x218681946193983291326132923193212130321032968293219392319321))).map Grid.toRows)
private def box5620_14_gram114_run0 : Option (Grid 12) := box5620_14_gram114_run0Rows.map Grid.ofRows
private theorem box5620_14_gram114_run0_eq : (box5620_14_gram113_left.bind (run row5620Orientation.signs 8 0x218681946193983291326132923193212130321032968293219392319321)) = box5620_14_gram114_run0 := by decide +kernel

private def box5620_14_gram114_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram114_run0.bind (run row5620Orientation.signs 7 0x2186819461939832913261329231))).map Grid.toRows)
private def box5620_14_gram114_run8 : Option (Grid 12) := box5620_14_gram114_run8Rows.map Grid.ofRows
private theorem box5620_14_gram114_run8_eq : (box5620_14_gram114_run0.bind (run row5620Orientation.signs 7 0x2186819461939832913261329231)) = box5620_14_gram114_run8 := by decide +kernel

private theorem box5620_14_gram114_run : box5620_14_gram113_left.bind (run row5620Orientation.signs 15 0x218681946193983291326132923193212130321032968293219392319321) = box5620_14_gram114_run8 :=
  run_from_eq row5620Orientation.signs 8 7 0x218681946193983291326132923193212130321032968293219392319321 box5620_14_gram114_run0_eq (box5620_14_gram114_run8_eq)

def box5620_14_gram114 : Tree 12 := .close 15 0x218681946193983291326132923193212130321032968293219392319321
private theorem box5620_14_gram114_checked : box5620_14_gram114.checkToFrom row5620Orientation.signs (fun _ => false) box5620_14_gram113_left = true :=
  Tree.checkToFrom_close_eq box5620_14_gram114_run (by decide +kernel)

private def box5620_14_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram113_right.bind (run row5620Orientation.signs 8 0x32103296928621868194983298419321))).map Grid.toRows)
private def box5620_14_gram115_run0 : Option (Grid 12) := box5620_14_gram115_run0Rows.map Grid.ofRows
private theorem box5620_14_gram115_run0_eq : (box5620_14_gram113_right.bind (run row5620Orientation.signs 8 0x32103296928621868194983298419321)) = box5620_14_gram115_run0 := by decide +kernel

private theorem box5620_14_gram115_run : box5620_14_gram113_right.bind (run row5620Orientation.signs 8 0x32103296928621868194983298419321) = box5620_14_gram115_run0 :=
  box5620_14_gram115_run0_eq

def box5620_14_gram115 : Tree 12 := .close 8 0x32103296928621868194983298419321
private theorem box5620_14_gram115_checked : box5620_14_gram115.checkToFrom row5620Orientation.signs (fun _ => false) box5620_14_gram113_right = true :=
  Tree.checkToFrom_close_eq box5620_14_gram115_run (by decide +kernel)

def box5620_14_gram113 : Tree 12 := .split 21 0x918481628293983293218194918481629832913293219184829381629321918482938162983293218293 1 9 (61594422813605) box5620_14_gram114 box5620_14_gram115
private theorem box5620_14_gram113_checked : box5620_14_gram113.checkToFrom row5620Orientation.signs (fun _ => false) box5620_14_gram112_left = true :=
  Tree.checkToFrom_split_eq box5620_14_gram113_run box5620_14_gram113_left_eq box5620_14_gram113_right_eq box5620_14_gram114_checked box5620_14_gram115_checked

private def box5620_14_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram112_right.bind (run row5620Orientation.signs 8 0x918481628293983293218194918481629832913293219184829381629321918482938162983293218293))).map Grid.toRows)
private def box5620_14_gram116_run0 : Option (Grid 12) := box5620_14_gram116_run0Rows.map Grid.ofRows
private theorem box5620_14_gram116_run0_eq : (box5620_14_gram112_right.bind (run row5620Orientation.signs 8 0x918481628293983293218194918481629832913293219184829381629321918482938162983293218293)) = box5620_14_gram116_run0 := by decide +kernel

private def box5620_14_gram116_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram116_run0.bind (run row5620Orientation.signs 8 0x9184816282939832932181949184816298329132932191848293))).map Grid.toRows)
private def box5620_14_gram116_run8 : Option (Grid 12) := box5620_14_gram116_run8Rows.map Grid.ofRows
private theorem box5620_14_gram116_run8_eq : (box5620_14_gram116_run0.bind (run row5620Orientation.signs 8 0x9184816282939832932181949184816298329132932191848293)) = box5620_14_gram116_run8 := by decide +kernel

private def box5620_14_gram116_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram116_run8.bind (run row5620Orientation.signs 5 0x91848162829398329321))).map Grid.toRows)
private def box5620_14_gram116_run16 : Option (Grid 12) := box5620_14_gram116_run16Rows.map Grid.ofRows
private theorem box5620_14_gram116_run16_eq : (box5620_14_gram116_run8.bind (run row5620Orientation.signs 5 0x91848162829398329321)) = box5620_14_gram116_run16 := by decide +kernel

private theorem box5620_14_gram116_run : box5620_14_gram112_right.bind (run row5620Orientation.signs 21 0x918481628293983293218194918481629832913293219184829381629321918482938162983293218293) = box5620_14_gram116_run16 :=
  run_from_eq row5620Orientation.signs 8 13 0x918481628293983293218194918481629832913293219184829381629321918482938162983293218293 box5620_14_gram116_run0_eq (run_from_eq row5620Orientation.signs 8 5 0x9184816282939832932181949184816298329132932191848293 box5620_14_gram116_run8_eq (box5620_14_gram116_run16_eq))

private def box5620_14_gram116_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_14_gram116_run16 0 0 1 9 (61594422813605) false).map Grid.toRows)
private def box5620_14_gram116_left : Option (Grid 12) := box5620_14_gram116_leftRows.map Grid.ofRows
private theorem box5620_14_gram116_left_eq : splitChild? row5620Orientation.signs box5620_14_gram116_run16 0 0 1 9 (61594422813605) false = box5620_14_gram116_left := by decide +kernel

private def box5620_14_gram116_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_14_gram116_run16 0 0 1 9 (61594422813605) true).map Grid.toRows)
private def box5620_14_gram116_right : Option (Grid 12) := box5620_14_gram116_rightRows.map Grid.ofRows
private theorem box5620_14_gram116_right_eq : splitChild? row5620Orientation.signs box5620_14_gram116_run16 0 0 1 9 (61594422813605) true = box5620_14_gram116_right := by decide +kernel

private def box5620_14_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram116_left.bind (run row5620Orientation.signs 8 0x218681946193983291326132923193212130321032968293219392319321))).map Grid.toRows)
private def box5620_14_gram117_run0 : Option (Grid 12) := box5620_14_gram117_run0Rows.map Grid.ofRows
private theorem box5620_14_gram117_run0_eq : (box5620_14_gram116_left.bind (run row5620Orientation.signs 8 0x218681946193983291326132923193212130321032968293219392319321)) = box5620_14_gram117_run0 := by decide +kernel

private def box5620_14_gram117_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram117_run0.bind (run row5620Orientation.signs 7 0x2186819461939832913261329231))).map Grid.toRows)
private def box5620_14_gram117_run8 : Option (Grid 12) := box5620_14_gram117_run8Rows.map Grid.ofRows
private theorem box5620_14_gram117_run8_eq : (box5620_14_gram117_run0.bind (run row5620Orientation.signs 7 0x2186819461939832913261329231)) = box5620_14_gram117_run8 := by decide +kernel

private theorem box5620_14_gram117_run : box5620_14_gram116_left.bind (run row5620Orientation.signs 15 0x218681946193983291326132923193212130321032968293219392319321) = box5620_14_gram117_run8 :=
  run_from_eq row5620Orientation.signs 8 7 0x218681946193983291326132923193212130321032968293219392319321 box5620_14_gram117_run0_eq (box5620_14_gram117_run8_eq)

def box5620_14_gram117 : Tree 12 := .close 15 0x218681946193983291326132923193212130321032968293219392319321
private theorem box5620_14_gram117_checked : box5620_14_gram117.checkToFrom row5620Orientation.signs (fun _ => false) box5620_14_gram116_left = true :=
  Tree.checkToFrom_close_eq box5620_14_gram117_run (by decide +kernel)

private def box5620_14_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram116_right.bind (run row5620Orientation.signs 8 0x32103296928621868194983298419321))).map Grid.toRows)
private def box5620_14_gram118_run0 : Option (Grid 12) := box5620_14_gram118_run0Rows.map Grid.ofRows
private theorem box5620_14_gram118_run0_eq : (box5620_14_gram116_right.bind (run row5620Orientation.signs 8 0x32103296928621868194983298419321)) = box5620_14_gram118_run0 := by decide +kernel

private theorem box5620_14_gram118_run : box5620_14_gram116_right.bind (run row5620Orientation.signs 8 0x32103296928621868194983298419321) = box5620_14_gram118_run0 :=
  box5620_14_gram118_run0_eq

def box5620_14_gram118 : Tree 12 := .close 8 0x32103296928621868194983298419321
private theorem box5620_14_gram118_checked : box5620_14_gram118.checkToFrom row5620Orientation.signs (fun _ => false) box5620_14_gram116_right = true :=
  Tree.checkToFrom_close_eq box5620_14_gram118_run (by decide +kernel)

def box5620_14_gram116 : Tree 12 := .split 21 0x918481628293983293218194918481629832913293219184829381629321918482938162983293218293 1 9 (61594422813605) box5620_14_gram117 box5620_14_gram118
private theorem box5620_14_gram116_checked : box5620_14_gram116.checkToFrom row5620Orientation.signs (fun _ => false) box5620_14_gram112_right = true :=
  Tree.checkToFrom_split_eq box5620_14_gram116_run box5620_14_gram116_left_eq box5620_14_gram116_right_eq box5620_14_gram117_checked box5620_14_gram118_checked

def box5620_14_gram112 : Tree 12 := .split 6 0x213032102130321021303296 7 9 (-164191656871557) box5620_14_gram113 box5620_14_gram116
theorem box5620_14_gram112_checked : box5620_14_gram112.checkToFrom row5620Orientation.signs (fun _ => false) box5620_14_gram2_right = true :=
  Tree.checkToFrom_split_eq box5620_14_gram112_run box5620_14_gram112_left_eq box5620_14_gram112_right_eq box5620_14_gram113_checked box5620_14_gram116_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
