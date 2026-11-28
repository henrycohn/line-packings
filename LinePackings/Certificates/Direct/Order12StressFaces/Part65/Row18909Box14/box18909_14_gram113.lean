module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box14.Bounds

/-! # Gram checks for row 18909 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box18909_14_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram112_left.bind (run row18909Orientation.signs 1 0x9051))).map Grid.toRows)
private def box18909_14_gram113_run0 : Option (Grid 12) := box18909_14_gram113_run0Rows.map Grid.ofRows
private theorem box18909_14_gram113_run0_eq : (box18909_14_gram112_left.bind (run row18909Orientation.signs 1 0x9051)) = box18909_14_gram113_run0 := by decide +kernel

private theorem box18909_14_gram113_run : box18909_14_gram112_left.bind (run row18909Orientation.signs 1 0x9051) = box18909_14_gram113_run0 :=
  box18909_14_gram113_run0_eq

private def box18909_14_gram113_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram113_run0 0 0 1 9 (57458644422568) false).map Grid.toRows)
private def box18909_14_gram113_left : Option (Grid 12) := box18909_14_gram113_leftRows.map Grid.ofRows
private theorem box18909_14_gram113_left_eq : splitChild? row18909Orientation.signs box18909_14_gram113_run0 0 0 1 9 (57458644422568) false = box18909_14_gram113_left := by decide +kernel

private def box18909_14_gram113_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram113_run0 0 0 1 9 (57458644422568) true).map Grid.toRows)
private def box18909_14_gram113_right : Option (Grid 12) := box18909_14_gram113_rightRows.map Grid.ofRows
private theorem box18909_14_gram113_right_eq : splitChild? row18909Orientation.signs box18909_14_gram113_run0 0 0 1 9 (57458644422568) true = box18909_14_gram113_right := by decide +kernel

private def box18909_14_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram113_left.bind (run row18909Orientation.signs 3 0x619421535391))).map Grid.toRows)
private def box18909_14_gram114_run0 : Option (Grid 12) := box18909_14_gram114_run0Rows.map Grid.ofRows
private theorem box18909_14_gram114_run0_eq : (box18909_14_gram113_left.bind (run row18909Orientation.signs 3 0x619421535391)) = box18909_14_gram114_run0 := by decide +kernel

private theorem box18909_14_gram114_run : box18909_14_gram113_left.bind (run row18909Orientation.signs 3 0x619421535391) = box18909_14_gram114_run0 :=
  box18909_14_gram114_run0_eq

private def box18909_14_gram114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram114_run0 0 0 3 9 (-47098620125983) false).map Grid.toRows)
private def box18909_14_gram114_left : Option (Grid 12) := box18909_14_gram114_leftRows.map Grid.ofRows
private theorem box18909_14_gram114_left_eq : splitChild? row18909Orientation.signs box18909_14_gram114_run0 0 0 3 9 (-47098620125983) false = box18909_14_gram114_left := by decide +kernel

private def box18909_14_gram114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram114_run0 0 0 3 9 (-47098620125983) true).map Grid.toRows)
private def box18909_14_gram114_right : Option (Grid 12) := box18909_14_gram114_rightRows.map Grid.ofRows
private theorem box18909_14_gram114_right_eq : splitChild? row18909Orientation.signs box18909_14_gram114_run0 0 0 3 9 (-47098620125983) true = box18909_14_gram114_right := by decide +kernel

private def box18909_14_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram114_left.bind (run row18909Orientation.signs 1 0x6397))).map Grid.toRows)
private def box18909_14_gram115_run0 : Option (Grid 12) := box18909_14_gram115_run0Rows.map Grid.ofRows
private theorem box18909_14_gram115_run0_eq : (box18909_14_gram114_left.bind (run row18909Orientation.signs 1 0x6397)) = box18909_14_gram115_run0 := by decide +kernel

private theorem box18909_14_gram115_run : box18909_14_gram114_left.bind (run row18909Orientation.signs 1 0x6397) = box18909_14_gram115_run0 :=
  box18909_14_gram115_run0_eq

private def box18909_14_gram115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram115_run0 0 0 5 9 (20827598511102) false).map Grid.toRows)
private def box18909_14_gram115_left : Option (Grid 12) := box18909_14_gram115_leftRows.map Grid.ofRows
private theorem box18909_14_gram115_left_eq : splitChild? row18909Orientation.signs box18909_14_gram115_run0 0 0 5 9 (20827598511102) false = box18909_14_gram115_left := by decide +kernel

private def box18909_14_gram115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram115_run0 0 0 5 9 (20827598511102) true).map Grid.toRows)
private def box18909_14_gram115_right : Option (Grid 12) := box18909_14_gram115_rightRows.map Grid.ofRows
private theorem box18909_14_gram115_right_eq : splitChild? row18909Orientation.signs box18909_14_gram115_run0 0 0 5 9 (20827598511102) true = box18909_14_gram115_right := by decide +kernel

private def box18909_14_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram115_left.bind (run row18909Orientation.signs 17 0x76936193925321536392639021303210925321536092213032109253215353919051))).map Grid.toRows)
private def box18909_14_gram116_run0 : Option (Grid 12) := box18909_14_gram116_run0Rows.map Grid.ofRows
private theorem box18909_14_gram116_run0_eq : (box18909_14_gram115_left.bind (run row18909Orientation.signs 17 0x76936193925321536392639021303210925321536092213032109253215353919051)) = box18909_14_gram116_run0 := by decide +kernel

private theorem box18909_14_gram116_run : box18909_14_gram115_left.bind (run row18909Orientation.signs 17 0x76936193925321536392639021303210925321536092213032109253215353919051) = box18909_14_gram116_run0 :=
  box18909_14_gram116_run0_eq

private def box18909_14_gram116_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram116_run0 0 0 1 9 (43118503340639) false).map Grid.toRows)
private def box18909_14_gram116_left : Option (Grid 12) := box18909_14_gram116_leftRows.map Grid.ofRows
private theorem box18909_14_gram116_left_eq : splitChild? row18909Orientation.signs box18909_14_gram116_run0 0 0 1 9 (43118503340639) false = box18909_14_gram116_left := by decide +kernel

private def box18909_14_gram116_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram116_run0 0 0 1 9 (43118503340639) true).map Grid.toRows)
private def box18909_14_gram116_right : Option (Grid 12) := box18909_14_gram116_rightRows.map Grid.ofRows
private theorem box18909_14_gram116_right_eq : splitChild? row18909Orientation.signs box18909_14_gram116_run0 0 0 1 9 (43118503340639) true = box18909_14_gram116_right := by decide +kernel

private def box18909_14_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram116_left.bind (run row18909Orientation.signs 32 0x6495653232102153649190514051854150212130321021536172769121303210725321536172769165912130321072939253215361727691729150312130321061947293925321535491539121303210))).map Grid.toRows)
private def box18909_14_gram117_run0 : Option (Grid 12) := box18909_14_gram117_run0Rows.map Grid.ofRows
private theorem box18909_14_gram117_run0_eq : (box18909_14_gram116_left.bind (run row18909Orientation.signs 32 0x6495653232102153649190514051854150212130321021536172769121303210725321536172769165912130321072939253215361727691729150312130321061947293925321535491539121303210)) = box18909_14_gram117_run0 := by decide +kernel

private def box18909_14_gram117_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram117_run0.bind (run row18909Orientation.signs 8 0x64956532321021536491905140518541))).map Grid.toRows)
private def box18909_14_gram117_run32 : Option (Grid 12) := box18909_14_gram117_run32Rows.map Grid.ofRows
private theorem box18909_14_gram117_run32_eq : (box18909_14_gram117_run0.bind (run row18909Orientation.signs 8 0x64956532321021536491905140518541)) = box18909_14_gram117_run32 := by decide +kernel

private theorem box18909_14_gram117_run : box18909_14_gram116_left.bind (run row18909Orientation.signs 40 0x6495653232102153649190514051854150212130321021536172769121303210725321536172769165912130321072939253215361727691729150312130321061947293925321535491539121303210) = box18909_14_gram117_run32 :=
  run_from_eq row18909Orientation.signs 32 8 0x6495653232102153649190514051854150212130321021536172769121303210725321536172769165912130321072939253215361727691729150312130321061947293925321535491539121303210 box18909_14_gram117_run0_eq (box18909_14_gram117_run32_eq)

private def box18909_14_gram117_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram117_run32 0 0 3 9 (-56258749059620) false).map Grid.toRows)
private def box18909_14_gram117_left : Option (Grid 12) := box18909_14_gram117_leftRows.map Grid.ofRows
private theorem box18909_14_gram117_left_eq : splitChild? row18909Orientation.signs box18909_14_gram117_run32 0 0 3 9 (-56258749059620) false = box18909_14_gram117_left := by decide +kernel

private def box18909_14_gram117_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram117_run32 0 0 3 9 (-56258749059620) true).map Grid.toRows)
private def box18909_14_gram117_right : Option (Grid 12) := box18909_14_gram117_rightRows.map Grid.ofRows
private theorem box18909_14_gram117_right_eq : splitChild? row18909Orientation.signs box18909_14_gram117_run32 0 0 3 9 (-56258749059620) true = box18909_14_gram117_right := by decide +kernel

private def box18909_14_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram117_left.bind (run row18909Orientation.signs 25 0x9853986285328541863182318120829686956395983265328541823132106397829686948194985392532153539198408540))).map Grid.toRows)
private def box18909_14_gram118_run0 : Option (Grid 12) := box18909_14_gram118_run0Rows.map Grid.ofRows
private theorem box18909_14_gram118_run0_eq : (box18909_14_gram117_left.bind (run row18909Orientation.signs 25 0x9853986285328541863182318120829686956395983265328541823132106397829686948194985392532153539198408540)) = box18909_14_gram118_run0 := by decide +kernel

private theorem box18909_14_gram118_run : box18909_14_gram117_left.bind (run row18909Orientation.signs 25 0x9853986285328541863182318120829686956395983265328541823132106397829686948194985392532153539198408540) = box18909_14_gram118_run0 :=
  box18909_14_gram118_run0_eq

def box18909_14_gram118 : Tree 12 := .close 25 0x9853986285328541863182318120829686956395983265328541823132106397829686948194985392532153539198408540
private theorem box18909_14_gram118_checked : box18909_14_gram118.checkToFrom row18909Orientation.signs (fun _ => false) box18909_14_gram117_left = true :=
  Tree.checkToFrom_close_eq box18909_14_gram118_run (by decide +kernel)

private def box18909_14_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram117_right.bind (run row18909Orientation.signs 21 0x428082968672983287328231423121303210829642964395869481948793729398539253215353918540))).map Grid.toRows)
private def box18909_14_gram119_run0 : Option (Grid 12) := box18909_14_gram119_run0Rows.map Grid.ofRows
private theorem box18909_14_gram119_run0_eq : (box18909_14_gram117_right.bind (run row18909Orientation.signs 21 0x428082968672983287328231423121303210829642964395869481948793729398539253215353918540)) = box18909_14_gram119_run0 := by decide +kernel

private theorem box18909_14_gram119_run : box18909_14_gram117_right.bind (run row18909Orientation.signs 21 0x428082968672983287328231423121303210829642964395869481948793729398539253215353918540) = box18909_14_gram119_run0 :=
  box18909_14_gram119_run0_eq

def box18909_14_gram119 : Tree 12 := .close 21 0x428082968672983287328231423121303210829642964395869481948793729398539253215353918540
private theorem box18909_14_gram119_checked : box18909_14_gram119.checkToFrom row18909Orientation.signs (fun _ => false) box18909_14_gram117_right = true :=
  Tree.checkToFrom_close_eq box18909_14_gram119_run (by decide +kernel)

def box18909_14_gram117 : Tree 12 := .split 40 0x6495653232102153649190514051854150212130321021536172769121303210725321536172769165912130321072939253215361727691729150312130321061947293925321535491539121303210 3 9 (-56258749059620) box18909_14_gram118 box18909_14_gram119
private theorem box18909_14_gram117_checked : box18909_14_gram117.checkToFrom row18909Orientation.signs (fun _ => false) box18909_14_gram116_left = true :=
  Tree.checkToFrom_split_eq box18909_14_gram117_run box18909_14_gram117_left_eq box18909_14_gram117_right_eq box18909_14_gram118_checked box18909_14_gram119_checked

private def box18909_14_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram116_right.bind (run row18909Orientation.signs 32 0x21966195916561946453925365326591639121303210219661946493925363926172769143912130321043957293619392537253215363925491539121303210))).map Grid.toRows)
private def box18909_14_gram120_run0 : Option (Grid 12) := box18909_14_gram120_run0Rows.map Grid.ofRows
private theorem box18909_14_gram120_run0_eq : (box18909_14_gram116_right.bind (run row18909Orientation.signs 32 0x21966195916561946453925365326591639121303210219661946493925363926172769143912130321043957293619392537253215363925491539121303210)) = box18909_14_gram120_run0 := by decide +kernel

private theorem box18909_14_gram120_run : box18909_14_gram116_right.bind (run row18909Orientation.signs 32 0x21966195916561946453925365326591639121303210219661946493925363926172769143912130321043957293619392537253215363925491539121303210) = box18909_14_gram120_run0 :=
  box18909_14_gram120_run0_eq

def box18909_14_gram120 : Tree 12 := .close 32 0x21966195916561946453925365326591639121303210219661946493925363926172769143912130321043957293619392537253215363925491539121303210
private theorem box18909_14_gram120_checked : box18909_14_gram120.checkToFrom row18909Orientation.signs (fun _ => false) box18909_14_gram116_right = true :=
  Tree.checkToFrom_close_eq box18909_14_gram120_run (by decide +kernel)

def box18909_14_gram116 : Tree 12 := .split 17 0x76936193925321536392639021303210925321536092213032109253215353919051 1 9 (43118503340639) box18909_14_gram117 box18909_14_gram120
private theorem box18909_14_gram116_checked : box18909_14_gram116.checkToFrom row18909Orientation.signs (fun _ => false) box18909_14_gram115_left = true :=
  Tree.checkToFrom_split_eq box18909_14_gram116_run box18909_14_gram116_left_eq box18909_14_gram116_right_eq box18909_14_gram117_checked box18909_14_gram120_checked

private def box18909_14_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram115_right.bind (run row18909Orientation.signs 29 0x72939253725361727691321021536172769161727691213032107693729361939253725321536392639021303210439592532153549153919051))).map Grid.toRows)
private def box18909_14_gram121_run0 : Option (Grid 12) := box18909_14_gram121_run0Rows.map Grid.ofRows
private theorem box18909_14_gram121_run0_eq : (box18909_14_gram115_right.bind (run row18909Orientation.signs 29 0x72939253725361727691321021536172769161727691213032107693729361939253725321536392639021303210439592532153549153919051)) = box18909_14_gram121_run0 := by decide +kernel

private theorem box18909_14_gram121_run : box18909_14_gram115_right.bind (run row18909Orientation.signs 29 0x72939253725361727691321021536172769161727691213032107693729361939253725321536392639021303210439592532153549153919051) = box18909_14_gram121_run0 :=
  box18909_14_gram121_run0_eq

private def box18909_14_gram121_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram121_run0 0 0 1 9 (43118503340639) false).map Grid.toRows)
private def box18909_14_gram121_left : Option (Grid 12) := box18909_14_gram121_leftRows.map Grid.ofRows
private theorem box18909_14_gram121_left_eq : splitChild? row18909Orientation.signs box18909_14_gram121_run0 0 0 1 9 (43118503340639) false = box18909_14_gram121_left := by decide +kernel

private def box18909_14_gram121_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram121_run0 0 0 1 9 (43118503340639) true).map Grid.toRows)
private def box18909_14_gram121_right : Option (Grid 12) := box18909_14_gram121_rightRows.map Grid.ofRows
private theorem box18909_14_gram121_right_eq : splitChild? row18909Orientation.signs box18909_14_gram121_run0 0 0 1 9 (43118503340639) true = box18909_14_gram121_right := by decide +kernel

private def box18909_14_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram121_left.bind (run row18909Orientation.signs 29 0x93414321428021303210829642969853865363928231865085408140609265329251405185419231503150212130321021536591649154915391))).map Grid.toRows)
private def box18909_14_gram122_run0 : Option (Grid 12) := box18909_14_gram122_run0Rows.map Grid.ofRows
private theorem box18909_14_gram122_run0_eq : (box18909_14_gram121_left.bind (run row18909Orientation.signs 29 0x93414321428021303210829642969853865363928231865085408140609265329251405185419231503150212130321021536591649154915391)) = box18909_14_gram122_run0 := by decide +kernel

private theorem box18909_14_gram122_run : box18909_14_gram121_left.bind (run row18909Orientation.signs 29 0x93414321428021303210829642969853865363928231865085408140609265329251405185419231503150212130321021536591649154915391) = box18909_14_gram122_run0 :=
  box18909_14_gram122_run0_eq

def box18909_14_gram122 : Tree 12 := .close 29 0x93414321428021303210829642969853865363928231865085408140609265329251405185419231503150212130321021536591649154915391
private theorem box18909_14_gram122_checked : box18909_14_gram122.checkToFrom row18909Orientation.signs (fun _ => false) box18909_14_gram121_left = true :=
  Tree.checkToFrom_close_eq box18909_14_gram122_run (by decide +kernel)

private def box18909_14_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram121_right.bind (run row18909Orientation.signs 18 0x316263526152653265916391532121303210219661946493925363926172769153912130))).map Grid.toRows)
private def box18909_14_gram123_run0 : Option (Grid 12) := box18909_14_gram123_run0Rows.map Grid.ofRows
private theorem box18909_14_gram123_run0_eq : (box18909_14_gram121_right.bind (run row18909Orientation.signs 18 0x316263526152653265916391532121303210219661946493925363926172769153912130)) = box18909_14_gram123_run0 := by decide +kernel

private theorem box18909_14_gram123_run : box18909_14_gram121_right.bind (run row18909Orientation.signs 18 0x316263526152653265916391532121303210219661946493925363926172769153912130) = box18909_14_gram123_run0 :=
  box18909_14_gram123_run0_eq

def box18909_14_gram123 : Tree 12 := .close 18 0x316263526152653265916391532121303210219661946493925363926172769153912130
private theorem box18909_14_gram123_checked : box18909_14_gram123.checkToFrom row18909Orientation.signs (fun _ => false) box18909_14_gram121_right = true :=
  Tree.checkToFrom_close_eq box18909_14_gram123_run (by decide +kernel)

def box18909_14_gram121 : Tree 12 := .split 29 0x72939253725361727691321021536172769161727691213032107693729361939253725321536392639021303210439592532153549153919051 1 9 (43118503340639) box18909_14_gram122 box18909_14_gram123
private theorem box18909_14_gram121_checked : box18909_14_gram121.checkToFrom row18909Orientation.signs (fun _ => false) box18909_14_gram115_right = true :=
  Tree.checkToFrom_split_eq box18909_14_gram121_run box18909_14_gram121_left_eq box18909_14_gram121_right_eq box18909_14_gram122_checked box18909_14_gram123_checked

def box18909_14_gram115 : Tree 12 := .split 1 0x6397 5 9 (20827598511102) box18909_14_gram116 box18909_14_gram121
private theorem box18909_14_gram115_checked : box18909_14_gram115.checkToFrom row18909Orientation.signs (fun _ => false) box18909_14_gram114_left = true :=
  Tree.checkToFrom_split_eq box18909_14_gram115_run box18909_14_gram115_left_eq box18909_14_gram115_right_eq box18909_14_gram116_checked box18909_14_gram121_checked

private def box18909_14_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram114_right.bind (run row18909Orientation.signs 31 0x2153617276912130321021536172769121303210619376537253215363927491923163907230213032107193709392532153605253919031502121303210))).map Grid.toRows)
private def box18909_14_gram124_run0 : Option (Grid 12) := box18909_14_gram124_run0Rows.map Grid.ofRows
private theorem box18909_14_gram124_run0_eq : (box18909_14_gram114_right.bind (run row18909Orientation.signs 31 0x2153617276912130321021536172769121303210619376537253215363927491923163907230213032107193709392532153605253919031502121303210)) = box18909_14_gram124_run0 := by decide +kernel

private theorem box18909_14_gram124_run : box18909_14_gram114_right.bind (run row18909Orientation.signs 31 0x2153617276912130321021536172769121303210619376537253215363927491923163907230213032107193709392532153605253919031502121303210) = box18909_14_gram124_run0 :=
  box18909_14_gram124_run0_eq

private def box18909_14_gram124_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram124_run0 0 0 5 9 (20827598511102) false).map Grid.toRows)
private def box18909_14_gram124_left : Option (Grid 12) := box18909_14_gram124_leftRows.map Grid.ofRows
private theorem box18909_14_gram124_left_eq : splitChild? row18909Orientation.signs box18909_14_gram124_run0 0 0 5 9 (20827598511102) false = box18909_14_gram124_left := by decide +kernel

private def box18909_14_gram124_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram124_run0 0 0 5 9 (20827598511102) true).map Grid.toRows)
private def box18909_14_gram124_right : Option (Grid 12) := box18909_14_gram124_rightRows.map Grid.ofRows
private theorem box18909_14_gram124_right_eq : splitChild? row18909Orientation.signs box18909_14_gram124_run0 0 0 5 9 (20827598511102) true = box18909_14_gram124_right := by decide +kernel

private def box18909_14_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram124_left.bind (run row18909Orientation.signs 9 0x854142313210429643957293925372535491))).map Grid.toRows)
private def box18909_14_gram125_run0 : Option (Grid 12) := box18909_14_gram125_run0Rows.map Grid.ofRows
private theorem box18909_14_gram125_run0_eq : (box18909_14_gram124_left.bind (run row18909Orientation.signs 9 0x854142313210429643957293925372535491)) = box18909_14_gram125_run0 := by decide +kernel

private theorem box18909_14_gram125_run : box18909_14_gram124_left.bind (run row18909Orientation.signs 9 0x854142313210429643957293925372535491) = box18909_14_gram125_run0 :=
  box18909_14_gram125_run0_eq

private def box18909_14_gram125_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram125_run0 0 0 1 9 (43118503340639) false).map Grid.toRows)
private def box18909_14_gram125_left : Option (Grid 12) := box18909_14_gram125_leftRows.map Grid.ofRows
private theorem box18909_14_gram125_left_eq : splitChild? row18909Orientation.signs box18909_14_gram125_run0 0 0 1 9 (43118503340639) false = box18909_14_gram125_left := by decide +kernel

private def box18909_14_gram125_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram125_run0 0 0 1 9 (43118503340639) true).map Grid.toRows)
private def box18909_14_gram125_right : Option (Grid 12) := box18909_14_gram125_rightRows.map Grid.ofRows
private theorem box18909_14_gram125_right_eq : splitChild? row18909Orientation.signs box18909_14_gram125_run0 0 0 1 9 (43118503340639) true = box18909_14_gram125_right := by decide +kernel

private def box18909_14_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram125_left.bind (run row18909Orientation.signs 32 0x42808296429698539253863182318650854081406395937575936392609264726172769165917251905140519231423150315321502121303210937561947593729371939253215361727691549153919231))).map Grid.toRows)
private def box18909_14_gram126_run0 : Option (Grid 12) := box18909_14_gram126_run0Rows.map Grid.ofRows
private theorem box18909_14_gram126_run0_eq : (box18909_14_gram125_left.bind (run row18909Orientation.signs 32 0x42808296429698539253863182318650854081406395937575936392609264726172769165917251905140519231423150315321502121303210937561947593729371939253215361727691549153919231)) = box18909_14_gram126_run0 := by decide +kernel

private def box18909_14_gram126_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram126_run0.bind (run row18909Orientation.signs 9 0x428082964296985392538631823186508540))).map Grid.toRows)
private def box18909_14_gram126_run32 : Option (Grid 12) := box18909_14_gram126_run32Rows.map Grid.ofRows
private theorem box18909_14_gram126_run32_eq : (box18909_14_gram126_run0.bind (run row18909Orientation.signs 9 0x428082964296985392538631823186508540)) = box18909_14_gram126_run32 := by decide +kernel

private theorem box18909_14_gram126_run : box18909_14_gram125_left.bind (run row18909Orientation.signs 41 0x42808296429698539253863182318650854081406395937575936392609264726172769165917251905140519231423150315321502121303210937561947593729371939253215361727691549153919231) = box18909_14_gram126_run32 :=
  run_from_eq row18909Orientation.signs 32 9 0x42808296429698539253863182318650854081406395937575936392609264726172769165917251905140519231423150315321502121303210937561947593729371939253215361727691549153919231 box18909_14_gram126_run0_eq (box18909_14_gram126_run32_eq)

def box18909_14_gram126 : Tree 12 := .close 41 0x42808296429698539253863182318650854081406395937575936392609264726172769165917251905140519231423150315321502121303210937561947593729371939253215361727691549153919231
private theorem box18909_14_gram126_checked : box18909_14_gram126.checkToFrom row18909Orientation.signs (fun _ => false) box18909_14_gram125_left = true :=
  Tree.checkToFrom_close_eq box18909_14_gram126_run (by decide +kernel)

private def box18909_14_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram125_right.bind (run row18909Orientation.signs 6 0x312021966194647261727491))).map Grid.toRows)
private def box18909_14_gram127_run0 : Option (Grid 12) := box18909_14_gram127_run0Rows.map Grid.ofRows
private theorem box18909_14_gram127_run0_eq : (box18909_14_gram125_right.bind (run row18909Orientation.signs 6 0x312021966194647261727491)) = box18909_14_gram127_run0 := by decide +kernel

private theorem box18909_14_gram127_run : box18909_14_gram125_right.bind (run row18909Orientation.signs 6 0x312021966194647261727491) = box18909_14_gram127_run0 :=
  box18909_14_gram127_run0_eq

def box18909_14_gram127 : Tree 12 := .close 6 0x312021966194647261727491
private theorem box18909_14_gram127_checked : box18909_14_gram127.checkToFrom row18909Orientation.signs (fun _ => false) box18909_14_gram125_right = true :=
  Tree.checkToFrom_close_eq box18909_14_gram127_run (by decide +kernel)

def box18909_14_gram125 : Tree 12 := .split 9 0x854142313210429643957293925372535491 1 9 (43118503340639) box18909_14_gram126 box18909_14_gram127
private theorem box18909_14_gram125_checked : box18909_14_gram125.checkToFrom row18909Orientation.signs (fun _ => false) box18909_14_gram124_left = true :=
  Tree.checkToFrom_split_eq box18909_14_gram125_run box18909_14_gram125_left_eq box18909_14_gram125_right_eq box18909_14_gram126_checked box18909_14_gram127_checked

private def box18909_14_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram124_right.bind (run row18909Orientation.signs 32 0x82968694985385328231854021303210829686945493985392532153539140518541983164954395549381439132659154915031432150212130531032104296649543955493925321536472617291327691659174915491539192314231432150212130531032104296439554937293719392537253215364726172913276917291923142314321502121305310321042967293925321536472617276917291923142315021213053103210429672939253215364726172729192314231503150212130321042964395729392532153649154915391923121303210))).map Grid.toRows)
private def box18909_14_gram128_run0 : Option (Grid 12) := box18909_14_gram128_run0Rows.map Grid.ofRows
private theorem box18909_14_gram128_run0_eq : (box18909_14_gram124_right.bind (run row18909Orientation.signs 32 0x82968694985385328231854021303210829686945493985392532153539140518541983164954395549381439132659154915031432150212130531032104296649543955493925321536472617291327691659174915491539192314231432150212130531032104296439554937293719392537253215364726172913276917291923142314321502121305310321042967293925321536472617276917291923142315021213053103210429672939253215364726172729192314231503150212130321042964395729392532153649154915391923121303210)) = box18909_14_gram128_run0 := by decide +kernel

private def box18909_14_gram128_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram128_run0.bind (run row18909Orientation.signs 32 0x829686949853853282318540213032108296869454939853925321535391405185419831649543955493814391326591549150314321502121305310321042966495439554939253215364726172913276916591749154915391923142314321502121305310321042964395549372937193925372532153647261729132769172919231423143215021213053103210429672939253215364726172))).map Grid.toRows)
private def box18909_14_gram128_run32 : Option (Grid 12) := box18909_14_gram128_run32Rows.map Grid.ofRows
private theorem box18909_14_gram128_run32_eq : (box18909_14_gram128_run0.bind (run row18909Orientation.signs 32 0x829686949853853282318540213032108296869454939853925321535391405185419831649543955493814391326591549150314321502121305310321042966495439554939253215364726172913276916591749154915391923142314321502121305310321042964395549372937193925372532153647261729132769172919231423143215021213053103210429672939253215364726172)) = box18909_14_gram128_run32 := by decide +kernel

private def box18909_14_gram128_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram128_run32.bind (run row18909Orientation.signs 32 0x8296869498538532823185402130321082968694549398539253215353914051854198316495439554938143913265915491503143215021213053103210429664954395549392532153647261729132769165917491549153919231))).map Grid.toRows)
private def box18909_14_gram128_run64 : Option (Grid 12) := box18909_14_gram128_run64Rows.map Grid.ofRows
private theorem box18909_14_gram128_run64_eq : (box18909_14_gram128_run32.bind (run row18909Orientation.signs 32 0x8296869498538532823185402130321082968694549398539253215353914051854198316495439554938143913265915491503143215021213053103210429664954395549392532153647261729132769165917491549153919231)) = box18909_14_gram128_run64 := by decide +kernel

private def box18909_14_gram128_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram128_run64.bind (run row18909Orientation.signs 14 0x82968694985385328231854021303210829686945493985392532153))).map Grid.toRows)
private def box18909_14_gram128_run96 : Option (Grid 12) := box18909_14_gram128_run96Rows.map Grid.ofRows
private theorem box18909_14_gram128_run96_eq : (box18909_14_gram128_run64.bind (run row18909Orientation.signs 14 0x82968694985385328231854021303210829686945493985392532153)) = box18909_14_gram128_run96 := by decide +kernel

private theorem box18909_14_gram128_run : box18909_14_gram124_right.bind (run row18909Orientation.signs 110 0x82968694985385328231854021303210829686945493985392532153539140518541983164954395549381439132659154915031432150212130531032104296649543955493925321536472617291327691659174915491539192314231432150212130531032104296439554937293719392537253215364726172913276917291923142314321502121305310321042967293925321536472617276917291923142315021213053103210429672939253215364726172729192314231503150212130321042964395729392532153649154915391923121303210) = box18909_14_gram128_run96 :=
  run_from_eq row18909Orientation.signs 32 78 0x82968694985385328231854021303210829686945493985392532153539140518541983164954395549381439132659154915031432150212130531032104296649543955493925321536472617291327691659174915491539192314231432150212130531032104296439554937293719392537253215364726172913276917291923142314321502121305310321042967293925321536472617276917291923142315021213053103210429672939253215364726172729192314231503150212130321042964395729392532153649154915391923121303210 box18909_14_gram128_run0_eq (run_from_eq row18909Orientation.signs 32 46 0x829686949853853282318540213032108296869454939853925321535391405185419831649543955493814391326591549150314321502121305310321042966495439554939253215364726172913276916591749154915391923142314321502121305310321042964395549372937193925372532153647261729132769172919231423143215021213053103210429672939253215364726172 box18909_14_gram128_run32_eq (run_from_eq row18909Orientation.signs 32 14 0x8296869498538532823185402130321082968694549398539253215353914051854198316495439554938143913265915491503143215021213053103210429664954395549392532153647261729132769165917491549153919231 box18909_14_gram128_run64_eq (box18909_14_gram128_run96_eq)))

def box18909_14_gram128 : Tree 12 := .close 110 0x82968694985385328231854021303210829686945493985392532153539140518541983164954395549381439132659154915031432150212130531032104296649543955493925321536472617291327691659174915491539192314231432150212130531032104296439554937293719392537253215364726172913276917291923142314321502121305310321042967293925321536472617276917291923142315021213053103210429672939253215364726172729192314231503150212130321042964395729392532153649154915391923121303210
private theorem box18909_14_gram128_checked : box18909_14_gram128.checkToFrom row18909Orientation.signs (fun _ => false) box18909_14_gram124_right = true :=
  Tree.checkToFrom_close_eq box18909_14_gram128_run (by decide +kernel)

def box18909_14_gram124 : Tree 12 := .split 31 0x2153617276912130321021536172769121303210619376537253215363927491923163907230213032107193709392532153605253919031502121303210 5 9 (20827598511102) box18909_14_gram125 box18909_14_gram128
private theorem box18909_14_gram124_checked : box18909_14_gram124.checkToFrom row18909Orientation.signs (fun _ => false) box18909_14_gram114_right = true :=
  Tree.checkToFrom_split_eq box18909_14_gram124_run box18909_14_gram124_left_eq box18909_14_gram124_right_eq box18909_14_gram125_checked box18909_14_gram128_checked

def box18909_14_gram114 : Tree 12 := .split 3 0x619421535391 3 9 (-47098620125983) box18909_14_gram115 box18909_14_gram124
private theorem box18909_14_gram114_checked : box18909_14_gram114.checkToFrom row18909Orientation.signs (fun _ => false) box18909_14_gram113_left = true :=
  Tree.checkToFrom_split_eq box18909_14_gram114_run box18909_14_gram114_left_eq box18909_14_gram114_right_eq box18909_14_gram115_checked box18909_14_gram124_checked

private def box18909_14_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram113_right.bind (run row18909Orientation.signs 4 0x4395215354915391))).map Grid.toRows)
private def box18909_14_gram129_run0 : Option (Grid 12) := box18909_14_gram129_run0Rows.map Grid.ofRows
private theorem box18909_14_gram129_run0_eq : (box18909_14_gram113_right.bind (run row18909Orientation.signs 4 0x4395215354915391)) = box18909_14_gram129_run0 := by decide +kernel

private theorem box18909_14_gram129_run : box18909_14_gram113_right.bind (run row18909Orientation.signs 4 0x4395215354915391) = box18909_14_gram129_run0 :=
  box18909_14_gram129_run0_eq

private def box18909_14_gram129_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram129_run0 0 0 3 9 (-47098620125983) false).map Grid.toRows)
private def box18909_14_gram129_left : Option (Grid 12) := box18909_14_gram129_leftRows.map Grid.ofRows
private theorem box18909_14_gram129_left_eq : splitChild? row18909Orientation.signs box18909_14_gram129_run0 0 0 3 9 (-47098620125983) false = box18909_14_gram129_left := by decide +kernel

private def box18909_14_gram129_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram129_run0 0 0 3 9 (-47098620125983) true).map Grid.toRows)
private def box18909_14_gram129_right : Option (Grid 12) := box18909_14_gram129_rightRows.map Grid.ofRows
private theorem box18909_14_gram129_right_eq : splitChild? row18909Orientation.signs box18909_14_gram129_run0 0 0 3 9 (-47098620125983) true = box18909_14_gram129_right := by decide +kernel

private def box18909_14_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram129_left.bind (run row18909Orientation.signs 18 0x215321303210215321303210215321303210215360529051503121303210215353914391))).map Grid.toRows)
private def box18909_14_gram130_run0 : Option (Grid 12) := box18909_14_gram130_run0Rows.map Grid.ofRows
private theorem box18909_14_gram130_run0_eq : (box18909_14_gram129_left.bind (run row18909Orientation.signs 18 0x215321303210215321303210215321303210215360529051503121303210215353914391)) = box18909_14_gram130_run0 := by decide +kernel

private theorem box18909_14_gram130_run : box18909_14_gram129_left.bind (run row18909Orientation.signs 18 0x215321303210215321303210215321303210215360529051503121303210215353914391) = box18909_14_gram130_run0 :=
  box18909_14_gram130_run0_eq

private def box18909_14_gram130_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram130_run0 0 0 5 9 (20827598511102) false).map Grid.toRows)
private def box18909_14_gram130_left : Option (Grid 12) := box18909_14_gram130_leftRows.map Grid.ofRows
private theorem box18909_14_gram130_left_eq : splitChild? row18909Orientation.signs box18909_14_gram130_run0 0 0 5 9 (20827598511102) false = box18909_14_gram130_left := by decide +kernel

private def box18909_14_gram130_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram130_run0 0 0 5 9 (20827598511102) true).map Grid.toRows)
private def box18909_14_gram130_right : Option (Grid 12) := box18909_14_gram130_rightRows.map Grid.ofRows
private theorem box18909_14_gram130_right_eq : splitChild? row18909Orientation.signs box18909_14_gram130_run0 0 0 5 9 (20827598511102) true = box18909_14_gram130_right := by decide +kernel

private def box18909_14_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram130_left.bind (run row18909Orientation.signs 22 0x2196619591656594619492636453635261526532639121303210659461946593649321536392639092535391))).map Grid.toRows)
private def box18909_14_gram131_run0 : Option (Grid 12) := box18909_14_gram131_run0Rows.map Grid.ofRows
private theorem box18909_14_gram131_run0_eq : (box18909_14_gram130_left.bind (run row18909Orientation.signs 22 0x2196619591656594619492636453635261526532639121303210659461946593649321536392639092535391)) = box18909_14_gram131_run0 := by decide +kernel

private theorem box18909_14_gram131_run : box18909_14_gram130_left.bind (run row18909Orientation.signs 22 0x2196619591656594619492636453635261526532639121303210659461946593649321536392639092535391) = box18909_14_gram131_run0 :=
  box18909_14_gram131_run0_eq

def box18909_14_gram131 : Tree 12 := .close 22 0x2196619591656594619492636453635261526532639121303210659461946593649321536392639092535391
private theorem box18909_14_gram131_checked : box18909_14_gram131.checkToFrom row18909Orientation.signs (fun _ => false) box18909_14_gram130_left = true :=
  Tree.checkToFrom_close_eq box18909_14_gram131_run (by decide +kernel)

private def box18909_14_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram130_right.bind (run row18909Orientation.signs 26 0x63212130321021966395619565946194645363526532659163916194659364936193639263903210925321535491905121303210))).map Grid.toRows)
private def box18909_14_gram132_run0 : Option (Grid 12) := box18909_14_gram132_run0Rows.map Grid.ofRows
private theorem box18909_14_gram132_run0_eq : (box18909_14_gram130_right.bind (run row18909Orientation.signs 26 0x63212130321021966395619565946194645363526532659163916194659364936193639263903210925321535491905121303210)) = box18909_14_gram132_run0 := by decide +kernel

private theorem box18909_14_gram132_run : box18909_14_gram130_right.bind (run row18909Orientation.signs 26 0x63212130321021966395619565946194645363526532659163916194659364936193639263903210925321535491905121303210) = box18909_14_gram132_run0 :=
  box18909_14_gram132_run0_eq

def box18909_14_gram132 : Tree 12 := .close 26 0x63212130321021966395619565946194645363526532659163916194659364936193639263903210925321535491905121303210
private theorem box18909_14_gram132_checked : box18909_14_gram132.checkToFrom row18909Orientation.signs (fun _ => false) box18909_14_gram130_right = true :=
  Tree.checkToFrom_close_eq box18909_14_gram132_run (by decide +kernel)

def box18909_14_gram130 : Tree 12 := .split 18 0x215321303210215321303210215321303210215360529051503121303210215353914391 5 9 (20827598511102) box18909_14_gram131 box18909_14_gram132
private theorem box18909_14_gram130_checked : box18909_14_gram130.checkToFrom row18909Orientation.signs (fun _ => false) box18909_14_gram129_left = true :=
  Tree.checkToFrom_split_eq box18909_14_gram130_run box18909_14_gram130_left_eq box18909_14_gram130_right_eq box18909_14_gram131_checked box18909_14_gram132_checked

private def box18909_14_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram129_right.bind (run row18909Orientation.signs 9 0x639060923210925321534391903121303210))).map Grid.toRows)
private def box18909_14_gram133_run0 : Option (Grid 12) := box18909_14_gram133_run0Rows.map Grid.ofRows
private theorem box18909_14_gram133_run0_eq : (box18909_14_gram129_right.bind (run row18909Orientation.signs 9 0x639060923210925321534391903121303210)) = box18909_14_gram133_run0 := by decide +kernel

private theorem box18909_14_gram133_run : box18909_14_gram129_right.bind (run row18909Orientation.signs 9 0x639060923210925321534391903121303210) = box18909_14_gram133_run0 :=
  box18909_14_gram133_run0_eq

private def box18909_14_gram133_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram133_run0 0 0 5 9 (20827598511102) false).map Grid.toRows)
private def box18909_14_gram133_left : Option (Grid 12) := box18909_14_gram133_leftRows.map Grid.ofRows
private theorem box18909_14_gram133_left_eq : splitChild? row18909Orientation.signs box18909_14_gram133_run0 0 0 5 9 (20827598511102) false = box18909_14_gram133_left := by decide +kernel

private def box18909_14_gram133_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram133_run0 0 0 5 9 (20827598511102) true).map Grid.toRows)
private def box18909_14_gram133_right : Option (Grid 12) := box18909_14_gram133_rightRows.map Grid.ofRows
private theorem box18909_14_gram133_right_eq : splitChild? row18909Orientation.signs box18909_14_gram133_run0 0 0 5 9 (20827598511102) true = box18909_14_gram133_right := by decide +kernel

private def box18909_14_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram133_left.bind (run row18909Orientation.signs 32 0x21966195916592636532659163912130321021966194659364936193925363522130321093756594659364932153639253915471213032107195937575939253215354915391))).map Grid.toRows)
private def box18909_14_gram134_run0 : Option (Grid 12) := box18909_14_gram134_run0Rows.map Grid.ofRows
private theorem box18909_14_gram134_run0_eq : (box18909_14_gram133_left.bind (run row18909Orientation.signs 32 0x21966195916592636532659163912130321021966194659364936193925363522130321093756594659364932153639253915471213032107195937575939253215354915391)) = box18909_14_gram134_run0 := by decide +kernel

private def box18909_14_gram134_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram134_run0.bind (run row18909Orientation.signs 3 0x219661959165))).map Grid.toRows)
private def box18909_14_gram134_run32 : Option (Grid 12) := box18909_14_gram134_run32Rows.map Grid.ofRows
private theorem box18909_14_gram134_run32_eq : (box18909_14_gram134_run0.bind (run row18909Orientation.signs 3 0x219661959165)) = box18909_14_gram134_run32 := by decide +kernel

private theorem box18909_14_gram134_run : box18909_14_gram133_left.bind (run row18909Orientation.signs 35 0x21966195916592636532659163912130321021966194659364936193925363522130321093756594659364932153639253915471213032107195937575939253215354915391) = box18909_14_gram134_run32 :=
  run_from_eq row18909Orientation.signs 32 3 0x21966195916592636532659163912130321021966194659364936193925363522130321093756594659364932153639253915471213032107195937575939253215354915391 box18909_14_gram134_run0_eq (box18909_14_gram134_run32_eq)

def box18909_14_gram134 : Tree 12 := .close 35 0x21966195916592636532659163912130321021966194659364936193925363522130321093756594659364932153639253915471213032107195937575939253215354915391
private theorem box18909_14_gram134_checked : box18909_14_gram134.checkToFrom row18909Orientation.signs (fun _ => false) box18909_14_gram133_left = true :=
  Tree.checkToFrom_close_eq box18909_14_gram134_run (by decide +kernel)

private def box18909_14_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram133_right.bind (run row18909Orientation.signs 8 0x76936194649361936392659372939253))).map Grid.toRows)
private def box18909_14_gram135_run0 : Option (Grid 12) := box18909_14_gram135_run0Rows.map Grid.ofRows
private theorem box18909_14_gram135_run0_eq : (box18909_14_gram133_right.bind (run row18909Orientation.signs 8 0x76936194649361936392659372939253)) = box18909_14_gram135_run0 := by decide +kernel

private theorem box18909_14_gram135_run : box18909_14_gram133_right.bind (run row18909Orientation.signs 8 0x76936194649361936392659372939253) = box18909_14_gram135_run0 :=
  box18909_14_gram135_run0_eq

private def box18909_14_gram135_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram135_run0 0 0 1 9 (71798785504497) false).map Grid.toRows)
private def box18909_14_gram135_left : Option (Grid 12) := box18909_14_gram135_leftRows.map Grid.ofRows
private theorem box18909_14_gram135_left_eq : splitChild? row18909Orientation.signs box18909_14_gram135_run0 0 0 1 9 (71798785504497) false = box18909_14_gram135_left := by decide +kernel

private def box18909_14_gram135_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram135_run0 0 0 1 9 (71798785504497) true).map Grid.toRows)
private def box18909_14_gram135_right : Option (Grid 12) := box18909_14_gram135_rightRows.map Grid.ofRows
private theorem box18909_14_gram135_right_eq : splitChild? row18909Orientation.signs box18909_14_gram135_run0 0 0 1 9 (71798785504497) true = box18909_14_gram135_right := by decide +kernel

private def box18909_14_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram135_left.bind (run row18909Orientation.signs 17 0x61526532639121303210219665946194649392536172635276916591549153914391))).map Grid.toRows)
private def box18909_14_gram136_run0 : Option (Grid 12) := box18909_14_gram136_run0Rows.map Grid.ofRows
private theorem box18909_14_gram136_run0_eq : (box18909_14_gram135_left.bind (run row18909Orientation.signs 17 0x61526532639121303210219665946194649392536172635276916591549153914391)) = box18909_14_gram136_run0 := by decide +kernel

private theorem box18909_14_gram136_run : box18909_14_gram135_left.bind (run row18909Orientation.signs 17 0x61526532639121303210219665946194649392536172635276916591549153914391) = box18909_14_gram136_run0 :=
  box18909_14_gram136_run0_eq

def box18909_14_gram136 : Tree 12 := .close 17 0x61526532639121303210219665946194649392536172635276916591549153914391
private theorem box18909_14_gram136_checked : box18909_14_gram136.checkToFrom row18909Orientation.signs (fun _ => false) box18909_14_gram135_left = true :=
  Tree.checkToFrom_close_eq box18909_14_gram136_run (by decide +kernel)

private def box18909_14_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram135_right.bind (run row18909Orientation.signs 20 0x72919261726176317621632121303210219671956194759364936193925372536352659153914391))).map Grid.toRows)
private def box18909_14_gram137_run0 : Option (Grid 12) := box18909_14_gram137_run0Rows.map Grid.ofRows
private theorem box18909_14_gram137_run0_eq : (box18909_14_gram135_right.bind (run row18909Orientation.signs 20 0x72919261726176317621632121303210219671956194759364936193925372536352659153914391)) = box18909_14_gram137_run0 := by decide +kernel

private theorem box18909_14_gram137_run : box18909_14_gram135_right.bind (run row18909Orientation.signs 20 0x72919261726176317621632121303210219671956194759364936193925372536352659153914391) = box18909_14_gram137_run0 :=
  box18909_14_gram137_run0_eq

def box18909_14_gram137 : Tree 12 := .close 20 0x72919261726176317621632121303210219671956194759364936193925372536352659153914391
private theorem box18909_14_gram137_checked : box18909_14_gram137.checkToFrom row18909Orientation.signs (fun _ => false) box18909_14_gram135_right = true :=
  Tree.checkToFrom_close_eq box18909_14_gram137_run (by decide +kernel)

def box18909_14_gram135 : Tree 12 := .split 8 0x76936194649361936392659372939253 1 9 (71798785504497) box18909_14_gram136 box18909_14_gram137
private theorem box18909_14_gram135_checked : box18909_14_gram135.checkToFrom row18909Orientation.signs (fun _ => false) box18909_14_gram133_right = true :=
  Tree.checkToFrom_split_eq box18909_14_gram135_run box18909_14_gram135_left_eq box18909_14_gram135_right_eq box18909_14_gram136_checked box18909_14_gram137_checked

def box18909_14_gram133 : Tree 12 := .split 9 0x639060923210925321534391903121303210 5 9 (20827598511102) box18909_14_gram134 box18909_14_gram135
private theorem box18909_14_gram133_checked : box18909_14_gram133.checkToFrom row18909Orientation.signs (fun _ => false) box18909_14_gram129_right = true :=
  Tree.checkToFrom_split_eq box18909_14_gram133_run box18909_14_gram133_left_eq box18909_14_gram133_right_eq box18909_14_gram134_checked box18909_14_gram135_checked

def box18909_14_gram129 : Tree 12 := .split 4 0x4395215354915391 3 9 (-47098620125983) box18909_14_gram130 box18909_14_gram133
private theorem box18909_14_gram129_checked : box18909_14_gram129.checkToFrom row18909Orientation.signs (fun _ => false) box18909_14_gram113_right = true :=
  Tree.checkToFrom_split_eq box18909_14_gram129_run box18909_14_gram129_left_eq box18909_14_gram129_right_eq box18909_14_gram130_checked box18909_14_gram133_checked

def box18909_14_gram113 : Tree 12 := .split 1 0x9051 1 9 (57458644422568) box18909_14_gram114 box18909_14_gram129
theorem box18909_14_gram113_checked : box18909_14_gram113.checkToFrom row18909Orientation.signs (fun _ => false) box18909_14_gram112_left = true :=
  Tree.checkToFrom_split_eq box18909_14_gram113_run box18909_14_gram113_left_eq box18909_14_gram113_right_eq box18909_14_gram114_checked box18909_14_gram129_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
