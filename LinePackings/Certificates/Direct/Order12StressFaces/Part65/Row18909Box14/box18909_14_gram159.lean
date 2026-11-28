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
private theorem box18909_14_gram159_run : box18909_14_gram57_right.bind (run row18909Orientation.signs 0 0x0) = box18909_14_gram57_right :=
  run_from_zero row18909Orientation.signs 0 box18909_14_gram57_right

private def box18909_14_gram159_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram57_right 0 0 5 9 (37609214688229) false).map Grid.toRows)
private def box18909_14_gram159_left : Option (Grid 12) := box18909_14_gram159_leftRows.map Grid.ofRows
private theorem box18909_14_gram159_left_eq : splitChild? row18909Orientation.signs box18909_14_gram57_right 0 0 5 9 (37609214688229) false = box18909_14_gram159_left := by decide +kernel

private def box18909_14_gram159_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram57_right 0 0 5 9 (37609214688229) true).map Grid.toRows)
private def box18909_14_gram159_right : Option (Grid 12) := box18909_14_gram159_rightRows.map Grid.ofRows
private theorem box18909_14_gram159_right_eq : splitChild? row18909Orientation.signs box18909_14_gram57_right 0 0 5 9 (37609214688229) true = box18909_14_gram159_right := by decide +kernel

private def box18909_14_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram159_left.bind (run row18909Orientation.signs 11 0x50319175925321537591539154719175759191539351))).map Grid.toRows)
private def box18909_14_gram160_run0 : Option (Grid 12) := box18909_14_gram160_run0Rows.map Grid.ofRows
private theorem box18909_14_gram160_run0_eq : (box18909_14_gram159_left.bind (run row18909Orientation.signs 11 0x50319175925321537591539154719175759191539351)) = box18909_14_gram160_run0 := by decide +kernel

private theorem box18909_14_gram160_run : box18909_14_gram159_left.bind (run row18909Orientation.signs 11 0x50319175925321537591539154719175759191539351) = box18909_14_gram160_run0 :=
  box18909_14_gram160_run0_eq

private def box18909_14_gram160_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram160_run0 0 0 5 9 (20827598511102) false).map Grid.toRows)
private def box18909_14_gram160_left : Option (Grid 12) := box18909_14_gram160_leftRows.map Grid.ofRows
private theorem box18909_14_gram160_left_eq : splitChild? row18909Orientation.signs box18909_14_gram160_run0 0 0 5 9 (20827598511102) false = box18909_14_gram160_left := by decide +kernel

private def box18909_14_gram160_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram160_run0 0 0 5 9 (20827598511102) true).map Grid.toRows)
private def box18909_14_gram160_right : Option (Grid 12) := box18909_14_gram160_rightRows.map Grid.ofRows
private theorem box18909_14_gram160_right_eq : splitChild? row18909Orientation.signs box18909_14_gram160_run0 0 0 5 9 (20827598511102) true = box18909_14_gram160_right := by decide +kernel

private def box18909_14_gram161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram160_left.bind (run row18909Orientation.signs 5 0x95315397937553919351))).map Grid.toRows)
private def box18909_14_gram161_run0 : Option (Grid 12) := box18909_14_gram161_run0Rows.map Grid.ofRows
private theorem box18909_14_gram161_run0_eq : (box18909_14_gram160_left.bind (run row18909Orientation.signs 5 0x95315397937553919351)) = box18909_14_gram161_run0 := by decide +kernel

private theorem box18909_14_gram161_run : box18909_14_gram160_left.bind (run row18909Orientation.signs 5 0x95315397937553919351) = box18909_14_gram161_run0 :=
  box18909_14_gram161_run0_eq

def box18909_14_gram161 : Tree 12 := .close 5 0x95315397937553919351
private theorem box18909_14_gram161_checked : box18909_14_gram161.checkToFrom row18909Orientation.signs (fun _ => false) box18909_14_gram160_left = true :=
  Tree.checkToFrom_close_eq box18909_14_gram161_run (by decide +kernel)

private def box18909_14_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram160_right.bind (run row18909Orientation.signs 29 0x21656594619461932163645363526152653263913210659461946593649363925471639021303210439571959253215360925491905121303210))).map Grid.toRows)
private def box18909_14_gram162_run0 : Option (Grid 12) := box18909_14_gram162_run0Rows.map Grid.ofRows
private theorem box18909_14_gram162_run0_eq : (box18909_14_gram160_right.bind (run row18909Orientation.signs 29 0x21656594619461932163645363526152653263913210659461946593649363925471639021303210439571959253215360925491905121303210)) = box18909_14_gram162_run0 := by decide +kernel

private theorem box18909_14_gram162_run : box18909_14_gram160_right.bind (run row18909Orientation.signs 29 0x21656594619461932163645363526152653263913210659461946593649363925471639021303210439571959253215360925491905121303210) = box18909_14_gram162_run0 :=
  box18909_14_gram162_run0_eq

def box18909_14_gram162 : Tree 12 := .close 29 0x21656594619461932163645363526152653263913210659461946593649363925471639021303210439571959253215360925491905121303210
private theorem box18909_14_gram162_checked : box18909_14_gram162.checkToFrom row18909Orientation.signs (fun _ => false) box18909_14_gram160_right = true :=
  Tree.checkToFrom_close_eq box18909_14_gram162_run (by decide +kernel)

def box18909_14_gram160 : Tree 12 := .split 11 0x50319175925321537591539154719175759191539351 5 9 (20827598511102) box18909_14_gram161 box18909_14_gram162
private theorem box18909_14_gram160_checked : box18909_14_gram160.checkToFrom row18909Orientation.signs (fun _ => false) box18909_14_gram159_left = true :=
  Tree.checkToFrom_split_eq box18909_14_gram160_run box18909_14_gram160_left_eq box18909_14_gram160_right_eq box18909_14_gram161_checked box18909_14_gram162_checked

private def box18909_14_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram159_right.bind (run row18909Orientation.signs 5 0x91747495759154919174))).map Grid.toRows)
private def box18909_14_gram163_run0 : Option (Grid 12) := box18909_14_gram163_run0Rows.map Grid.ofRows
private theorem box18909_14_gram163_run0_eq : (box18909_14_gram159_right.bind (run row18909Orientation.signs 5 0x91747495759154919174)) = box18909_14_gram163_run0 := by decide +kernel

private theorem box18909_14_gram163_run : box18909_14_gram159_right.bind (run row18909Orientation.signs 5 0x91747495759154919174) = box18909_14_gram163_run0 :=
  box18909_14_gram163_run0_eq

private def box18909_14_gram163_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram163_run0 0 0 3 9 (-56144364648976) false).map Grid.toRows)
private def box18909_14_gram163_left : Option (Grid 12) := box18909_14_gram163_leftRows.map Grid.ofRows
private theorem box18909_14_gram163_left_eq : splitChild? row18909Orientation.signs box18909_14_gram163_run0 0 0 3 9 (-56144364648976) false = box18909_14_gram163_left := by decide +kernel

private def box18909_14_gram163_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram163_run0 0 0 3 9 (-56144364648976) true).map Grid.toRows)
private def box18909_14_gram163_right : Option (Grid 12) := box18909_14_gram163_rightRows.map Grid.ofRows
private theorem box18909_14_gram163_right_eq : splitChild? row18909Orientation.signs box18909_14_gram163_run0 0 0 3 9 (-56144364648976) true = box18909_14_gram163_right := by decide +kernel

private def box18909_14_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram163_left.bind (run row18909Orientation.signs 19 0x6593639021536052659390519031503163909174605253919351905150317495759154915391))).map Grid.toRows)
private def box18909_14_gram164_run0 : Option (Grid 12) := box18909_14_gram164_run0Rows.map Grid.ofRows
private theorem box18909_14_gram164_run0_eq : (box18909_14_gram163_left.bind (run row18909Orientation.signs 19 0x6593639021536052659390519031503163909174605253919351905150317495759154915391)) = box18909_14_gram164_run0 := by decide +kernel

private theorem box18909_14_gram164_run : box18909_14_gram163_left.bind (run row18909Orientation.signs 19 0x6593639021536052659390519031503163909174605253919351905150317495759154915391) = box18909_14_gram164_run0 :=
  box18909_14_gram164_run0_eq

private def box18909_14_gram164_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram164_run0 0 0 1 9 (109077409506546) false).map Grid.toRows)
private def box18909_14_gram164_left : Option (Grid 12) := box18909_14_gram164_leftRows.map Grid.ofRows
private theorem box18909_14_gram164_left_eq : splitChild? row18909Orientation.signs box18909_14_gram164_run0 0 0 1 9 (109077409506546) false = box18909_14_gram164_left := by decide +kernel

private def box18909_14_gram164_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram164_run0 0 0 1 9 (109077409506546) true).map Grid.toRows)
private def box18909_14_gram164_right : Option (Grid 12) := box18909_14_gram164_rightRows.map Grid.ofRows
private theorem box18909_14_gram164_right_eq : splitChild? row18909Orientation.signs box18909_14_gram164_run0 0 0 1 9 (109077409506546) true = box18909_14_gram164_right := by decide +kernel

private def box18909_14_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram164_left.bind (run row18909Orientation.signs 32 0x50626591605165946194645361526532639163902130321061946493215360525031639021303210659321536052539154319031639021303210659321536052935143516390213032106593215360525491539143919051903121303210))).map Grid.toRows)
private def box18909_14_gram165_run0 : Option (Grid 12) := box18909_14_gram165_run0Rows.map Grid.ofRows
private theorem box18909_14_gram165_run0_eq : (box18909_14_gram164_left.bind (run row18909Orientation.signs 32 0x50626591605165946194645361526532639163902130321061946493215360525031639021303210659321536052539154319031639021303210659321536052935143516390213032106593215360525491539143919051903121303210)) = box18909_14_gram165_run0 := by decide +kernel

private def box18909_14_gram165_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram165_run0.bind (run row18909Orientation.signs 15 0x506265916051659461946453615265326391639021303210619464932153))).map Grid.toRows)
private def box18909_14_gram165_run32 : Option (Grid 12) := box18909_14_gram165_run32Rows.map Grid.ofRows
private theorem box18909_14_gram165_run32_eq : (box18909_14_gram165_run0.bind (run row18909Orientation.signs 15 0x506265916051659461946453615265326391639021303210619464932153)) = box18909_14_gram165_run32 := by decide +kernel

private theorem box18909_14_gram165_run : box18909_14_gram164_left.bind (run row18909Orientation.signs 47 0x50626591605165946194645361526532639163902130321061946493215360525031639021303210659321536052539154319031639021303210659321536052935143516390213032106593215360525491539143919051903121303210) = box18909_14_gram165_run32 :=
  run_from_eq row18909Orientation.signs 32 15 0x50626591605165946194645361526532639163902130321061946493215360525031639021303210659321536052539154319031639021303210659321536052935143516390213032106593215360525491539143919051903121303210 box18909_14_gram165_run0_eq (box18909_14_gram165_run32_eq)

def box18909_14_gram165 : Tree 12 := .close 47 0x50626591605165946194645361526532639163902130321061946493215360525031639021303210659321536052539154319031639021303210659321536052935143516390213032106593215360525491539143919051903121303210
private theorem box18909_14_gram165_checked : box18909_14_gram165.checkToFrom row18909Orientation.signs (fun _ => false) box18909_14_gram164_left = true :=
  Tree.checkToFrom_close_eq box18909_14_gram165_run (by decide +kernel)

private def box18909_14_gram166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram164_right.bind (run row18909Orientation.signs 1 0x9531))).map Grid.toRows)
private def box18909_14_gram166_run0 : Option (Grid 12) := box18909_14_gram166_run0Rows.map Grid.ofRows
private theorem box18909_14_gram166_run0_eq : (box18909_14_gram164_right.bind (run row18909Orientation.signs 1 0x9531)) = box18909_14_gram166_run0 := by decide +kernel

private theorem box18909_14_gram166_run : box18909_14_gram164_right.bind (run row18909Orientation.signs 1 0x9531) = box18909_14_gram166_run0 :=
  box18909_14_gram166_run0_eq

def box18909_14_gram166 : Tree 12 := .close 1 0x9531
private theorem box18909_14_gram166_checked : box18909_14_gram166.checkToFrom row18909Orientation.signs (fun _ => false) box18909_14_gram164_right = true :=
  Tree.checkToFrom_close_eq box18909_14_gram166_run (by decide +kernel)

def box18909_14_gram164 : Tree 12 := .split 19 0x6593639021536052659390519031503163909174605253919351905150317495759154915391 1 9 (109077409506546) box18909_14_gram165 box18909_14_gram166
private theorem box18909_14_gram164_checked : box18909_14_gram164.checkToFrom row18909Orientation.signs (fun _ => false) box18909_14_gram163_left = true :=
  Tree.checkToFrom_split_eq box18909_14_gram164_run box18909_14_gram164_left_eq box18909_14_gram164_right_eq box18909_14_gram165_checked box18909_14_gram166_checked

private def box18909_14_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram163_right.bind (run row18909Orientation.signs 1 0x4395))).map Grid.toRows)
private def box18909_14_gram167_run0 : Option (Grid 12) := box18909_14_gram167_run0Rows.map Grid.ofRows
private theorem box18909_14_gram167_run0_eq : (box18909_14_gram163_right.bind (run row18909Orientation.signs 1 0x4395)) = box18909_14_gram167_run0 := by decide +kernel

private theorem box18909_14_gram167_run : box18909_14_gram163_right.bind (run row18909Orientation.signs 1 0x4395) = box18909_14_gram167_run0 :=
  box18909_14_gram167_run0_eq

private def box18909_14_gram167_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram167_run0 0 0 1 9 (109077409506546) false).map Grid.toRows)
private def box18909_14_gram167_left : Option (Grid 12) := box18909_14_gram167_leftRows.map Grid.ofRows
private theorem box18909_14_gram167_left_eq : splitChild? row18909Orientation.signs box18909_14_gram167_run0 0 0 1 9 (109077409506546) false = box18909_14_gram167_left := by decide +kernel

private def box18909_14_gram167_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram167_run0 0 0 1 9 (109077409506546) true).map Grid.toRows)
private def box18909_14_gram167_right : Option (Grid 12) := box18909_14_gram167_rightRows.map Grid.ofRows
private theorem box18909_14_gram167_right_eq : splitChild? row18909Orientation.signs box18909_14_gram167_run0 0 0 1 9 (109077409506546) true = box18909_14_gram167_right := by decide +kernel

private def box18909_14_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram167_left.bind (run row18909Orientation.signs 5 0x21303210215353914391))).map Grid.toRows)
private def box18909_14_gram168_run0 : Option (Grid 12) := box18909_14_gram168_run0Rows.map Grid.ofRows
private theorem box18909_14_gram168_run0_eq : (box18909_14_gram167_left.bind (run row18909Orientation.signs 5 0x21303210215353914391)) = box18909_14_gram168_run0 := by decide +kernel

private theorem box18909_14_gram168_run : box18909_14_gram167_left.bind (run row18909Orientation.signs 5 0x21303210215353914391) = box18909_14_gram168_run0 :=
  box18909_14_gram168_run0_eq

private def box18909_14_gram168_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram168_run0 0 0 5 9 (54390830865356) false).map Grid.toRows)
private def box18909_14_gram168_left : Option (Grid 12) := box18909_14_gram168_leftRows.map Grid.ofRows
private theorem box18909_14_gram168_left_eq : splitChild? row18909Orientation.signs box18909_14_gram168_run0 0 0 5 9 (54390830865356) false = box18909_14_gram168_left := by decide +kernel

private def box18909_14_gram168_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram168_run0 0 0 5 9 (54390830865356) true).map Grid.toRows)
private def box18909_14_gram168_right : Option (Grid 12) := box18909_14_gram168_rightRows.map Grid.ofRows
private theorem box18909_14_gram168_right_eq : splitChild? row18909Orientation.signs box18909_14_gram168_run0 0 0 5 9 (54390830865356) true = box18909_14_gram168_right := by decide +kernel

private def box18909_14_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram168_left.bind (run row18909Orientation.signs 21 0x916565946194645361526532659163913210619465936493619321536392639060929051925354915391))).map Grid.toRows)
private def box18909_14_gram169_run0 : Option (Grid 12) := box18909_14_gram169_run0Rows.map Grid.ofRows
private theorem box18909_14_gram169_run0_eq : (box18909_14_gram168_left.bind (run row18909Orientation.signs 21 0x916565946194645361526532659163913210619465936493619321536392639060929051925354915391)) = box18909_14_gram169_run0 := by decide +kernel

private theorem box18909_14_gram169_run : box18909_14_gram168_left.bind (run row18909Orientation.signs 21 0x916565946194645361526532659163913210619465936493619321536392639060929051925354915391) = box18909_14_gram169_run0 :=
  box18909_14_gram169_run0_eq

def box18909_14_gram169 : Tree 12 := .close 21 0x916565946194645361526532659163913210619465936493619321536392639060929051925354915391
private theorem box18909_14_gram169_checked : box18909_14_gram169.checkToFrom row18909Orientation.signs (fun _ => false) box18909_14_gram168_left = true :=
  Tree.checkToFrom_close_eq box18909_14_gram169_run (by decide +kernel)

private def box18909_14_gram170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram168_right.bind (run row18909Orientation.signs 32 0x21656594619421949263645392536352615265326591639142312130321042962196619492636453615265326391619464536532639161946593649363926390925360923210925321535491905121303210))).map Grid.toRows)
private def box18909_14_gram170_run0 : Option (Grid 12) := box18909_14_gram170_run0Rows.map Grid.ofRows
private theorem box18909_14_gram170_run0_eq : (box18909_14_gram168_right.bind (run row18909Orientation.signs 32 0x21656594619421949263645392536352615265326591639142312130321042962196619492636453615265326391619464536532639161946593649363926390925360923210925321535491905121303210)) = box18909_14_gram170_run0 := by decide +kernel

private def box18909_14_gram170_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram170_run0.bind (run row18909Orientation.signs 9 0x216565946194219492636453925363526152))).map Grid.toRows)
private def box18909_14_gram170_run32 : Option (Grid 12) := box18909_14_gram170_run32Rows.map Grid.ofRows
private theorem box18909_14_gram170_run32_eq : (box18909_14_gram170_run0.bind (run row18909Orientation.signs 9 0x216565946194219492636453925363526152)) = box18909_14_gram170_run32 := by decide +kernel

private theorem box18909_14_gram170_run : box18909_14_gram168_right.bind (run row18909Orientation.signs 41 0x21656594619421949263645392536352615265326591639142312130321042962196619492636453615265326391619464536532639161946593649363926390925360923210925321535491905121303210) = box18909_14_gram170_run32 :=
  run_from_eq row18909Orientation.signs 32 9 0x21656594619421949263645392536352615265326591639142312130321042962196619492636453615265326391619464536532639161946593649363926390925360923210925321535491905121303210 box18909_14_gram170_run0_eq (box18909_14_gram170_run32_eq)

def box18909_14_gram170 : Tree 12 := .close 41 0x21656594619421949263645392536352615265326591639142312130321042962196619492636453615265326391619464536532639161946593649363926390925360923210925321535491905121303210
private theorem box18909_14_gram170_checked : box18909_14_gram170.checkToFrom row18909Orientation.signs (fun _ => false) box18909_14_gram168_right = true :=
  Tree.checkToFrom_close_eq box18909_14_gram170_run (by decide +kernel)

def box18909_14_gram168 : Tree 12 := .split 5 0x21303210215353914391 5 9 (54390830865356) box18909_14_gram169 box18909_14_gram170
private theorem box18909_14_gram168_checked : box18909_14_gram168.checkToFrom row18909Orientation.signs (fun _ => false) box18909_14_gram167_left = true :=
  Tree.checkToFrom_split_eq box18909_14_gram168_run box18909_14_gram168_left_eq box18909_14_gram168_right_eq box18909_14_gram169_checked box18909_14_gram170_checked

private def box18909_14_gram171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram167_right.bind (run row18909Orientation.signs 26 0x95415420429664939253639253914031639091749253609243714351905150313210749571949253215375915491539193519531))).map Grid.toRows)
private def box18909_14_gram171_run0 : Option (Grid 12) := box18909_14_gram171_run0Rows.map Grid.ofRows
private theorem box18909_14_gram171_run0_eq : (box18909_14_gram167_right.bind (run row18909Orientation.signs 26 0x95415420429664939253639253914031639091749253609243714351905150313210749571949253215375915491539193519531)) = box18909_14_gram171_run0 := by decide +kernel

private theorem box18909_14_gram171_run : box18909_14_gram167_right.bind (run row18909Orientation.signs 26 0x95415420429664939253639253914031639091749253609243714351905150313210749571949253215375915491539193519531) = box18909_14_gram171_run0 :=
  box18909_14_gram171_run0_eq

def box18909_14_gram171 : Tree 12 := .close 26 0x95415420429664939253639253914031639091749253609243714351905150313210749571949253215375915491539193519531
private theorem box18909_14_gram171_checked : box18909_14_gram171.checkToFrom row18909Orientation.signs (fun _ => false) box18909_14_gram167_right = true :=
  Tree.checkToFrom_close_eq box18909_14_gram171_run (by decide +kernel)

def box18909_14_gram167 : Tree 12 := .split 1 0x4395 1 9 (109077409506546) box18909_14_gram168 box18909_14_gram171
private theorem box18909_14_gram167_checked : box18909_14_gram167.checkToFrom row18909Orientation.signs (fun _ => false) box18909_14_gram163_right = true :=
  Tree.checkToFrom_split_eq box18909_14_gram167_run box18909_14_gram167_left_eq box18909_14_gram167_right_eq box18909_14_gram168_checked box18909_14_gram171_checked

def box18909_14_gram163 : Tree 12 := .split 5 0x91747495759154919174 3 9 (-56144364648976) box18909_14_gram164 box18909_14_gram167
private theorem box18909_14_gram163_checked : box18909_14_gram163.checkToFrom row18909Orientation.signs (fun _ => false) box18909_14_gram159_right = true :=
  Tree.checkToFrom_split_eq box18909_14_gram163_run box18909_14_gram163_left_eq box18909_14_gram163_right_eq box18909_14_gram164_checked box18909_14_gram167_checked

def box18909_14_gram159 : Tree 12 := .split 0 0x0 5 9 (37609214688229) box18909_14_gram160 box18909_14_gram163
theorem box18909_14_gram159_checked : box18909_14_gram159.checkToFrom row18909Orientation.signs (fun _ => false) box18909_14_gram57_right = true :=
  Tree.checkToFrom_split_eq box18909_14_gram159_run box18909_14_gram159_left_eq box18909_14_gram159_right_eq box18909_14_gram160_checked box18909_14_gram163_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
