module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box22.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box22.Bounds

/-! # Gram checks for row 27686 on coherence interval 22

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_22_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram112_left.bind (run row27686Orientation.signs 2 0x75a3a073))).map Grid.toRows)
private def box27686_22_gram113_run0 : Option (Grid 12) := box27686_22_gram113_run0Rows.map Grid.ofRows
private theorem box27686_22_gram113_run0_eq : (box27686_22_gram112_left.bind (run row27686Orientation.signs 2 0x75a3a073)) = box27686_22_gram113_run0 := by decide +kernel

private theorem box27686_22_gram113_run : box27686_22_gram112_left.bind (run row27686Orientation.signs 2 0x75a3a073) = box27686_22_gram113_run0 :=
  box27686_22_gram113_run0_eq

private def box27686_22_gram113_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram113_run0 0 0 1 7 (-162401289652455) false).map Grid.toRows)
private def box27686_22_gram113_left : Option (Grid 12) := box27686_22_gram113_leftRows.map Grid.ofRows
private theorem box27686_22_gram113_left_eq : splitChild? row27686Orientation.signs box27686_22_gram113_run0 0 0 1 7 (-162401289652455) false = box27686_22_gram113_left := by decide +kernel

private def box27686_22_gram113_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram113_run0 0 0 1 7 (-162401289652455) true).map Grid.toRows)
private def box27686_22_gram113_right : Option (Grid 12) := box27686_22_gram113_rightRows.map Grid.ofRows
private theorem box27686_22_gram113_right_eq : splitChild? row27686Orientation.signs box27686_22_gram113_run0 0 0 1 7 (-162401289652455) true = box27686_22_gram113_right := by decide +kernel

private def box27686_22_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram113_left.bind (run row27686Orientation.signs 11 0xa970a974a471a0519541502121709740917497417041))).map Grid.toRows)
private def box27686_22_gram114_run0 : Option (Grid 12) := box27686_22_gram114_run0Rows.map Grid.ofRows
private theorem box27686_22_gram114_run0_eq : (box27686_22_gram113_left.bind (run row27686Orientation.signs 11 0xa970a974a471a0519541502121709740917497417041)) = box27686_22_gram114_run0 := by decide +kernel

private theorem box27686_22_gram114_run : box27686_22_gram113_left.bind (run row27686Orientation.signs 11 0xa970a974a471a0519541502121709740917497417041) = box27686_22_gram114_run0 :=
  box27686_22_gram114_run0_eq

private def box27686_22_gram114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram114_run0 0 0 1 10 (162401289652454) false).map Grid.toRows)
private def box27686_22_gram114_left : Option (Grid 12) := box27686_22_gram114_leftRows.map Grid.ofRows
private theorem box27686_22_gram114_left_eq : splitChild? row27686Orientation.signs box27686_22_gram114_run0 0 0 1 10 (162401289652454) false = box27686_22_gram114_left := by decide +kernel

private def box27686_22_gram114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram114_run0 0 0 1 10 (162401289652454) true).map Grid.toRows)
private def box27686_22_gram114_right : Option (Grid 12) := box27686_22_gram114_rightRows.map Grid.ofRows
private theorem box27686_22_gram114_right_eq : splitChild? row27686Orientation.signs box27686_22_gram114_run0 0 0 1 10 (162401289652454) true = box27686_22_gram114_right := by decide +kernel

private def box27686_22_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram114_left.bind (run row27686Orientation.signs 3 0x435154a1a471))).map Grid.toRows)
private def box27686_22_gram115_run0 : Option (Grid 12) := box27686_22_gram115_run0Rows.map Grid.ofRows
private theorem box27686_22_gram115_run0_eq : (box27686_22_gram114_left.bind (run row27686Orientation.signs 3 0x435154a1a471)) = box27686_22_gram115_run0 := by decide +kernel

private theorem box27686_22_gram115_run : box27686_22_gram114_left.bind (run row27686Orientation.signs 3 0x435154a1a471) = box27686_22_gram115_run0 :=
  box27686_22_gram115_run0_eq

private def box27686_22_gram115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram115_run0 0 0 3 7 (-52682235074837) false).map Grid.toRows)
private def box27686_22_gram115_left : Option (Grid 12) := box27686_22_gram115_leftRows.map Grid.ofRows
private theorem box27686_22_gram115_left_eq : splitChild? row27686Orientation.signs box27686_22_gram115_run0 0 0 3 7 (-52682235074837) false = box27686_22_gram115_left := by decide +kernel

private def box27686_22_gram115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram115_run0 0 0 3 7 (-52682235074837) true).map Grid.toRows)
private def box27686_22_gram115_right : Option (Grid 12) := box27686_22_gram115_rightRows.map Grid.ofRows
private theorem box27686_22_gram115_right_eq : splitChild? row27686Orientation.signs box27686_22_gram115_run0 0 0 3 7 (-52682235074837) true = box27686_22_gram115_right := by decide +kernel

private def box27686_22_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram115_left.bind (run row27686Orientation.signs 27 0x73a88793734198709740713087a380a3907380917341a04170314031a470a37071309173a07343717341a04143709740a47170317130))).map Grid.toRows)
private def box27686_22_gram116_run0 : Option (Grid 12) := box27686_22_gram116_run0Rows.map Grid.ofRows
private theorem box27686_22_gram116_run0_eq : (box27686_22_gram115_left.bind (run row27686Orientation.signs 27 0x73a88793734198709740713087a380a3907380917341a04170314031a470a37071309173a07343717341a04143709740a47170317130)) = box27686_22_gram116_run0 := by decide +kernel

private theorem box27686_22_gram116_run : box27686_22_gram115_left.bind (run row27686Orientation.signs 27 0x73a88793734198709740713087a380a3907380917341a04170314031a470a37071309173a07343717341a04143709740a47170317130) = box27686_22_gram116_run0 :=
  box27686_22_gram116_run0_eq

def box27686_22_gram116 : Tree 12 := .close 27 0x73a88793734198709740713087a380a3907380917341a04170314031a470a37071309173a07343717341a04143709740a47170317130
private theorem box27686_22_gram116_checked : box27686_22_gram116.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram115_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram116_run (by decide +kernel)

private def box27686_22_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram115_right.bind (run row27686Orientation.signs 13 0x7031403197407130907343717031403197407130703143707130))).map Grid.toRows)
private def box27686_22_gram117_run0 : Option (Grid 12) := box27686_22_gram117_run0Rows.map Grid.ofRows
private theorem box27686_22_gram117_run0_eq : (box27686_22_gram115_right.bind (run row27686Orientation.signs 13 0x7031403197407130907343717031403197407130703143707130)) = box27686_22_gram117_run0 := by decide +kernel

private theorem box27686_22_gram117_run : box27686_22_gram115_right.bind (run row27686Orientation.signs 13 0x7031403197407130907343717031403197407130703143707130) = box27686_22_gram117_run0 :=
  box27686_22_gram117_run0_eq

private def box27686_22_gram117_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram117_run0 0 0 1 10 (139583736444561) false).map Grid.toRows)
private def box27686_22_gram117_left : Option (Grid 12) := box27686_22_gram117_leftRows.map Grid.ofRows
private theorem box27686_22_gram117_left_eq : splitChild? row27686Orientation.signs box27686_22_gram117_run0 0 0 1 10 (139583736444561) false = box27686_22_gram117_left := by decide +kernel

private def box27686_22_gram117_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram117_run0 0 0 1 10 (139583736444561) true).map Grid.toRows)
private def box27686_22_gram117_right : Option (Grid 12) := box27686_22_gram117_rightRows.map Grid.ofRows
private theorem box27686_22_gram117_right_eq : splitChild? row27686Orientation.signs box27686_22_gram117_run0 0 0 1 10 (139583736444561) true = box27686_22_gram117_right := by decide +kernel

private def box27686_22_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram117_left.bind (run row27686Orientation.signs 15 0x73a88793987073a880a78793987087a380a3a051a341a041504154a1a471))).map Grid.toRows)
private def box27686_22_gram118_run0 : Option (Grid 12) := box27686_22_gram118_run0Rows.map Grid.ofRows
private theorem box27686_22_gram118_run0_eq : (box27686_22_gram117_left.bind (run row27686Orientation.signs 15 0x73a88793987073a880a78793987087a380a3a051a341a041504154a1a471)) = box27686_22_gram118_run0 := by decide +kernel

private theorem box27686_22_gram118_run : box27686_22_gram117_left.bind (run row27686Orientation.signs 15 0x73a88793987073a880a78793987087a380a3a051a341a041504154a1a471) = box27686_22_gram118_run0 :=
  box27686_22_gram118_run0_eq

def box27686_22_gram118 : Tree 12 := .close 15 0x73a88793987073a880a78793987087a380a3a051a341a041504154a1a471
private theorem box27686_22_gram118_checked : box27686_22_gram118.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram117_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram118_run (by decide +kernel)

private def box27686_22_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram117_right.bind (run row27686Orientation.signs 6 0x987061a587a380a3a341a041))).map Grid.toRows)
private def box27686_22_gram119_run0 : Option (Grid 12) := box27686_22_gram119_run0Rows.map Grid.ofRows
private theorem box27686_22_gram119_run0_eq : (box27686_22_gram117_right.bind (run row27686Orientation.signs 6 0x987061a587a380a3a341a041)) = box27686_22_gram119_run0 := by decide +kernel

private theorem box27686_22_gram119_run : box27686_22_gram117_right.bind (run row27686Orientation.signs 6 0x987061a587a380a3a341a041) = box27686_22_gram119_run0 :=
  box27686_22_gram119_run0_eq

private def box27686_22_gram119_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram119_run0 0 0 1 7 (-174529580500484) false).map Grid.toRows)
private def box27686_22_gram119_left : Option (Grid 12) := box27686_22_gram119_leftRows.map Grid.ofRows
private theorem box27686_22_gram119_left_eq : splitChild? row27686Orientation.signs box27686_22_gram119_run0 0 0 1 7 (-174529580500484) false = box27686_22_gram119_left := by decide +kernel

private def box27686_22_gram119_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram119_run0 0 0 1 7 (-174529580500484) true).map Grid.toRows)
private def box27686_22_gram119_right : Option (Grid 12) := box27686_22_gram119_rightRows.map Grid.ofRows
private theorem box27686_22_gram119_right_eq : splitChild? row27686Orientation.signs box27686_22_gram119_run0 0 0 1 7 (-174529580500484) true = box27686_22_gram119_right := by decide +kernel

private def box27686_22_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram119_left.bind (run row27686Orientation.signs 1 0x7210))).map Grid.toRows)
private def box27686_22_gram120_run0 : Option (Grid 12) := box27686_22_gram120_run0Rows.map Grid.ofRows
private theorem box27686_22_gram120_run0_eq : (box27686_22_gram119_left.bind (run row27686Orientation.signs 1 0x7210)) = box27686_22_gram120_run0 := by decide +kernel

private theorem box27686_22_gram120_run : box27686_22_gram119_left.bind (run row27686Orientation.signs 1 0x7210) = box27686_22_gram120_run0 :=
  box27686_22_gram120_run0_eq

def box27686_22_gram120 : Tree 12 := .close 1 0x7210
private theorem box27686_22_gram120_checked : box27686_22_gram120.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram119_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram120_run (by decide +kernel)

private def box27686_22_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram119_right.bind (run row27686Orientation.signs 32 0x95b6b5868695968598739573857375318621974085b973a8b59895b685a487a3879398739673b57395738573765354715371827175317031b7216321974021306320321073a8b398a387b18487a38793b7839873a371327170316021847097402130321073a8b39887a38793a3713271703198709740213073a887a380a3879390738073a37132717031974073a8879370319740321073a88793a04140319740849375a1a47143717031))).map Grid.toRows)
private def box27686_22_gram121_run0 : Option (Grid 12) := box27686_22_gram121_run0Rows.map Grid.ofRows
private theorem box27686_22_gram121_run0_eq : (box27686_22_gram119_right.bind (run row27686Orientation.signs 32 0x95b6b5868695968598739573857375318621974085b973a8b59895b685a487a3879398739673b57395738573765354715371827175317031b7216321974021306320321073a8b398a387b18487a38793b7839873a371327170316021847097402130321073a8b39887a38793a3713271703198709740213073a887a380a3879390738073a37132717031974073a8879370319740321073a88793a04140319740849375a1a47143717031)) = box27686_22_gram121_run0 := by decide +kernel

private def box27686_22_gram121_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram121_run0.bind (run row27686Orientation.signs 32 0x95b6b5868695968598739573857375318621974085b973a8b59895b685a487a3879398739673b57395738573765354715371827175317031b7216321974021306320321073a8b398a387b18487a38793b7839873a371327170316021847097402130321073a8b39887a3))).map Grid.toRows)
private def box27686_22_gram121_run32 : Option (Grid 12) := box27686_22_gram121_run32Rows.map Grid.ofRows
private theorem box27686_22_gram121_run32_eq : (box27686_22_gram121_run0.bind (run row27686Orientation.signs 32 0x95b6b5868695968598739573857375318621974085b973a8b59895b685a487a3879398739673b57395738573765354715371827175317031b7216321974021306320321073a8b398a387b18487a38793b7839873a371327170316021847097402130321073a8b39887a3)) = box27686_22_gram121_run32 := by decide +kernel

private def box27686_22_gram121_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram121_run32.bind (run row27686Orientation.signs 21 0x95b6b5868695968598739573857375318621974085b973a8b59895b685a487a3879398739673b5739573))).map Grid.toRows)
private def box27686_22_gram121_run64 : Option (Grid 12) := box27686_22_gram121_run64Rows.map Grid.ofRows
private theorem box27686_22_gram121_run64_eq : (box27686_22_gram121_run32.bind (run row27686Orientation.signs 21 0x95b6b5868695968598739573857375318621974085b973a8b59895b685a487a3879398739673b5739573)) = box27686_22_gram121_run64 := by decide +kernel

private theorem box27686_22_gram121_run : box27686_22_gram119_right.bind (run row27686Orientation.signs 85 0x95b6b5868695968598739573857375318621974085b973a8b59895b685a487a3879398739673b57395738573765354715371827175317031b7216321974021306320321073a8b398a387b18487a38793b7839873a371327170316021847097402130321073a8b39887a38793a3713271703198709740213073a887a380a3879390738073a37132717031974073a8879370319740321073a88793a04140319740849375a1a47143717031) = box27686_22_gram121_run64 :=
  run_from_eq row27686Orientation.signs 32 53 0x95b6b5868695968598739573857375318621974085b973a8b59895b685a487a3879398739673b57395738573765354715371827175317031b7216321974021306320321073a8b398a387b18487a38793b7839873a371327170316021847097402130321073a8b39887a38793a3713271703198709740213073a887a380a3879390738073a37132717031974073a8879370319740321073a88793a04140319740849375a1a47143717031 box27686_22_gram121_run0_eq (run_from_eq row27686Orientation.signs 32 21 0x95b6b5868695968598739573857375318621974085b973a8b59895b685a487a3879398739673b57395738573765354715371827175317031b7216321974021306320321073a8b398a387b18487a38793b7839873a371327170316021847097402130321073a8b39887a3 box27686_22_gram121_run32_eq (box27686_22_gram121_run64_eq))

def box27686_22_gram121 : Tree 12 := .close 85 0x95b6b5868695968598739573857375318621974085b973a8b59895b685a487a3879398739673b57395738573765354715371827175317031b7216321974021306320321073a8b398a387b18487a38793b7839873a371327170316021847097402130321073a8b39887a38793a3713271703198709740213073a887a380a3879390738073a37132717031974073a8879370319740321073a88793a04140319740849375a1a47143717031
private theorem box27686_22_gram121_checked : box27686_22_gram121.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram119_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram121_run (by decide +kernel)

def box27686_22_gram119 : Tree 12 := .split 6 0x987061a587a380a3a341a041 1 7 (-174529580500484) box27686_22_gram120 box27686_22_gram121
private theorem box27686_22_gram119_checked : box27686_22_gram119.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram117_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram119_run box27686_22_gram119_left_eq box27686_22_gram119_right_eq box27686_22_gram120_checked box27686_22_gram121_checked

def box27686_22_gram117 : Tree 12 := .split 13 0x7031403197407130907343717031403197407130703143707130 1 10 (139583736444561) box27686_22_gram118 box27686_22_gram119
private theorem box27686_22_gram117_checked : box27686_22_gram117.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram115_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram117_run box27686_22_gram117_left_eq box27686_22_gram117_right_eq box27686_22_gram118_checked box27686_22_gram119_checked

def box27686_22_gram115 : Tree 12 := .split 3 0x435154a1a471 3 7 (-52682235074837) box27686_22_gram116 box27686_22_gram117
private theorem box27686_22_gram115_checked : box27686_22_gram115.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram114_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram115_run box27686_22_gram115_left_eq box27686_22_gram115_right_eq box27686_22_gram116_checked box27686_22_gram117_checked

private def box27686_22_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram114_right.bind (run row27686Orientation.signs 5 0x437575a354a1a451a351))).map Grid.toRows)
private def box27686_22_gram122_run0 : Option (Grid 12) := box27686_22_gram122_run0Rows.map Grid.ofRows
private theorem box27686_22_gram122_run0_eq : (box27686_22_gram114_right.bind (run row27686Orientation.signs 5 0x437575a354a1a451a351)) = box27686_22_gram122_run0 := by decide +kernel

private theorem box27686_22_gram122_run : box27686_22_gram114_right.bind (run row27686Orientation.signs 5 0x437575a354a1a451a351) = box27686_22_gram122_run0 :=
  box27686_22_gram122_run0_eq

private def box27686_22_gram122_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram122_run0 0 0 3 7 (-52682235074837) false).map Grid.toRows)
private def box27686_22_gram122_left : Option (Grid 12) := box27686_22_gram122_leftRows.map Grid.ofRows
private theorem box27686_22_gram122_left_eq : splitChild? row27686Orientation.signs box27686_22_gram122_run0 0 0 3 7 (-52682235074837) false = box27686_22_gram122_left := by decide +kernel

private def box27686_22_gram122_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram122_run0 0 0 3 7 (-52682235074837) true).map Grid.toRows)
private def box27686_22_gram122_right : Option (Grid 12) := box27686_22_gram122_rightRows.map Grid.ofRows
private theorem box27686_22_gram122_right_eq : splitChild? row27686Orientation.signs box27686_22_gram122_run0 0 0 3 7 (-52682235074837) true = box27686_22_gram122_right := by decide +kernel

private def box27686_22_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram122_left.bind (run row27686Orientation.signs 27 0x807487a380a3879384938073437170314031a370713073a884a7879343717341a0419870a4709740713087a380a3a073703143707130))).map Grid.toRows)
private def box27686_22_gram123_run0 : Option (Grid 12) := box27686_22_gram123_run0Rows.map Grid.ofRows
private theorem box27686_22_gram123_run0_eq : (box27686_22_gram122_left.bind (run row27686Orientation.signs 27 0x807487a380a3879384938073437170314031a370713073a884a7879343717341a0419870a4709740713087a380a3a073703143707130)) = box27686_22_gram123_run0 := by decide +kernel

private theorem box27686_22_gram123_run : box27686_22_gram122_left.bind (run row27686Orientation.signs 27 0x807487a380a3879384938073437170314031a370713073a884a7879343717341a0419870a4709740713087a380a3a073703143707130) = box27686_22_gram123_run0 :=
  box27686_22_gram123_run0_eq

def box27686_22_gram123 : Tree 12 := .close 27 0x807487a380a3879384938073437170314031a370713073a884a7879343717341a0419870a4709740713087a380a3a073703143707130
private theorem box27686_22_gram123_checked : box27686_22_gram123.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram122_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram123_run (by decide +kernel)

private def box27686_22_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram122_right.bind (run row27686Orientation.signs 18 0x73a9a9b8a973ba81b198b193b3989873917398709740713087a380a3a073907370317130))).map Grid.toRows)
private def box27686_22_gram124_run0 : Option (Grid 12) := box27686_22_gram124_run0Rows.map Grid.ofRows
private theorem box27686_22_gram124_run0_eq : (box27686_22_gram122_right.bind (run row27686Orientation.signs 18 0x73a9a9b8a973ba81b198b193b3989873917398709740713087a380a3a073907370317130)) = box27686_22_gram124_run0 := by decide +kernel

private theorem box27686_22_gram124_run : box27686_22_gram122_right.bind (run row27686Orientation.signs 18 0x73a9a9b8a973ba81b198b193b3989873917398709740713087a380a3a073907370317130) = box27686_22_gram124_run0 :=
  box27686_22_gram124_run0_eq

def box27686_22_gram124 : Tree 12 := .close 18 0x73a9a9b8a973ba81b198b193b3989873917398709740713087a380a3a073907370317130
private theorem box27686_22_gram124_checked : box27686_22_gram124.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram122_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram124_run (by decide +kernel)

def box27686_22_gram122 : Tree 12 := .split 5 0x437575a354a1a451a351 3 7 (-52682235074837) box27686_22_gram123 box27686_22_gram124
private theorem box27686_22_gram122_checked : box27686_22_gram122.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram114_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram122_run box27686_22_gram122_left_eq box27686_22_gram122_right_eq box27686_22_gram123_checked box27686_22_gram124_checked

def box27686_22_gram114 : Tree 12 := .split 11 0xa970a974a471a0519541502121709740917497417041 1 10 (162401289652454) box27686_22_gram115 box27686_22_gram122
private theorem box27686_22_gram114_checked : box27686_22_gram114.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram113_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram114_run box27686_22_gram114_left_eq box27686_22_gram114_right_eq box27686_22_gram115_checked box27686_22_gram122_checked

private theorem box27686_22_gram125_run : box27686_22_gram113_right.bind (run row27686Orientation.signs 0 0x0) = box27686_22_gram113_right :=
  run_from_zero row27686Orientation.signs 0 box27686_22_gram113_right

private def box27686_22_gram125_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram113_right 0 0 1 10 (162401289652454) false).map Grid.toRows)
private def box27686_22_gram125_left : Option (Grid 12) := box27686_22_gram125_leftRows.map Grid.ofRows
private theorem box27686_22_gram125_left_eq : splitChild? row27686Orientation.signs box27686_22_gram113_right 0 0 1 10 (162401289652454) false = box27686_22_gram125_left := by decide +kernel

private def box27686_22_gram125_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram113_right 0 0 1 10 (162401289652454) true).map Grid.toRows)
private def box27686_22_gram125_right : Option (Grid 12) := box27686_22_gram125_rightRows.map Grid.ofRows
private theorem box27686_22_gram125_right_eq : splitChild? row27686Orientation.signs box27686_22_gram113_right 0 0 1 10 (162401289652454) true = box27686_22_gram125_right := by decide +kernel

private def box27686_22_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram125_left.bind (run row27686Orientation.signs 4 0x437575a154a1a471))).map Grid.toRows)
private def box27686_22_gram126_run0 : Option (Grid 12) := box27686_22_gram126_run0Rows.map Grid.ofRows
private theorem box27686_22_gram126_run0_eq : (box27686_22_gram125_left.bind (run row27686Orientation.signs 4 0x437575a154a1a471)) = box27686_22_gram126_run0 := by decide +kernel

private theorem box27686_22_gram126_run : box27686_22_gram125_left.bind (run row27686Orientation.signs 4 0x437575a154a1a471) = box27686_22_gram126_run0 :=
  box27686_22_gram126_run0_eq

private def box27686_22_gram126_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram126_run0 0 0 1 7 (-139583736444562) false).map Grid.toRows)
private def box27686_22_gram126_left : Option (Grid 12) := box27686_22_gram126_leftRows.map Grid.ofRows
private theorem box27686_22_gram126_left_eq : splitChild? row27686Orientation.signs box27686_22_gram126_run0 0 0 1 7 (-139583736444562) false = box27686_22_gram126_left := by decide +kernel

private def box27686_22_gram126_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram126_run0 0 0 1 7 (-139583736444562) true).map Grid.toRows)
private def box27686_22_gram126_right : Option (Grid 12) := box27686_22_gram126_rightRows.map Grid.ofRows
private theorem box27686_22_gram126_right_eq : splitChild? row27686Orientation.signs box27686_22_gram126_run0 0 0 1 7 (-139583736444562) true = box27686_22_gram126_right := by decide +kernel

private def box27686_22_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram126_left.bind (run row27686Orientation.signs 6 0x734140319740437197417031))).map Grid.toRows)
private def box27686_22_gram127_run0 : Option (Grid 12) := box27686_22_gram127_run0Rows.map Grid.ofRows
private theorem box27686_22_gram127_run0_eq : (box27686_22_gram126_left.bind (run row27686Orientation.signs 6 0x734140319740437197417031)) = box27686_22_gram127_run0 := by decide +kernel

private theorem box27686_22_gram127_run : box27686_22_gram126_left.bind (run row27686Orientation.signs 6 0x734140319740437197417031) = box27686_22_gram127_run0 :=
  box27686_22_gram127_run0_eq

private def box27686_22_gram127_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram127_run0 0 0 1 10 (139583736444561) false).map Grid.toRows)
private def box27686_22_gram127_left : Option (Grid 12) := box27686_22_gram127_leftRows.map Grid.ofRows
private theorem box27686_22_gram127_left_eq : splitChild? row27686Orientation.signs box27686_22_gram127_run0 0 0 1 10 (139583736444561) false = box27686_22_gram127_left := by decide +kernel

private def box27686_22_gram127_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram127_run0 0 0 1 10 (139583736444561) true).map Grid.toRows)
private def box27686_22_gram127_right : Option (Grid 12) := box27686_22_gram127_rightRows.map Grid.ofRows
private theorem box27686_22_gram127_right_eq : splitChild? row27686Orientation.signs box27686_22_gram127_run0 0 0 1 10 (139583736444561) true = box27686_22_gram127_right := by decide +kernel

private def box27686_22_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram127_left.bind (run row27686Orientation.signs 2 0xa041a471))).map Grid.toRows)
private def box27686_22_gram128_run0 : Option (Grid 12) := box27686_22_gram128_run0Rows.map Grid.ofRows
private theorem box27686_22_gram128_run0_eq : (box27686_22_gram127_left.bind (run row27686Orientation.signs 2 0xa041a471)) = box27686_22_gram128_run0 := by decide +kernel

private theorem box27686_22_gram128_run : box27686_22_gram127_left.bind (run row27686Orientation.signs 2 0xa041a471) = box27686_22_gram128_run0 :=
  box27686_22_gram128_run0_eq

private def box27686_22_gram128_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram128_run0 0 0 1 7 (-150992513048509) false).map Grid.toRows)
private def box27686_22_gram128_left : Option (Grid 12) := box27686_22_gram128_leftRows.map Grid.ofRows
private theorem box27686_22_gram128_left_eq : splitChild? row27686Orientation.signs box27686_22_gram128_run0 0 0 1 7 (-150992513048509) false = box27686_22_gram128_left := by decide +kernel

private def box27686_22_gram128_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram128_run0 0 0 1 7 (-150992513048509) true).map Grid.toRows)
private def box27686_22_gram128_right : Option (Grid 12) := box27686_22_gram128_rightRows.map Grid.ofRows
private theorem box27686_22_gram128_right_eq : splitChild? row27686Orientation.signs box27686_22_gram128_run0 0 0 1 7 (-150992513048509) true = box27686_22_gram128_right := by decide +kernel

private def box27686_22_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram128_left.bind (run row27686Orientation.signs 9 0x73a887939870974087a380a3a37173417031))).map Grid.toRows)
private def box27686_22_gram129_run0 : Option (Grid 12) := box27686_22_gram129_run0Rows.map Grid.ofRows
private theorem box27686_22_gram129_run0_eq : (box27686_22_gram128_left.bind (run row27686Orientation.signs 9 0x73a887939870974087a380a3a37173417031)) = box27686_22_gram129_run0 := by decide +kernel

private theorem box27686_22_gram129_run : box27686_22_gram128_left.bind (run row27686Orientation.signs 9 0x73a887939870974087a380a3a37173417031) = box27686_22_gram129_run0 :=
  box27686_22_gram129_run0_eq

def box27686_22_gram129 : Tree 12 := .close 9 0x73a887939870974087a380a3a37173417031
private theorem box27686_22_gram129_checked : box27686_22_gram129.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram128_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram129_run (by decide +kernel)

private def box27686_22_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram128_right.bind (run row27686Orientation.signs 9 0x73a887939870974087a380a3a37173417031))).map Grid.toRows)
private def box27686_22_gram130_run0 : Option (Grid 12) := box27686_22_gram130_run0Rows.map Grid.ofRows
private theorem box27686_22_gram130_run0_eq : (box27686_22_gram128_right.bind (run row27686Orientation.signs 9 0x73a887939870974087a380a3a37173417031)) = box27686_22_gram130_run0 := by decide +kernel

private theorem box27686_22_gram130_run : box27686_22_gram128_right.bind (run row27686Orientation.signs 9 0x73a887939870974087a380a3a37173417031) = box27686_22_gram130_run0 :=
  box27686_22_gram130_run0_eq

def box27686_22_gram130 : Tree 12 := .close 9 0x73a887939870974087a380a3a37173417031
private theorem box27686_22_gram130_checked : box27686_22_gram130.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram128_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram130_run (by decide +kernel)

def box27686_22_gram128 : Tree 12 := .split 2 0xa041a471 1 7 (-150992513048509) box27686_22_gram129 box27686_22_gram130
private theorem box27686_22_gram128_checked : box27686_22_gram128.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram127_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram128_run box27686_22_gram128_left_eq box27686_22_gram128_right_eq box27686_22_gram129_checked box27686_22_gram130_checked

private def box27686_22_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram127_right.bind (run row27686Orientation.signs 7 0x987087a380a3a341a041a973a471))).map Grid.toRows)
private def box27686_22_gram131_run0 : Option (Grid 12) := box27686_22_gram131_run0Rows.map Grid.ofRows
private theorem box27686_22_gram131_run0_eq : (box27686_22_gram127_right.bind (run row27686Orientation.signs 7 0x987087a380a3a341a041a973a471)) = box27686_22_gram131_run0 := by decide +kernel

private theorem box27686_22_gram131_run : box27686_22_gram127_right.bind (run row27686Orientation.signs 7 0x987087a380a3a341a041a973a471) = box27686_22_gram131_run0 :=
  box27686_22_gram131_run0_eq

private def box27686_22_gram131_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram131_run0 0 0 1 7 (-150992513048509) false).map Grid.toRows)
private def box27686_22_gram131_left : Option (Grid 12) := box27686_22_gram131_leftRows.map Grid.ofRows
private theorem box27686_22_gram131_left_eq : splitChild? row27686Orientation.signs box27686_22_gram131_run0 0 0 1 7 (-150992513048509) false = box27686_22_gram131_left := by decide +kernel

private def box27686_22_gram131_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram131_run0 0 0 1 7 (-150992513048509) true).map Grid.toRows)
private def box27686_22_gram131_right : Option (Grid 12) := box27686_22_gram131_rightRows.map Grid.ofRows
private theorem box27686_22_gram131_right_eq : splitChild? row27686Orientation.signs box27686_22_gram131_run0 0 0 1 7 (-150992513048509) true = box27686_22_gram131_right := by decide +kernel

private def box27686_22_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram131_left.bind (run row27686Orientation.signs 23 0x40a9a9b8ba81a940b198b1939873917390739740b3989873a04170319870974087a387939073a471a37173417031))).map Grid.toRows)
private def box27686_22_gram132_run0 : Option (Grid 12) := box27686_22_gram132_run0Rows.map Grid.ofRows
private theorem box27686_22_gram132_run0_eq : (box27686_22_gram131_left.bind (run row27686Orientation.signs 23 0x40a9a9b8ba81a940b198b1939873917390739740b3989873a04170319870974087a387939073a471a37173417031)) = box27686_22_gram132_run0 := by decide +kernel

private theorem box27686_22_gram132_run : box27686_22_gram131_left.bind (run row27686Orientation.signs 23 0x40a9a9b8ba81a940b198b1939873917390739740b3989873a04170319870974087a387939073a471a37173417031) = box27686_22_gram132_run0 :=
  box27686_22_gram132_run0_eq

def box27686_22_gram132 : Tree 12 := .close 23 0x40a9a9b8ba81a940b198b1939873917390739740b3989873a04170319870974087a387939073a471a37173417031
private theorem box27686_22_gram132_checked : box27686_22_gram132.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram131_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram132_run (by decide +kernel)

private def box27686_22_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram131_right.bind (run row27686Orientation.signs 31 0x40a9a9b890838091ba81a940b198b19390839873917381739740b39880a3879398738091a041703140319870974087a380a39143a471a371437173417031))).map Grid.toRows)
private def box27686_22_gram133_run0 : Option (Grid 12) := box27686_22_gram133_run0Rows.map Grid.ofRows
private theorem box27686_22_gram133_run0_eq : (box27686_22_gram131_right.bind (run row27686Orientation.signs 31 0x40a9a9b890838091ba81a940b198b19390839873917381739740b39880a3879398738091a041703140319870974087a380a39143a471a371437173417031)) = box27686_22_gram133_run0 := by decide +kernel

private theorem box27686_22_gram133_run : box27686_22_gram131_right.bind (run row27686Orientation.signs 31 0x40a9a9b890838091ba81a940b198b19390839873917381739740b39880a3879398738091a041703140319870974087a380a39143a471a371437173417031) = box27686_22_gram133_run0 :=
  box27686_22_gram133_run0_eq

def box27686_22_gram133 : Tree 12 := .close 31 0x40a9a9b890838091ba81a940b198b19390839873917381739740b39880a3879398738091a041703140319870974087a380a39143a471a371437173417031
private theorem box27686_22_gram133_checked : box27686_22_gram133.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram131_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram133_run (by decide +kernel)

def box27686_22_gram131 : Tree 12 := .split 7 0x987087a380a3a341a041a973a471 1 7 (-150992513048509) box27686_22_gram132 box27686_22_gram133
private theorem box27686_22_gram131_checked : box27686_22_gram131.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram127_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram131_run box27686_22_gram131_left_eq box27686_22_gram131_right_eq box27686_22_gram132_checked box27686_22_gram133_checked

def box27686_22_gram127 : Tree 12 := .split 6 0x734140319740437197417031 1 10 (139583736444561) box27686_22_gram128 box27686_22_gram131
private theorem box27686_22_gram127_checked : box27686_22_gram127.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram126_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram127_run box27686_22_gram127_left_eq box27686_22_gram127_right_eq box27686_22_gram128_checked box27686_22_gram131_checked

private def box27686_22_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram126_right.bind (run row27686Orientation.signs 13 0x87938493a97198319740a9417341703140319143437197417341))).map Grid.toRows)
private def box27686_22_gram134_run0 : Option (Grid 12) := box27686_22_gram134_run0Rows.map Grid.ofRows
private theorem box27686_22_gram134_run0_eq : (box27686_22_gram126_right.bind (run row27686Orientation.signs 13 0x87938493a97198319740a9417341703140319143437197417341)) = box27686_22_gram134_run0 := by decide +kernel

private theorem box27686_22_gram134_run : box27686_22_gram126_right.bind (run row27686Orientation.signs 13 0x87938493a97198319740a9417341703140319143437197417341) = box27686_22_gram134_run0 :=
  box27686_22_gram134_run0_eq

private def box27686_22_gram134_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram134_run0 0 0 1 10 (139583736444561) false).map Grid.toRows)
private def box27686_22_gram134_left : Option (Grid 12) := box27686_22_gram134_leftRows.map Grid.ofRows
private theorem box27686_22_gram134_left_eq : splitChild? row27686Orientation.signs box27686_22_gram134_run0 0 0 1 10 (139583736444561) false = box27686_22_gram134_left := by decide +kernel

private def box27686_22_gram134_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram134_run0 0 0 1 10 (139583736444561) true).map Grid.toRows)
private def box27686_22_gram134_right : Option (Grid 12) := box27686_22_gram134_rightRows.map Grid.ofRows
private theorem box27686_22_gram134_right_eq : splitChild? row27686Orientation.signs box27686_22_gram134_run0 0 0 1 10 (139583736444561) true = box27686_22_gram134_right := by decide +kernel

private theorem box27686_22_gram135_run : box27686_22_gram134_left.bind (run row27686Orientation.signs 0 0x0) = box27686_22_gram134_left :=
  run_from_zero row27686Orientation.signs 0 box27686_22_gram134_left

private def box27686_22_gram135_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram134_left 0 0 1 7 (-128174959840616) false).map Grid.toRows)
private def box27686_22_gram135_left : Option (Grid 12) := box27686_22_gram135_leftRows.map Grid.ofRows
private theorem box27686_22_gram135_left_eq : splitChild? row27686Orientation.signs box27686_22_gram134_left 0 0 1 7 (-128174959840616) false = box27686_22_gram135_left := by decide +kernel

private def box27686_22_gram135_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram134_left 0 0 1 7 (-128174959840616) true).map Grid.toRows)
private def box27686_22_gram135_right : Option (Grid 12) := box27686_22_gram135_rightRows.map Grid.ofRows
private theorem box27686_22_gram135_right_eq : splitChild? row27686Orientation.signs box27686_22_gram134_left 0 0 1 7 (-128174959840616) true = box27686_22_gram135_right := by decide +kernel

private def box27686_22_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram135_left.bind (run row27686Orientation.signs 7 0x73a887939871974087a3a3717031))).map Grid.toRows)
private def box27686_22_gram136_run0 : Option (Grid 12) := box27686_22_gram136_run0Rows.map Grid.ofRows
private theorem box27686_22_gram136_run0_eq : (box27686_22_gram135_left.bind (run row27686Orientation.signs 7 0x73a887939871974087a3a3717031)) = box27686_22_gram136_run0 := by decide +kernel

private theorem box27686_22_gram136_run : box27686_22_gram135_left.bind (run row27686Orientation.signs 7 0x73a887939871974087a3a3717031) = box27686_22_gram136_run0 :=
  box27686_22_gram136_run0_eq

def box27686_22_gram136 : Tree 12 := .close 7 0x73a887939871974087a3a3717031
private theorem box27686_22_gram136_checked : box27686_22_gram136.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram135_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram136_run (by decide +kernel)

private def box27686_22_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram135_right.bind (run row27686Orientation.signs 6 0x73a88793987187a3a3717341))).map Grid.toRows)
private def box27686_22_gram137_run0 : Option (Grid 12) := box27686_22_gram137_run0Rows.map Grid.ofRows
private theorem box27686_22_gram137_run0_eq : (box27686_22_gram135_right.bind (run row27686Orientation.signs 6 0x73a88793987187a3a3717341)) = box27686_22_gram137_run0 := by decide +kernel

private theorem box27686_22_gram137_run : box27686_22_gram135_right.bind (run row27686Orientation.signs 6 0x73a88793987187a3a3717341) = box27686_22_gram137_run0 :=
  box27686_22_gram137_run0_eq

def box27686_22_gram137 : Tree 12 := .close 6 0x73a88793987187a3a3717341
private theorem box27686_22_gram137_checked : box27686_22_gram137.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram135_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram137_run (by decide +kernel)

def box27686_22_gram135 : Tree 12 := .split 0 0x0 1 7 (-128174959840616) box27686_22_gram136 box27686_22_gram137
private theorem box27686_22_gram135_checked : box27686_22_gram135.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram134_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram135_run box27686_22_gram135_left_eq box27686_22_gram135_right_eq box27686_22_gram136_checked box27686_22_gram137_checked

private def box27686_22_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram134_right.bind (run row27686Orientation.signs 11 0x984080918493984080a38471a04187a375a1a471a371))).map Grid.toRows)
private def box27686_22_gram138_run0 : Option (Grid 12) := box27686_22_gram138_run0Rows.map Grid.ofRows
private theorem box27686_22_gram138_run0_eq : (box27686_22_gram134_right.bind (run row27686Orientation.signs 11 0x984080918493984080a38471a04187a375a1a471a371)) = box27686_22_gram138_run0 := by decide +kernel

private theorem box27686_22_gram138_run : box27686_22_gram134_right.bind (run row27686Orientation.signs 11 0x984080918493984080a38471a04187a375a1a471a371) = box27686_22_gram138_run0 :=
  box27686_22_gram138_run0_eq

private def box27686_22_gram138_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram138_run0 0 0 1 7 (-128174959840616) false).map Grid.toRows)
private def box27686_22_gram138_left : Option (Grid 12) := box27686_22_gram138_leftRows.map Grid.ofRows
private theorem box27686_22_gram138_left_eq : splitChild? row27686Orientation.signs box27686_22_gram138_run0 0 0 1 7 (-128174959840616) false = box27686_22_gram138_left := by decide +kernel

private def box27686_22_gram138_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram138_run0 0 0 1 7 (-128174959840616) true).map Grid.toRows)
private def box27686_22_gram138_right : Option (Grid 12) := box27686_22_gram138_rightRows.map Grid.ofRows
private theorem box27686_22_gram138_right_eq : splitChild? row27686Orientation.signs box27686_22_gram138_run0 0 0 1 7 (-128174959840616) true = box27686_22_gram138_right := by decide +kernel

private def box27686_22_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram138_left.bind (run row27686Orientation.signs 21 0x73a9a9b8a9739873ba819740b198b1939873703140319740b39887a3987397439143a371437173417031))).map Grid.toRows)
private def box27686_22_gram139_run0 : Option (Grid 12) := box27686_22_gram139_run0Rows.map Grid.ofRows
private theorem box27686_22_gram139_run0_eq : (box27686_22_gram138_left.bind (run row27686Orientation.signs 21 0x73a9a9b8a9739873ba819740b198b1939873703140319740b39887a3987397439143a371437173417031)) = box27686_22_gram139_run0 := by decide +kernel

private theorem box27686_22_gram139_run : box27686_22_gram138_left.bind (run row27686Orientation.signs 21 0x73a9a9b8a9739873ba819740b198b1939873703140319740b39887a3987397439143a371437173417031) = box27686_22_gram139_run0 :=
  box27686_22_gram139_run0_eq

def box27686_22_gram139 : Tree 12 := .close 21 0x73a9a9b8a9739873ba819740b198b1939873703140319740b39887a3987397439143a371437173417031
private theorem box27686_22_gram139_checked : box27686_22_gram139.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram138_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram139_run (by decide +kernel)

private def box27686_22_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram138_right.bind (run row27686Orientation.signs 32 0xb75175b9b1a9a9b895b8b7a8ba98b1a5b573ba81b7819571914095b8b7a8b398b198b193ba8390839873b573857381738091857197414031b7a8b39887a38793a983b783a97398739173974375a1a371537143717341))).map Grid.toRows)
private def box27686_22_gram140_run0 : Option (Grid 12) := box27686_22_gram140_run0Rows.map Grid.ofRows
private theorem box27686_22_gram140_run0_eq : (box27686_22_gram138_right.bind (run row27686Orientation.signs 32 0xb75175b9b1a9a9b895b8b7a8ba98b1a5b573ba81b7819571914095b8b7a8b398b198b193ba8390839873b573857381738091857197414031b7a8b39887a38793a983b783a97398739173974375a1a371537143717341)) = box27686_22_gram140_run0 := by decide +kernel

private def box27686_22_gram140_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram140_run0.bind (run row27686Orientation.signs 11 0xb75175b9b1a9a9b895b8b7a8ba98b1a5b573ba81b781))).map Grid.toRows)
private def box27686_22_gram140_run32 : Option (Grid 12) := box27686_22_gram140_run32Rows.map Grid.ofRows
private theorem box27686_22_gram140_run32_eq : (box27686_22_gram140_run0.bind (run row27686Orientation.signs 11 0xb75175b9b1a9a9b895b8b7a8ba98b1a5b573ba81b781)) = box27686_22_gram140_run32 := by decide +kernel

private theorem box27686_22_gram140_run : box27686_22_gram138_right.bind (run row27686Orientation.signs 43 0xb75175b9b1a9a9b895b8b7a8ba98b1a5b573ba81b7819571914095b8b7a8b398b198b193ba8390839873b573857381738091857197414031b7a8b39887a38793a983b783a97398739173974375a1a371537143717341) = box27686_22_gram140_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0xb75175b9b1a9a9b895b8b7a8ba98b1a5b573ba81b7819571914095b8b7a8b398b198b193ba8390839873b573857381738091857197414031b7a8b39887a38793a983b783a97398739173974375a1a371537143717341 box27686_22_gram140_run0_eq (box27686_22_gram140_run32_eq)

def box27686_22_gram140 : Tree 12 := .close 43 0xb75175b9b1a9a9b895b8b7a8ba98b1a5b573ba81b7819571914095b8b7a8b398b198b193ba8390839873b573857381738091857197414031b7a8b39887a38793a983b783a97398739173974375a1a371537143717341
private theorem box27686_22_gram140_checked : box27686_22_gram140.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram138_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram140_run (by decide +kernel)

def box27686_22_gram138 : Tree 12 := .split 11 0x984080918493984080a38471a04187a375a1a471a371 1 7 (-128174959840616) box27686_22_gram139 box27686_22_gram140
private theorem box27686_22_gram138_checked : box27686_22_gram138.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram134_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram138_run box27686_22_gram138_left_eq box27686_22_gram138_right_eq box27686_22_gram139_checked box27686_22_gram140_checked

def box27686_22_gram134 : Tree 12 := .split 13 0x87938493a97198319740a9417341703140319143437197417341 1 10 (139583736444561) box27686_22_gram135 box27686_22_gram138
private theorem box27686_22_gram134_checked : box27686_22_gram134.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram126_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram134_run box27686_22_gram134_left_eq box27686_22_gram134_right_eq box27686_22_gram135_checked box27686_22_gram138_checked

def box27686_22_gram126 : Tree 12 := .split 4 0x437575a154a1a471 1 7 (-139583736444562) box27686_22_gram127 box27686_22_gram134
private theorem box27686_22_gram126_checked : box27686_22_gram126.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram125_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram126_run box27686_22_gram126_left_eq box27686_22_gram126_right_eq box27686_22_gram127_checked box27686_22_gram134_checked

private def box27686_22_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram125_right.bind (run row27686Orientation.signs 17 0x9173a940974097417031914343717341a031437571a375a154a1a471a451a351a931))).map Grid.toRows)
private def box27686_22_gram141_run0 : Option (Grid 12) := box27686_22_gram141_run0Rows.map Grid.ofRows
private theorem box27686_22_gram141_run0_eq : (box27686_22_gram125_right.bind (run row27686Orientation.signs 17 0x9173a940974097417031914343717341a031437571a375a154a1a471a451a351a931)) = box27686_22_gram141_run0 := by decide +kernel

private theorem box27686_22_gram141_run : box27686_22_gram125_right.bind (run row27686Orientation.signs 17 0x9173a940974097417031914343717341a031437571a375a154a1a471a451a351a931) = box27686_22_gram141_run0 :=
  box27686_22_gram141_run0_eq

private def box27686_22_gram141_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram141_run0 0 0 1 10 (185218842860347) false).map Grid.toRows)
private def box27686_22_gram141_left : Option (Grid 12) := box27686_22_gram141_leftRows.map Grid.ofRows
private theorem box27686_22_gram141_left_eq : splitChild? row27686Orientation.signs box27686_22_gram141_run0 0 0 1 10 (185218842860347) false = box27686_22_gram141_left := by decide +kernel

private def box27686_22_gram141_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram141_run0 0 0 1 10 (185218842860347) true).map Grid.toRows)
private def box27686_22_gram141_right : Option (Grid 12) := box27686_22_gram141_rightRows.map Grid.ofRows
private theorem box27686_22_gram141_right_eq : splitChild? row27686Orientation.signs box27686_22_gram141_run0 0 0 1 10 (185218842860347) true = box27686_22_gram141_right := by decide +kernel

private def box27686_22_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram141_left.bind (run row27686Orientation.signs 12 0x9810807384a78793981080a3a03187a381a3a341a471a451))).map Grid.toRows)
private def box27686_22_gram142_run0 : Option (Grid 12) := box27686_22_gram142_run0Rows.map Grid.ofRows
private theorem box27686_22_gram142_run0_eq : (box27686_22_gram141_left.bind (run row27686Orientation.signs 12 0x9810807384a78793981080a3a03187a381a3a341a471a451)) = box27686_22_gram142_run0 := by decide +kernel

private theorem box27686_22_gram142_run : box27686_22_gram141_left.bind (run row27686Orientation.signs 12 0x9810807384a78793981080a3a03187a381a3a341a471a451) = box27686_22_gram142_run0 :=
  box27686_22_gram142_run0_eq

private def box27686_22_gram142_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram142_run0 0 0 1 7 (-142621591121576) false).map Grid.toRows)
private def box27686_22_gram142_left : Option (Grid 12) := box27686_22_gram142_leftRows.map Grid.ofRows
private theorem box27686_22_gram142_left_eq : splitChild? row27686Orientation.signs box27686_22_gram142_run0 0 0 1 7 (-142621591121576) false = box27686_22_gram142_left := by decide +kernel

private def box27686_22_gram142_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram142_run0 0 0 1 7 (-142621591121576) true).map Grid.toRows)
private def box27686_22_gram142_right : Option (Grid 12) := box27686_22_gram142_rightRows.map Grid.ofRows
private theorem box27686_22_gram142_right_eq : splitChild? row27686Orientation.signs box27686_22_gram142_run0 0 0 1 7 (-142621591121576) true = box27686_22_gram142_right := by decide +kernel

private def box27686_22_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram142_left.bind (run row27686Orientation.signs 23 0x73a9a9b8ba81b198b193a97391739740b398987370314031a9409840974087a38493907380738471437173417031))).map Grid.toRows)
private def box27686_22_gram143_run0 : Option (Grid 12) := box27686_22_gram143_run0Rows.map Grid.ofRows
private theorem box27686_22_gram143_run0_eq : (box27686_22_gram142_left.bind (run row27686Orientation.signs 23 0x73a9a9b8ba81b198b193a97391739740b398987370314031a9409840974087a38493907380738471437173417031)) = box27686_22_gram143_run0 := by decide +kernel

private theorem box27686_22_gram143_run : box27686_22_gram142_left.bind (run row27686Orientation.signs 23 0x73a9a9b8ba81b198b193a97391739740b398987370314031a9409840974087a38493907380738471437173417031) = box27686_22_gram143_run0 :=
  box27686_22_gram143_run0_eq

def box27686_22_gram143 : Tree 12 := .close 23 0x73a9a9b8ba81b198b193a97391739740b398987370314031a9409840974087a38493907380738471437173417031
private theorem box27686_22_gram143_checked : box27686_22_gram143.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram142_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram143_run (by decide +kernel)

private def box27686_22_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram142_right.bind (run row27686Orientation.signs 32 0xb197b175917475b397a3b783b573b173b753b3a9a9b8b7a8ba81b781b1988793b193a97398739740b3989783987370314031981087a3914375a1a37143717341))).map Grid.toRows)
private def box27686_22_gram144_run0 : Option (Grid 12) := box27686_22_gram144_run0Rows.map Grid.ofRows
private theorem box27686_22_gram144_run0_eq : (box27686_22_gram142_right.bind (run row27686Orientation.signs 32 0xb197b175917475b397a3b783b573b173b753b3a9a9b8b7a8ba81b781b1988793b193a97398739740b3989783987370314031981087a3914375a1a37143717341)) = box27686_22_gram144_run0 := by decide +kernel

private theorem box27686_22_gram144_run : box27686_22_gram142_right.bind (run row27686Orientation.signs 32 0xb197b175917475b397a3b783b573b173b753b3a9a9b8b7a8ba81b781b1988793b193a97398739740b3989783987370314031981087a3914375a1a37143717341) = box27686_22_gram144_run0 :=
  box27686_22_gram144_run0_eq

def box27686_22_gram144 : Tree 12 := .close 32 0xb197b175917475b397a3b783b573b173b753b3a9a9b8b7a8ba81b781b1988793b193a97398739740b3989783987370314031981087a3914375a1a37143717341
private theorem box27686_22_gram144_checked : box27686_22_gram144.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram142_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram144_run (by decide +kernel)

def box27686_22_gram142 : Tree 12 := .split 12 0x9810807384a78793981080a3a03187a381a3a341a471a451 1 7 (-142621591121576) box27686_22_gram143 box27686_22_gram144
private theorem box27686_22_gram142_checked : box27686_22_gram142.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram141_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram142_run box27686_22_gram142_left_eq box27686_22_gram142_right_eq box27686_22_gram143_checked box27686_22_gram144_checked

private def box27686_22_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram141_right.bind (run row27686Orientation.signs 1 0xa031))).map Grid.toRows)
private def box27686_22_gram145_run0 : Option (Grid 12) := box27686_22_gram145_run0Rows.map Grid.ofRows
private theorem box27686_22_gram145_run0_eq : (box27686_22_gram141_right.bind (run row27686Orientation.signs 1 0xa031)) = box27686_22_gram145_run0 := by decide +kernel

private theorem box27686_22_gram145_run : box27686_22_gram141_right.bind (run row27686Orientation.signs 1 0xa031) = box27686_22_gram145_run0 :=
  box27686_22_gram145_run0_eq

def box27686_22_gram145 : Tree 12 := .close 1 0xa031
private theorem box27686_22_gram145_checked : box27686_22_gram145.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram141_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram145_run (by decide +kernel)

def box27686_22_gram141 : Tree 12 := .split 17 0x9173a940974097417031914343717341a031437571a375a154a1a471a451a351a931 1 10 (185218842860347) box27686_22_gram142 box27686_22_gram145
private theorem box27686_22_gram141_checked : box27686_22_gram141.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram125_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram141_run box27686_22_gram141_left_eq box27686_22_gram141_right_eq box27686_22_gram142_checked box27686_22_gram145_checked

def box27686_22_gram125 : Tree 12 := .split 0 0x0 1 10 (162401289652454) box27686_22_gram126 box27686_22_gram141
private theorem box27686_22_gram125_checked : box27686_22_gram125.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram113_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram125_run box27686_22_gram125_left_eq box27686_22_gram125_right_eq box27686_22_gram126_checked box27686_22_gram141_checked

def box27686_22_gram113 : Tree 12 := .split 2 0x75a3a073 1 7 (-162401289652455) box27686_22_gram114 box27686_22_gram125
theorem box27686_22_gram113_checked : box27686_22_gram113.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram112_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram113_run box27686_22_gram113_left_eq box27686_22_gram113_right_eq box27686_22_gram114_checked box27686_22_gram125_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
