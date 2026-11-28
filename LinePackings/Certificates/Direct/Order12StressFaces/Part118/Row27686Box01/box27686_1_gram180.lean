module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box01.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box01.Bounds

/-! # Gram checks for row 27686 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_1_gram180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram179_left.bind (run row27686Orientation.signs 2 0x32704375))).map Grid.toRows)
private def box27686_1_gram180_run0 : Option (Grid 12) := box27686_1_gram180_run0Rows.map Grid.ofRows
private theorem box27686_1_gram180_run0_eq : (box27686_1_gram179_left.bind (run row27686Orientation.signs 2 0x32704375)) = box27686_1_gram180_run0 := by decide +kernel

private theorem box27686_1_gram180_run : box27686_1_gram179_left.bind (run row27686Orientation.signs 2 0x32704375) = box27686_1_gram180_run0 :=
  box27686_1_gram180_run0_eq

private def box27686_1_gram180_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram180_run0 0 0 1 7 (-85399659460456) false).map Grid.toRows)
private def box27686_1_gram180_left : Option (Grid 12) := box27686_1_gram180_leftRows.map Grid.ofRows
private theorem box27686_1_gram180_left_eq : splitChild? row27686Orientation.signs box27686_1_gram180_run0 0 0 1 7 (-85399659460456) false = box27686_1_gram180_left := by decide +kernel

private def box27686_1_gram180_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram180_run0 0 0 1 7 (-85399659460456) true).map Grid.toRows)
private def box27686_1_gram180_right : Option (Grid 12) := box27686_1_gram180_rightRows.map Grid.ofRows
private theorem box27686_1_gram180_right_eq : splitChild? row27686Orientation.signs box27686_1_gram180_run0 0 0 1 7 (-85399659460456) true = box27686_1_gram180_right := by decide +kernel

private def box27686_1_gram181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram180_left.bind (run row27686Orientation.signs 7 0x9740974170314031914343717341))).map Grid.toRows)
private def box27686_1_gram181_run0 : Option (Grid 12) := box27686_1_gram181_run0Rows.map Grid.ofRows
private theorem box27686_1_gram181_run0_eq : (box27686_1_gram180_left.bind (run row27686Orientation.signs 7 0x9740974170314031914343717341)) = box27686_1_gram181_run0 := by decide +kernel

private theorem box27686_1_gram181_run : box27686_1_gram180_left.bind (run row27686Orientation.signs 7 0x9740974170314031914343717341) = box27686_1_gram181_run0 :=
  box27686_1_gram181_run0_eq

private def box27686_1_gram181_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram181_run0 0 0 1 10 (132902723294452) false).map Grid.toRows)
private def box27686_1_gram181_left : Option (Grid 12) := box27686_1_gram181_leftRows.map Grid.ofRows
private theorem box27686_1_gram181_left_eq : splitChild? row27686Orientation.signs box27686_1_gram181_run0 0 0 1 10 (132902723294452) false = box27686_1_gram181_left := by decide +kernel

private def box27686_1_gram181_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram181_run0 0 0 1 10 (132902723294452) true).map Grid.toRows)
private def box27686_1_gram181_right : Option (Grid 12) := box27686_1_gram181_rightRows.map Grid.ofRows
private theorem box27686_1_gram181_right_eq : splitChild? row27686Orientation.signs box27686_1_gram181_run0 0 0 1 10 (132902723294452) true = box27686_1_gram181_right := by decide +kernel

private def box27686_1_gram182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram181_left.bind (run row27686Orientation.signs 31 0x52b6b265b2a3b573a2735273ba81b781327073a8b398b198a387b7948793b19397839873703173a8b398879398739871537187a1a34187a375a1a471a371))).map Grid.toRows)
private def box27686_1_gram182_run0 : Option (Grid 12) := box27686_1_gram182_run0Rows.map Grid.ofRows
private theorem box27686_1_gram182_run0_eq : (box27686_1_gram181_left.bind (run row27686Orientation.signs 31 0x52b6b265b2a3b573a2735273ba81b781327073a8b398b198a387b7948793b19397839873703173a8b398879398739871537187a1a34187a375a1a471a371)) = box27686_1_gram182_run0 := by decide +kernel

private theorem box27686_1_gram182_run : box27686_1_gram181_left.bind (run row27686Orientation.signs 31 0x52b6b265b2a3b573a2735273ba81b781327073a8b398b198a387b7948793b19397839873703173a8b398879398739871537187a1a34187a375a1a471a371) = box27686_1_gram182_run0 :=
  box27686_1_gram182_run0_eq

def box27686_1_gram182 : Tree 12 := .close 31 0x52b6b265b2a3b573a2735273ba81b781327073a8b398b198a387b7948793b19397839873703173a8b398879398739871537187a1a34187a375a1a471a371
private theorem box27686_1_gram182_checked : box27686_1_gram182.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram181_left = true :=
  Tree.checkToFrom_close_eq box27686_1_gram182_run (by decide +kernel)

private def box27686_1_gram183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram181_right.bind (run row27686Orientation.signs 3 0x987187a3a371))).map Grid.toRows)
private def box27686_1_gram183_run0 : Option (Grid 12) := box27686_1_gram183_run0Rows.map Grid.ofRows
private theorem box27686_1_gram183_run0_eq : (box27686_1_gram181_right.bind (run row27686Orientation.signs 3 0x987187a3a371)) = box27686_1_gram183_run0 := by decide +kernel

private theorem box27686_1_gram183_run : box27686_1_gram181_right.bind (run row27686Orientation.signs 3 0x987187a3a371) = box27686_1_gram183_run0 :=
  box27686_1_gram183_run0_eq

private def box27686_1_gram183_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram183_run0 0 0 1 7 (-97275425418955) false).map Grid.toRows)
private def box27686_1_gram183_left : Option (Grid 12) := box27686_1_gram183_leftRows.map Grid.ofRows
private theorem box27686_1_gram183_left_eq : splitChild? row27686Orientation.signs box27686_1_gram183_run0 0 0 1 7 (-97275425418955) false = box27686_1_gram183_left := by decide +kernel

private def box27686_1_gram183_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram183_run0 0 0 1 7 (-97275425418955) true).map Grid.toRows)
private def box27686_1_gram183_right : Option (Grid 12) := box27686_1_gram183_rightRows.map Grid.ofRows
private theorem box27686_1_gram183_right_eq : splitChild? row27686Orientation.signs box27686_1_gram183_run0 0 0 1 7 (-97275425418955) true = box27686_1_gram183_right := by decide +kernel

private def box27686_1_gram184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram183_left.bind (run row27686Orientation.signs 20 0x52b6b2a3b573a27352733270b398b794b7839873874197319740914087a3849375a1a37173417031))).map Grid.toRows)
private def box27686_1_gram184_run0 : Option (Grid 12) := box27686_1_gram184_run0Rows.map Grid.ofRows
private theorem box27686_1_gram184_run0_eq : (box27686_1_gram183_left.bind (run row27686Orientation.signs 20 0x52b6b2a3b573a27352733270b398b794b7839873874197319740914087a3849375a1a37173417031)) = box27686_1_gram184_run0 := by decide +kernel

private theorem box27686_1_gram184_run : box27686_1_gram183_left.bind (run row27686Orientation.signs 20 0x52b6b2a3b573a27352733270b398b794b7839873874197319740914087a3849375a1a37173417031) = box27686_1_gram184_run0 :=
  box27686_1_gram184_run0_eq

def box27686_1_gram184 : Tree 12 := .close 20 0x52b6b2a3b573a27352733270b398b794b7839873874197319740914087a3849375a1a37173417031
private theorem box27686_1_gram184_checked : box27686_1_gram184.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram183_left = true :=
  Tree.checkToFrom_close_eq box27686_1_gram184_run (by decide +kernel)

private def box27686_1_gram185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram183_right.bind (run row27686Orientation.signs 20 0x52b6b2a3b573a2735273b398b794b78398733270974087a3879375a19871a3715371734197317031))).map Grid.toRows)
private def box27686_1_gram185_run0 : Option (Grid 12) := box27686_1_gram185_run0Rows.map Grid.ofRows
private theorem box27686_1_gram185_run0_eq : (box27686_1_gram183_right.bind (run row27686Orientation.signs 20 0x52b6b2a3b573a2735273b398b794b78398733270974087a3879375a19871a3715371734197317031)) = box27686_1_gram185_run0 := by decide +kernel

private theorem box27686_1_gram185_run : box27686_1_gram183_right.bind (run row27686Orientation.signs 20 0x52b6b2a3b573a2735273b398b794b78398733270974087a3879375a19871a3715371734197317031) = box27686_1_gram185_run0 :=
  box27686_1_gram185_run0_eq

def box27686_1_gram185 : Tree 12 := .close 20 0x52b6b2a3b573a2735273b398b794b78398733270974087a3879375a19871a3715371734197317031
private theorem box27686_1_gram185_checked : box27686_1_gram185.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram183_right = true :=
  Tree.checkToFrom_close_eq box27686_1_gram185_run (by decide +kernel)

def box27686_1_gram183 : Tree 12 := .split 3 0x987187a3a371 1 7 (-97275425418955) box27686_1_gram184 box27686_1_gram185
private theorem box27686_1_gram183_checked : box27686_1_gram183.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram181_right = true :=
  Tree.checkToFrom_split_eq box27686_1_gram183_run box27686_1_gram183_left_eq box27686_1_gram183_right_eq box27686_1_gram184_checked box27686_1_gram185_checked

def box27686_1_gram181 : Tree 12 := .split 7 0x9740974170314031914343717341 1 10 (132902723294452) box27686_1_gram182 box27686_1_gram183
private theorem box27686_1_gram181_checked : box27686_1_gram181.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram180_left = true :=
  Tree.checkToFrom_split_eq box27686_1_gram181_run box27686_1_gram181_left_eq box27686_1_gram181_right_eq box27686_1_gram182_checked box27686_1_gram183_checked

private def box27686_1_gram186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram180_right.bind (run row27686Orientation.signs 31 0x2173213032102173a0732130321021732130321021739741983197319140213032102173703140313210a97487a321739143a471a3715371437173419731))).map Grid.toRows)
private def box27686_1_gram186_run0 : Option (Grid 12) := box27686_1_gram186_run0Rows.map Grid.ofRows
private theorem box27686_1_gram186_run0_eq : (box27686_1_gram180_right.bind (run row27686Orientation.signs 31 0x2173213032102173a0732130321021732130321021739741983197319140213032102173703140313210a97487a321739143a471a3715371437173419731)) = box27686_1_gram186_run0 := by decide +kernel

private theorem box27686_1_gram186_run : box27686_1_gram180_right.bind (run row27686Orientation.signs 31 0x2173213032102173a0732130321021732130321021739741983197319140213032102173703140313210a97487a321739143a471a3715371437173419731) = box27686_1_gram186_run0 :=
  box27686_1_gram186_run0_eq

private def box27686_1_gram186_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram186_run0 0 0 1 10 (132902723294452) false).map Grid.toRows)
private def box27686_1_gram186_left : Option (Grid 12) := box27686_1_gram186_leftRows.map Grid.ofRows
private theorem box27686_1_gram186_left_eq : splitChild? row27686Orientation.signs box27686_1_gram186_run0 0 0 1 10 (132902723294452) false = box27686_1_gram186_left := by decide +kernel

private def box27686_1_gram186_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram186_run0 0 0 1 10 (132902723294452) true).map Grid.toRows)
private def box27686_1_gram186_right : Option (Grid 12) := box27686_1_gram186_rightRows.map Grid.ofRows
private theorem box27686_1_gram186_right_eq : splitChild? row27686Orientation.signs box27686_1_gram186_run0 0 0 1 10 (132902723294452) true = box27686_1_gram186_right := by decide +kernel

private def box27686_1_gram187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram186_left.bind (run row27686Orientation.signs 24 0x602161a5a62161a5a273a621321061a52173a621a9406152a041a02121303210a2735273703287a175a1a47121303210))).map Grid.toRows)
private def box27686_1_gram187_run0 : Option (Grid 12) := box27686_1_gram187_run0Rows.map Grid.ofRows
private theorem box27686_1_gram187_run0_eq : (box27686_1_gram186_left.bind (run row27686Orientation.signs 24 0x602161a5a62161a5a273a621321061a52173a621a9406152a041a02121303210a2735273703287a175a1a47121303210)) = box27686_1_gram187_run0 := by decide +kernel

private theorem box27686_1_gram187_run : box27686_1_gram186_left.bind (run row27686Orientation.signs 24 0x602161a5a62161a5a273a621321061a52173a621a9406152a041a02121303210a2735273703287a175a1a47121303210) = box27686_1_gram187_run0 :=
  box27686_1_gram187_run0_eq

private def box27686_1_gram187_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram187_run0 0 0 1 7 (-73523893501957) false).map Grid.toRows)
private def box27686_1_gram187_left : Option (Grid 12) := box27686_1_gram187_leftRows.map Grid.ofRows
private theorem box27686_1_gram187_left_eq : splitChild? row27686Orientation.signs box27686_1_gram187_run0 0 0 1 7 (-73523893501957) false = box27686_1_gram187_left := by decide +kernel

private def box27686_1_gram187_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram187_run0 0 0 1 7 (-73523893501957) true).map Grid.toRows)
private def box27686_1_gram187_right : Option (Grid 12) := box27686_1_gram187_rightRows.map Grid.ofRows
private theorem box27686_1_gram187_right_eq : splitChild? row27686Orientation.signs box27686_1_gram187_run0 0 0 1 7 (-73523893501957) true = box27686_1_gram187_right := by decide +kernel

private def box27686_1_gram188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram187_left.bind (run row27686Orientation.signs 24 0x9673769263729762769163219740914021309610321097a392a3a983a27392732173914390439871a371437197417341))).map Grid.toRows)
private def box27686_1_gram188_run0 : Option (Grid 12) := box27686_1_gram188_run0Rows.map Grid.ofRows
private theorem box27686_1_gram188_run0_eq : (box27686_1_gram187_left.bind (run row27686Orientation.signs 24 0x9673769263729762769163219740914021309610321097a392a3a983a27392732173914390439871a371437197417341)) = box27686_1_gram188_run0 := by decide +kernel

private theorem box27686_1_gram188_run : box27686_1_gram187_left.bind (run row27686Orientation.signs 24 0x9673769263729762769163219740914021309610321097a392a3a983a27392732173914390439871a371437197417341) = box27686_1_gram188_run0 :=
  box27686_1_gram188_run0_eq

def box27686_1_gram188 : Tree 12 := .close 24 0x9673769263729762769163219740914021309610321097a392a3a983a27392732173914390439871a371437197417341
private theorem box27686_1_gram188_checked : box27686_1_gram188.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram187_left = true :=
  Tree.checkToFrom_close_eq box27686_1_gram188_run (by decide +kernel)

private def box27686_1_gram189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram187_right.bind (run row27686Orientation.signs 13 0x7691967197617621974021309610321021739143904376a24371))).map Grid.toRows)
private def box27686_1_gram189_run0 : Option (Grid 12) := box27686_1_gram189_run0Rows.map Grid.ofRows
private theorem box27686_1_gram189_run0_eq : (box27686_1_gram187_right.bind (run row27686Orientation.signs 13 0x7691967197617621974021309610321021739143904376a24371)) = box27686_1_gram189_run0 := by decide +kernel

private theorem box27686_1_gram189_run : box27686_1_gram187_right.bind (run row27686Orientation.signs 13 0x7691967197617621974021309610321021739143904376a24371) = box27686_1_gram189_run0 :=
  box27686_1_gram189_run0_eq

def box27686_1_gram189 : Tree 12 := .close 13 0x7691967197617621974021309610321021739143904376a24371
private theorem box27686_1_gram189_checked : box27686_1_gram189.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram187_right = true :=
  Tree.checkToFrom_close_eq box27686_1_gram189_run (by decide +kernel)

def box27686_1_gram187 : Tree 12 := .split 24 0x602161a5a62161a5a273a621321061a52173a621a9406152a041a02121303210a2735273703287a175a1a47121303210 1 7 (-73523893501957) box27686_1_gram188 box27686_1_gram189
private theorem box27686_1_gram187_checked : box27686_1_gram187.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram186_left = true :=
  Tree.checkToFrom_split_eq box27686_1_gram187_run box27686_1_gram187_left_eq box27686_1_gram187_right_eq box27686_1_gram188_checked box27686_1_gram189_checked

private def box27686_1_gram190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram186_right.bind (run row27686Orientation.signs 32 0x632163b996b8b39898b661a5a693a983a3828261862163219610321086b998b661a5827321736372607296718261a621862176216021a9402130321061a5a2738273217376a276327032a0515041a62163212130321061a5a273217363525471a6212130321061a587a3a27352732173637287a175a1a471a37121303210))).map Grid.toRows)
private def box27686_1_gram190_run0 : Option (Grid 12) := box27686_1_gram190_run0Rows.map Grid.ofRows
private theorem box27686_1_gram190_run0_eq : (box27686_1_gram186_right.bind (run row27686Orientation.signs 32 0x632163b996b8b39898b661a5a693a983a3828261862163219610321086b998b661a5827321736372607296718261a621862176216021a9402130321061a5a2738273217376a276327032a0515041a62163212130321061a5a273217363525471a6212130321061a587a3a27352732173637287a175a1a471a37121303210)) = box27686_1_gram190_run0 := by decide +kernel

private def box27686_1_gram190_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram190_run0.bind (run row27686Orientation.signs 31 0x632163b996b8b39898b661a5a693a983a3828261862163219610321086b998b661a5827321736372607296718261a621862176216021a9402130321061a5))).map Grid.toRows)
private def box27686_1_gram190_run32 : Option (Grid 12) := box27686_1_gram190_run32Rows.map Grid.ofRows
private theorem box27686_1_gram190_run32_eq : (box27686_1_gram190_run0.bind (run row27686Orientation.signs 31 0x632163b996b8b39898b661a5a693a983a3828261862163219610321086b998b661a5827321736372607296718261a621862176216021a9402130321061a5)) = box27686_1_gram190_run32 := by decide +kernel

private theorem box27686_1_gram190_run : box27686_1_gram186_right.bind (run row27686Orientation.signs 63 0x632163b996b8b39898b661a5a693a983a3828261862163219610321086b998b661a5827321736372607296718261a621862176216021a9402130321061a5a2738273217376a276327032a0515041a62163212130321061a5a273217363525471a6212130321061a587a3a27352732173637287a175a1a471a37121303210) = box27686_1_gram190_run32 :=
  run_from_eq row27686Orientation.signs 32 31 0x632163b996b8b39898b661a5a693a983a3828261862163219610321086b998b661a5827321736372607296718261a621862176216021a9402130321061a5a2738273217376a276327032a0515041a62163212130321061a5a273217363525471a6212130321061a587a3a27352732173637287a175a1a471a37121303210 box27686_1_gram190_run0_eq (box27686_1_gram190_run32_eq)

def box27686_1_gram190 : Tree 12 := .close 63 0x632163b996b8b39898b661a5a693a983a3828261862163219610321086b998b661a5827321736372607296718261a621862176216021a9402130321061a5a2738273217376a276327032a0515041a62163212130321061a5a273217363525471a6212130321061a587a3a27352732173637287a175a1a471a37121303210
private theorem box27686_1_gram190_checked : box27686_1_gram190.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram186_right = true :=
  Tree.checkToFrom_close_eq box27686_1_gram190_run (by decide +kernel)

def box27686_1_gram186 : Tree 12 := .split 31 0x2173213032102173a0732130321021732130321021739741983197319140213032102173703140313210a97487a321739143a471a3715371437173419731 1 10 (132902723294452) box27686_1_gram187 box27686_1_gram190
private theorem box27686_1_gram186_checked : box27686_1_gram186.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram180_right = true :=
  Tree.checkToFrom_split_eq box27686_1_gram186_run box27686_1_gram186_left_eq box27686_1_gram186_right_eq box27686_1_gram187_checked box27686_1_gram190_checked

def box27686_1_gram180 : Tree 12 := .split 2 0x32704375 1 7 (-85399659460456) box27686_1_gram181 box27686_1_gram186
theorem box27686_1_gram180_checked : box27686_1_gram180.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram179_left = true :=
  Tree.checkToFrom_split_eq box27686_1_gram180_run box27686_1_gram180_left_eq box27686_1_gram180_right_eq box27686_1_gram181_checked box27686_1_gram186_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
