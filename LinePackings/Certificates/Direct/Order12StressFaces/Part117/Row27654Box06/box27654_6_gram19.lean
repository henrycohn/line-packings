module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27654Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27654Box06.Bounds

/-! # Gram checks for row 27654 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27654_6_gram19_run : box27654_6_gram1_right.bind (run row27654Orientation.signs 0 0x0) = box27654_6_gram1_right :=
  run_from_zero row27654Orientation.signs 0 box27654_6_gram1_right

private def box27654_6_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_6_gram1_right 0 0 0 7 (68803698755954) false).map Grid.toRows)
private def box27654_6_gram19_left : Option (Grid 12) := box27654_6_gram19_leftRows.map Grid.ofRows
private theorem box27654_6_gram19_left_eq : splitChild? row27654Orientation.signs box27654_6_gram1_right 0 0 0 7 (68803698755954) false = box27654_6_gram19_left := by decide +kernel

private def box27654_6_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_6_gram1_right 0 0 0 7 (68803698755954) true).map Grid.toRows)
private def box27654_6_gram19_right : Option (Grid 12) := box27654_6_gram19_rightRows.map Grid.ofRows
private theorem box27654_6_gram19_right_eq : splitChild? row27654Orientation.signs box27654_6_gram1_right 0 0 0 7 (68803698755954) true = box27654_6_gram19_right := by decide +kernel

private def box27654_6_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_6_gram19_left.bind (run row27654Orientation.signs 17 0xb084b082b0724081807184909870847087208710b287807287908490987097408720))).map Grid.toRows)
private def box27654_6_gram20_run0 : Option (Grid 12) := box27654_6_gram20_run0Rows.map Grid.ofRows
private theorem box27654_6_gram20_run0_eq : (box27654_6_gram19_left.bind (run row27654Orientation.signs 17 0xb084b082b0724081807184909870847087208710b287807287908490987097408720)) = box27654_6_gram20_run0 := by decide +kernel

private theorem box27654_6_gram20_run : box27654_6_gram19_left.bind (run row27654Orientation.signs 17 0xb084b082b0724081807184909870847087208710b287807287908490987097408720) = box27654_6_gram20_run0 :=
  box27654_6_gram20_run0_eq

def box27654_6_gram20 : Tree 12 := .close 17 0xb084b082b0724081807184909870847087208710b287807287908490987097408720
private theorem box27654_6_gram20_checked : box27654_6_gram20.checkToFrom row27654Orientation.signs (fun _ => false) box27654_6_gram19_left = true :=
  Tree.checkToFrom_close_eq box27654_6_gram20_run (by decide +kernel)

private theorem box27654_6_gram21_run : box27654_6_gram19_right.bind (run row27654Orientation.signs 0 0x0) = box27654_6_gram19_right :=
  run_from_zero row27654Orientation.signs 0 box27654_6_gram19_right

private def box27654_6_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_6_gram19_right 0 0 1 7 (-60198106232490) false).map Grid.toRows)
private def box27654_6_gram21_left : Option (Grid 12) := box27654_6_gram21_leftRows.map Grid.ofRows
private theorem box27654_6_gram21_left_eq : splitChild? row27654Orientation.signs box27654_6_gram19_right 0 0 1 7 (-60198106232490) false = box27654_6_gram21_left := by decide +kernel

private def box27654_6_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_6_gram19_right 0 0 1 7 (-60198106232490) true).map Grid.toRows)
private def box27654_6_gram21_right : Option (Grid 12) := box27654_6_gram21_rightRows.map Grid.ofRows
private theorem box27654_6_gram21_right_eq : splitChild? row27654Orientation.signs box27654_6_gram19_right 0 0 1 7 (-60198106232490) true = box27654_6_gram21_right := by decide +kernel

private theorem box27654_6_gram22_run : box27654_6_gram21_left.bind (run row27654Orientation.signs 0 0x0) = box27654_6_gram21_left :=
  run_from_zero row27654Orientation.signs 0 box27654_6_gram21_left

private def box27654_6_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_6_gram21_left 0 0 0 7 (91681040534573) false).map Grid.toRows)
private def box27654_6_gram22_left : Option (Grid 12) := box27654_6_gram22_leftRows.map Grid.ofRows
private theorem box27654_6_gram22_left_eq : splitChild? row27654Orientation.signs box27654_6_gram21_left 0 0 0 7 (91681040534573) false = box27654_6_gram22_left := by decide +kernel

private def box27654_6_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_6_gram21_left 0 0 0 7 (91681040534573) true).map Grid.toRows)
private def box27654_6_gram22_right : Option (Grid 12) := box27654_6_gram22_rightRows.map Grid.ofRows
private theorem box27654_6_gram22_right_eq : splitChild? row27654Orientation.signs box27654_6_gram21_left 0 0 0 7 (91681040534573) true = box27654_6_gram22_right := by decide +kernel

private def box27654_6_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_6_gram22_left.bind (run row27654Orientation.signs 2 0x87208072))).map Grid.toRows)
private def box27654_6_gram23_run0 : Option (Grid 12) := box27654_6_gram23_run0Rows.map Grid.ofRows
private theorem box27654_6_gram23_run0_eq : (box27654_6_gram22_left.bind (run row27654Orientation.signs 2 0x87208072)) = box27654_6_gram23_run0 := by decide +kernel

private theorem box27654_6_gram23_run : box27654_6_gram22_left.bind (run row27654Orientation.signs 2 0x87208072) = box27654_6_gram23_run0 :=
  box27654_6_gram23_run0_eq

private def box27654_6_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_6_gram23_run0 0 0 1 7 (-80265105305746) false).map Grid.toRows)
private def box27654_6_gram23_left : Option (Grid 12) := box27654_6_gram23_leftRows.map Grid.ofRows
private theorem box27654_6_gram23_left_eq : splitChild? row27654Orientation.signs box27654_6_gram23_run0 0 0 1 7 (-80265105305746) false = box27654_6_gram23_left := by decide +kernel

private def box27654_6_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_6_gram23_run0 0 0 1 7 (-80265105305746) true).map Grid.toRows)
private def box27654_6_gram23_right : Option (Grid 12) := box27654_6_gram23_rightRows.map Grid.ofRows
private theorem box27654_6_gram23_right_eq : splitChild? row27654Orientation.signs box27654_6_gram23_run0 0 0 1 7 (-80265105305746) true = box27654_6_gram23_right := by decide +kernel

private def box27654_6_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_6_gram23_left.bind (run row27654Orientation.signs 32 0x80b7b084b0728072b2812130321082b7b175b281847187218790849098708470b540213032108475b175b172b0728072857187215021879098702130872085b7b287b576807287908490328032707310b6a9b9867382807287909870b9408720b6a9b983b0728072b352879032809870b9408720b2878593b0728072847187909870b287b97480729541879098709170974097419140b07454714071))).map Grid.toRows)
private def box27654_6_gram24_run0 : Option (Grid 12) := box27654_6_gram24_run0Rows.map Grid.ofRows
private theorem box27654_6_gram24_run0_eq : (box27654_6_gram23_left.bind (run row27654Orientation.signs 32 0x80b7b084b0728072b2812130321082b7b175b281847187218790849098708470b540213032108475b175b172b0728072857187215021879098702130872085b7b287b576807287908490328032707310b6a9b9867382807287909870b9408720b6a9b983b0728072b352879032809870b9408720b2878593b0728072847187909870b287b97480729541879098709170974097419140b07454714071)) = box27654_6_gram24_run0 := by decide +kernel

private def box27654_6_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_6_gram24_run0.bind (run row27654Orientation.signs 32 0x80b7b084b0728072b2812130321082b7b175b281847187218790849098708470b540213032108475b175b172b0728072857187215021879098702130872085b7b287b576807287908490328032707310b6a9b9867382807287909870))).map Grid.toRows)
private def box27654_6_gram24_run32 : Option (Grid 12) := box27654_6_gram24_run32Rows.map Grid.ofRows
private theorem box27654_6_gram24_run32_eq : (box27654_6_gram24_run0.bind (run row27654Orientation.signs 32 0x80b7b084b0728072b2812130321082b7b175b281847187218790849098708470b540213032108475b175b172b0728072857187215021879098702130872085b7b287b576807287908490328032707310b6a9b9867382807287909870)) = box27654_6_gram24_run32 := by decide +kernel

private def box27654_6_gram24_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_6_gram24_run32.bind (run row27654Orientation.signs 14 0x80b7b084b0728072b2812130321082b7b175b2818471872187908490))).map Grid.toRows)
private def box27654_6_gram24_run64 : Option (Grid 12) := box27654_6_gram24_run64Rows.map Grid.ofRows
private theorem box27654_6_gram24_run64_eq : (box27654_6_gram24_run32.bind (run row27654Orientation.signs 14 0x80b7b084b0728072b2812130321082b7b175b2818471872187908490)) = box27654_6_gram24_run64 := by decide +kernel

private theorem box27654_6_gram24_run : box27654_6_gram23_left.bind (run row27654Orientation.signs 78 0x80b7b084b0728072b2812130321082b7b175b281847187218790849098708470b540213032108475b175b172b0728072857187215021879098702130872085b7b287b576807287908490328032707310b6a9b9867382807287909870b9408720b6a9b983b0728072b352879032809870b9408720b2878593b0728072847187909870b287b97480729541879098709170974097419140b07454714071) = box27654_6_gram24_run64 :=
  run_from_eq row27654Orientation.signs 32 46 0x80b7b084b0728072b2812130321082b7b175b281847187218790849098708470b540213032108475b175b172b0728072857187215021879098702130872085b7b287b576807287908490328032707310b6a9b9867382807287909870b9408720b6a9b983b0728072b352879032809870b9408720b2878593b0728072847187909870b287b97480729541879098709170974097419140b07454714071 box27654_6_gram24_run0_eq (run_from_eq row27654Orientation.signs 32 14 0x80b7b084b0728072b2812130321082b7b175b281847187218790849098708470b540213032108475b175b172b0728072857187215021879098702130872085b7b287b576807287908490328032707310b6a9b9867382807287909870 box27654_6_gram24_run32_eq (box27654_6_gram24_run64_eq))

def box27654_6_gram24 : Tree 12 := .close 78 0x80b7b084b0728072b2812130321082b7b175b281847187218790849098708470b540213032108475b175b172b0728072857187215021879098702130872085b7b287b576807287908490328032707310b6a9b9867382807287909870b9408720b6a9b983b0728072b352879032809870b9408720b2878593b0728072847187909870b287b97480729541879098709170974097419140b07454714071
private theorem box27654_6_gram24_checked : box27654_6_gram24.checkToFrom row27654Orientation.signs (fun _ => false) box27654_6_gram23_left = true :=
  Tree.checkToFrom_close_eq box27654_6_gram24_run (by decide +kernel)

private def box27654_6_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_6_gram23_right.bind (run row27654Orientation.signs 23 0x40b8847580b48593b0738071954184909870b3709170974087208710731085b7b074738280728471547140718710))).map Grid.toRows)
private def box27654_6_gram25_run0 : Option (Grid 12) := box27654_6_gram25_run0Rows.map Grid.ofRows
private theorem box27654_6_gram25_run0_eq : (box27654_6_gram23_right.bind (run row27654Orientation.signs 23 0x40b8847580b48593b0738071954184909870b3709170974087208710731085b7b074738280728471547140718710)) = box27654_6_gram25_run0 := by decide +kernel

private theorem box27654_6_gram25_run : box27654_6_gram23_right.bind (run row27654Orientation.signs 23 0x40b8847580b48593b0738071954184909870b3709170974087208710731085b7b074738280728471547140718710) = box27654_6_gram25_run0 :=
  box27654_6_gram25_run0_eq

def box27654_6_gram25 : Tree 12 := .close 23 0x40b8847580b48593b0738071954184909870b3709170974087208710731085b7b074738280728471547140718710
private theorem box27654_6_gram25_checked : box27654_6_gram25.checkToFrom row27654Orientation.signs (fun _ => false) box27654_6_gram23_right = true :=
  Tree.checkToFrom_close_eq box27654_6_gram25_run (by decide +kernel)

def box27654_6_gram23 : Tree 12 := .split 2 0x87208072 1 7 (-80265105305746) box27654_6_gram24 box27654_6_gram25
private theorem box27654_6_gram23_checked : box27654_6_gram23.checkToFrom row27654Orientation.signs (fun _ => false) box27654_6_gram22_left = true :=
  Tree.checkToFrom_split_eq box27654_6_gram23_run box27654_6_gram23_left_eq box27654_6_gram23_right_eq box27654_6_gram24_checked box27654_6_gram25_checked

private theorem box27654_6_gram26_run : box27654_6_gram22_right.bind (run row27654Orientation.signs 0 0x0) = box27654_6_gram22_right :=
  run_from_zero row27654Orientation.signs 0 box27654_6_gram22_right

private def box27654_6_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_6_gram22_right 0 0 1 7 (-80265105305746) false).map Grid.toRows)
private def box27654_6_gram26_left : Option (Grid 12) := box27654_6_gram26_leftRows.map Grid.ofRows
private theorem box27654_6_gram26_left_eq : splitChild? row27654Orientation.signs box27654_6_gram22_right 0 0 1 7 (-80265105305746) false = box27654_6_gram26_left := by decide +kernel

private def box27654_6_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_6_gram22_right 0 0 1 7 (-80265105305746) true).map Grid.toRows)
private def box27654_6_gram26_right : Option (Grid 12) := box27654_6_gram26_rightRows.map Grid.ofRows
private theorem box27654_6_gram26_right_eq : splitChild? row27654Orientation.signs box27654_6_gram22_right 0 0 1 7 (-80265105305746) true = box27654_6_gram26_right := by decide +kernel

private theorem box27654_6_gram27_run : box27654_6_gram26_left.bind (run row27654Orientation.signs 0 0x0) = box27654_6_gram26_left :=
  run_from_zero row27654Orientation.signs 0 box27654_6_gram26_left

private def box27654_6_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_6_gram26_left 0 0 0 7 (103119711423883) false).map Grid.toRows)
private def box27654_6_gram27_left : Option (Grid 12) := box27654_6_gram27_leftRows.map Grid.ofRows
private theorem box27654_6_gram27_left_eq : splitChild? row27654Orientation.signs box27654_6_gram26_left 0 0 0 7 (103119711423883) false = box27654_6_gram27_left := by decide +kernel

private def box27654_6_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_6_gram26_left 0 0 0 7 (103119711423883) true).map Grid.toRows)
private def box27654_6_gram27_right : Option (Grid 12) := box27654_6_gram27_rightRows.map Grid.ofRows
private theorem box27654_6_gram27_right_eq : splitChild? row27654Orientation.signs box27654_6_gram26_left 0 0 0 7 (103119711423883) true = box27654_6_gram27_right := by decide +kernel

private def box27654_6_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_6_gram27_left.bind (run row27654Orientation.signs 2 0x42b7b287))).map Grid.toRows)
private def box27654_6_gram28_run0 : Option (Grid 12) := box27654_6_gram28_run0Rows.map Grid.ofRows
private theorem box27654_6_gram28_run0_eq : (box27654_6_gram27_left.bind (run row27654Orientation.signs 2 0x42b7b287)) = box27654_6_gram28_run0 := by decide +kernel

private theorem box27654_6_gram28_run : box27654_6_gram27_left.bind (run row27654Orientation.signs 2 0x42b7b287) = box27654_6_gram28_run0 :=
  box27654_6_gram28_run0_eq

private def box27654_6_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_6_gram28_run0 0 0 1 7 (-90298604842374) false).map Grid.toRows)
private def box27654_6_gram28_left : Option (Grid 12) := box27654_6_gram28_leftRows.map Grid.ofRows
private theorem box27654_6_gram28_left_eq : splitChild? row27654Orientation.signs box27654_6_gram28_run0 0 0 1 7 (-90298604842374) false = box27654_6_gram28_left := by decide +kernel

private def box27654_6_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_6_gram28_run0 0 0 1 7 (-90298604842374) true).map Grid.toRows)
private def box27654_6_gram28_right : Option (Grid 12) := box27654_6_gram28_rightRows.map Grid.ofRows
private theorem box27654_6_gram28_right_eq : splitChild? row27654Orientation.signs box27654_6_gram28_run0 0 0 1 7 (-90298604842374) true = box27654_6_gram28_right := by decide +kernel

private def box27654_6_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_6_gram28_left.bind (run row27654Orientation.signs 21 0xb175a097b97498709740b5409753b072b352a45173415341327043509540547150717341872121707310))).map Grid.toRows)
private def box27654_6_gram29_run0 : Option (Grid 12) := box27654_6_gram29_run0Rows.map Grid.ofRows
private theorem box27654_6_gram29_run0_eq : (box27654_6_gram28_left.bind (run row27654Orientation.signs 21 0xb175a097b97498709740b5409753b072b352a45173415341327043509540547150717341872121707310)) = box27654_6_gram29_run0 := by decide +kernel

private theorem box27654_6_gram29_run : box27654_6_gram28_left.bind (run row27654Orientation.signs 21 0xb175a097b97498709740b5409753b072b352a45173415341327043509540547150717341872121707310) = box27654_6_gram29_run0 :=
  box27654_6_gram29_run0_eq

private def box27654_6_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_6_gram29_run0 0 0 0 7 (97400375979228) false).map Grid.toRows)
private def box27654_6_gram29_left : Option (Grid 12) := box27654_6_gram29_leftRows.map Grid.ofRows
private theorem box27654_6_gram29_left_eq : splitChild? row27654Orientation.signs box27654_6_gram29_run0 0 0 0 7 (97400375979228) false = box27654_6_gram29_left := by decide +kernel

private def box27654_6_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_6_gram29_run0 0 0 0 7 (97400375979228) true).map Grid.toRows)
private def box27654_6_gram29_right : Option (Grid 12) := box27654_6_gram29_rightRows.map Grid.ofRows
private theorem box27654_6_gram29_right_eq : splitChild? row27654Orientation.signs box27654_6_gram29_run0 0 0 0 7 (97400375979228) true = box27654_6_gram29_right := by decide +kernel

private def box27654_6_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_6_gram29_left.bind (run row27654Orientation.signs 22 0xa950954050a9a09790a5a0b4b0845074849380739852853284324371b0714071872192703270217097407310))).map Grid.toRows)
private def box27654_6_gram30_run0 : Option (Grid 12) := box27654_6_gram30_run0Rows.map Grid.ofRows
private theorem box27654_6_gram30_run0_eq : (box27654_6_gram29_left.bind (run row27654Orientation.signs 22 0xa950954050a9a09790a5a0b4b0845074849380739852853284324371b0714071872192703270217097407310)) = box27654_6_gram30_run0 := by decide +kernel

private theorem box27654_6_gram30_run : box27654_6_gram29_left.bind (run row27654Orientation.signs 22 0xa950954050a9a09790a5a0b4b0845074849380739852853284324371b0714071872192703270217097407310) = box27654_6_gram30_run0 :=
  box27654_6_gram30_run0_eq

def box27654_6_gram30 : Tree 12 := .close 22 0xa950954050a9a09790a5a0b4b0845074849380739852853284324371b0714071872192703270217097407310
private theorem box27654_6_gram30_checked : box27654_6_gram30.checkToFrom row27654Orientation.signs (fun _ => false) box27654_6_gram29_left = true :=
  Tree.checkToFrom_close_eq box27654_6_gram30_run (by decide +kernel)

private def box27654_6_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_6_gram29_right.bind (run row27654Orientation.signs 32 0x95bab983b352b2815341b2703270b940b5409540b0a950a9a095b175b98390539852b352b532b2814371b0717341534143509540b287b175b53285325071872192703270b170217097407310))).map Grid.toRows)
private def box27654_6_gram31_run0 : Option (Grid 12) := box27654_6_gram31_run0Rows.map Grid.ofRows
private theorem box27654_6_gram31_run0_eq : (box27654_6_gram29_right.bind (run row27654Orientation.signs 32 0x95bab983b352b2815341b2703270b940b5409540b0a950a9a095b175b98390539852b352b532b2814371b0717341534143509540b287b175b53285325071872192703270b170217097407310)) = box27654_6_gram31_run0 := by decide +kernel

private def box27654_6_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_6_gram31_run0.bind (run row27654Orientation.signs 6 0x95bab983b352b2815341b270))).map Grid.toRows)
private def box27654_6_gram31_run32 : Option (Grid 12) := box27654_6_gram31_run32Rows.map Grid.ofRows
private theorem box27654_6_gram31_run32_eq : (box27654_6_gram31_run0.bind (run row27654Orientation.signs 6 0x95bab983b352b2815341b270)) = box27654_6_gram31_run32 := by decide +kernel

private theorem box27654_6_gram31_run : box27654_6_gram29_right.bind (run row27654Orientation.signs 38 0x95bab983b352b2815341b2703270b940b5409540b0a950a9a095b175b98390539852b352b532b2814371b0717341534143509540b287b175b53285325071872192703270b170217097407310) = box27654_6_gram31_run32 :=
  run_from_eq row27654Orientation.signs 32 6 0x95bab983b352b2815341b2703270b940b5409540b0a950a9a095b175b98390539852b352b532b2814371b0717341534143509540b287b175b53285325071872192703270b170217097407310 box27654_6_gram31_run0_eq (box27654_6_gram31_run32_eq)

def box27654_6_gram31 : Tree 12 := .close 38 0x95bab983b352b2815341b2703270b940b5409540b0a950a9a095b175b98390539852b352b532b2814371b0717341534143509540b287b175b53285325071872192703270b170217097407310
private theorem box27654_6_gram31_checked : box27654_6_gram31.checkToFrom row27654Orientation.signs (fun _ => false) box27654_6_gram29_right = true :=
  Tree.checkToFrom_close_eq box27654_6_gram31_run (by decide +kernel)

def box27654_6_gram29 : Tree 12 := .split 21 0xb175a097b97498709740b5409753b072b352a45173415341327043509540547150717341872121707310 0 7 (97400375979228) box27654_6_gram30 box27654_6_gram31
private theorem box27654_6_gram29_checked : box27654_6_gram29.checkToFrom row27654Orientation.signs (fun _ => false) box27654_6_gram28_left = true :=
  Tree.checkToFrom_split_eq box27654_6_gram29_run box27654_6_gram29_left_eq box27654_6_gram29_right_eq box27654_6_gram30_checked box27654_6_gram31_checked

private def box27654_6_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_6_gram28_right.bind (run row27654Orientation.signs 27 0xb094b983b372b072b281987187213270b17021707310b0a5a095b9742174a052507173414270974095404310b1745074547150714071))).map Grid.toRows)
private def box27654_6_gram32_run0 : Option (Grid 12) := box27654_6_gram32_run0Rows.map Grid.ofRows
private theorem box27654_6_gram32_run0_eq : (box27654_6_gram28_right.bind (run row27654Orientation.signs 27 0xb094b983b372b072b281987187213270b17021707310b0a5a095b9742174a052507173414270974095404310b1745074547150714071)) = box27654_6_gram32_run0 := by decide +kernel

private theorem box27654_6_gram32_run : box27654_6_gram28_right.bind (run row27654Orientation.signs 27 0xb094b983b372b072b281987187213270b17021707310b0a5a095b9742174a052507173414270974095404310b1745074547150714071) = box27654_6_gram32_run0 :=
  box27654_6_gram32_run0_eq

def box27654_6_gram32 : Tree 12 := .close 27 0xb094b983b372b072b281987187213270b17021707310b0a5a095b9742174a052507173414270974095404310b1745074547150714071
private theorem box27654_6_gram32_checked : box27654_6_gram32.checkToFrom row27654Orientation.signs (fun _ => false) box27654_6_gram28_right = true :=
  Tree.checkToFrom_close_eq box27654_6_gram32_run (by decide +kernel)

def box27654_6_gram28 : Tree 12 := .split 2 0x42b7b287 1 7 (-90298604842374) box27654_6_gram29 box27654_6_gram32
private theorem box27654_6_gram28_checked : box27654_6_gram28.checkToFrom row27654Orientation.signs (fun _ => false) box27654_6_gram27_left = true :=
  Tree.checkToFrom_split_eq box27654_6_gram28_run box27654_6_gram28_left_eq box27654_6_gram28_right_eq box27654_6_gram29_checked box27654_6_gram32_checked

private theorem box27654_6_gram33_run : box27654_6_gram27_right.bind (run row27654Orientation.signs 0 0x0) = box27654_6_gram27_right :=
  run_from_zero row27654Orientation.signs 0 box27654_6_gram27_right

private def box27654_6_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_6_gram27_right 0 0 1 7 (-90298604842374) false).map Grid.toRows)
private def box27654_6_gram33_left : Option (Grid 12) := box27654_6_gram33_leftRows.map Grid.ofRows
private theorem box27654_6_gram33_left_eq : splitChild? row27654Orientation.signs box27654_6_gram27_right 0 0 1 7 (-90298604842374) false = box27654_6_gram33_left := by decide +kernel

private def box27654_6_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_6_gram27_right 0 0 1 7 (-90298604842374) true).map Grid.toRows)
private def box27654_6_gram33_right : Option (Grid 12) := box27654_6_gram33_rightRows.map Grid.ofRows
private theorem box27654_6_gram33_right_eq : splitChild? row27654Orientation.signs box27654_6_gram27_right 0 0 1 7 (-90298604842374) true = box27654_6_gram33_right := by decide +kernel

private def box27654_6_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_6_gram33_left.bind (run row27654Orientation.signs 32 0xa451954085baa495b175a8b2a152a052b532b281a295b17592539053b352b5323270b170954097539053b0727341534143509540b28754715071872121707310))).map Grid.toRows)
private def box27654_6_gram34_run0 : Option (Grid 12) := box27654_6_gram34_run0Rows.map Grid.ofRows
private theorem box27654_6_gram34_run0_eq : (box27654_6_gram33_left.bind (run row27654Orientation.signs 32 0xa451954085baa495b175a8b2a152a052b532b281a295b17592539053b352b5323270b170954097539053b0727341534143509540b28754715071872121707310)) = box27654_6_gram34_run0 := by decide +kernel

private theorem box27654_6_gram34_run : box27654_6_gram33_left.bind (run row27654Orientation.signs 32 0xa451954085baa495b175a8b2a152a052b532b281a295b17592539053b352b5323270b170954097539053b0727341534143509540b28754715071872121707310) = box27654_6_gram34_run0 :=
  box27654_6_gram34_run0_eq

private def box27654_6_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_6_gram34_run0 0 0 0 7 (108839046868538) false).map Grid.toRows)
private def box27654_6_gram34_left : Option (Grid 12) := box27654_6_gram34_leftRows.map Grid.ofRows
private theorem box27654_6_gram34_left_eq : splitChild? row27654Orientation.signs box27654_6_gram34_run0 0 0 0 7 (108839046868538) false = box27654_6_gram34_left := by decide +kernel

private def box27654_6_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_6_gram34_run0 0 0 0 7 (108839046868538) true).map Grid.toRows)
private def box27654_6_gram34_right : Option (Grid 12) := box27654_6_gram34_rightRows.map Grid.ofRows
private theorem box27654_6_gram34_right_eq : splitChild? row27654Orientation.signs box27654_6_gram34_run0 0 0 0 7 (108839046868538) true = box27654_6_gram34_right := by decide +kernel

private def box27654_6_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_6_gram34_left.bind (run row27654Orientation.signs 24 0xb983b382b352b590b270b9409540b0a950a9a095a0b4b9839852b352b281b07185baa097b175b974b532327097407310))).map Grid.toRows)
private def box27654_6_gram35_run0 : Option (Grid 12) := box27654_6_gram35_run0Rows.map Grid.ofRows
private theorem box27654_6_gram35_run0_eq : (box27654_6_gram34_left.bind (run row27654Orientation.signs 24 0xb983b382b352b590b270b9409540b0a950a9a095a0b4b9839852b352b281b07185baa097b175b974b532327097407310)) = box27654_6_gram35_run0 := by decide +kernel

private theorem box27654_6_gram35_run : box27654_6_gram34_left.bind (run row27654Orientation.signs 24 0xb983b382b352b590b270b9409540b0a950a9a095a0b4b9839852b352b281b07185baa097b175b974b532327097407310) = box27654_6_gram35_run0 :=
  box27654_6_gram35_run0_eq

def box27654_6_gram35 : Tree 12 := .close 24 0xb983b382b352b590b270b9409540b0a950a9a095a0b4b9839852b352b281b07185baa097b175b974b532327097407310
private theorem box27654_6_gram35_checked : box27654_6_gram35.checkToFrom row27654Orientation.signs (fun _ => false) box27654_6_gram34_left = true :=
  Tree.checkToFrom_close_eq box27654_6_gram35_run (by decide +kernel)

private def box27654_6_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_6_gram34_right.bind (run row27654Orientation.signs 32 0x90a59085a0b480b4b0a4a094b08490538471a4518541a490954085baa0b780b7a097a175a7b4b0849053a8b2b07298528452a152b532b281a451874185414031b321a490954085bab287a295b175a0b4b084849392539053a8b29852a152b53284328032b2814371b071507142318721b321927042703270b170217097407310))).map Grid.toRows)
private def box27654_6_gram36_run0 : Option (Grid 12) := box27654_6_gram36_run0Rows.map Grid.ofRows
private theorem box27654_6_gram36_run0_eq : (box27654_6_gram34_right.bind (run row27654Orientation.signs 32 0x90a59085a0b480b4b0a4a094b08490538471a4518541a490954085baa0b780b7a097a175a7b4b0849053a8b2b07298528452a152b532b281a451874185414031b321a490954085bab287a295b175a0b4b084849392539053a8b29852a152b53284328032b2814371b071507142318721b321927042703270b170217097407310)) = box27654_6_gram36_run0 := by decide +kernel

private def box27654_6_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_6_gram36_run0.bind (run row27654Orientation.signs 32 0x90a59085a0b480b4b0a4a094b08490538471a4518541a490954085baa0b780b7a097a175a7b4b0849053a8b2b07298528452a152b532b281a451874185414031))).map Grid.toRows)
private def box27654_6_gram36_run32 : Option (Grid 12) := box27654_6_gram36_run32Rows.map Grid.ofRows
private theorem box27654_6_gram36_run32_eq : (box27654_6_gram36_run0.bind (run row27654Orientation.signs 32 0x90a59085a0b480b4b0a4a094b08490538471a4518541a490954085baa0b780b7a097a175a7b4b0849053a8b2b07298528452a152b532b281a451874185414031)) = box27654_6_gram36_run32 := by decide +kernel

private theorem box27654_6_gram36_run : box27654_6_gram34_right.bind (run row27654Orientation.signs 64 0x90a59085a0b480b4b0a4a094b08490538471a4518541a490954085baa0b780b7a097a175a7b4b0849053a8b2b07298528452a152b532b281a451874185414031b321a490954085bab287a295b175a0b4b084849392539053a8b29852a152b53284328032b2814371b071507142318721b321927042703270b170217097407310) = box27654_6_gram36_run32 :=
  run_from_eq row27654Orientation.signs 32 32 0x90a59085a0b480b4b0a4a094b08490538471a4518541a490954085baa0b780b7a097a175a7b4b0849053a8b2b07298528452a152b532b281a451874185414031b321a490954085bab287a295b175a0b4b084849392539053a8b29852a152b53284328032b2814371b071507142318721b321927042703270b170217097407310 box27654_6_gram36_run0_eq (box27654_6_gram36_run32_eq)

def box27654_6_gram36 : Tree 12 := .close 64 0x90a59085a0b480b4b0a4a094b08490538471a4518541a490954085baa0b780b7a097a175a7b4b0849053a8b2b07298528452a152b532b281a451874185414031b321a490954085bab287a295b175a0b4b084849392539053a8b29852a152b53284328032b2814371b071507142318721b321927042703270b170217097407310
private theorem box27654_6_gram36_checked : box27654_6_gram36.checkToFrom row27654Orientation.signs (fun _ => false) box27654_6_gram34_right = true :=
  Tree.checkToFrom_close_eq box27654_6_gram36_run (by decide +kernel)

def box27654_6_gram34 : Tree 12 := .split 32 0xa451954085baa495b175a8b2a152a052b532b281a295b17592539053b352b5323270b170954097539053b0727341534143509540b28754715071872121707310 0 7 (108839046868538) box27654_6_gram35 box27654_6_gram36
private theorem box27654_6_gram34_checked : box27654_6_gram34.checkToFrom row27654Orientation.signs (fun _ => false) box27654_6_gram33_left = true :=
  Tree.checkToFrom_split_eq box27654_6_gram34_run box27654_6_gram34_left_eq box27654_6_gram34_right_eq box27654_6_gram35_checked box27654_6_gram36_checked

private def box27654_6_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_6_gram33_right.bind (run row27654Orientation.signs 3 0x547150719741))).map Grid.toRows)
private def box27654_6_gram37_run0 : Option (Grid 12) := box27654_6_gram37_run0Rows.map Grid.ofRows
private theorem box27654_6_gram37_run0_eq : (box27654_6_gram33_right.bind (run row27654Orientation.signs 3 0x547150719741)) = box27654_6_gram37_run0 := by decide +kernel

private theorem box27654_6_gram37_run : box27654_6_gram33_right.bind (run row27654Orientation.signs 3 0x547150719741) = box27654_6_gram37_run0 :=
  box27654_6_gram37_run0_eq

private def box27654_6_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_6_gram37_run0 0 0 0 7 (108839046868538) false).map Grid.toRows)
private def box27654_6_gram37_left : Option (Grid 12) := box27654_6_gram37_leftRows.map Grid.ofRows
private theorem box27654_6_gram37_left_eq : splitChild? row27654Orientation.signs box27654_6_gram37_run0 0 0 0 7 (108839046868538) false = box27654_6_gram37_left := by decide +kernel

private def box27654_6_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_6_gram37_run0 0 0 0 7 (108839046868538) true).map Grid.toRows)
private def box27654_6_gram37_right : Option (Grid 12) := box27654_6_gram37_rightRows.map Grid.ofRows
private theorem box27654_6_gram37_right_eq : splitChild? row27654Orientation.signs box27654_6_gram37_run0 0 0 0 7 (108839046868538) true = box27654_6_gram37_right := by decide +kernel

private def box27654_6_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_6_gram37_left.bind (run row27654Orientation.signs 28 0xa095a0b4b094b983b3729852b281852192703270b170217095407310a097b175b974217473414270435042509740b5404310b07450744071))).map Grid.toRows)
private def box27654_6_gram38_run0 : Option (Grid 12) := box27654_6_gram38_run0Rows.map Grid.ofRows
private theorem box27654_6_gram38_run0_eq : (box27654_6_gram37_left.bind (run row27654Orientation.signs 28 0xa095a0b4b094b983b3729852b281852192703270b170217095407310a097b175b974217473414270435042509740b5404310b07450744071)) = box27654_6_gram38_run0 := by decide +kernel

private theorem box27654_6_gram38_run : box27654_6_gram37_left.bind (run row27654Orientation.signs 28 0xa095a0b4b094b983b3729852b281852192703270b170217095407310a097b175b974217473414270435042509740b5404310b07450744071) = box27654_6_gram38_run0 :=
  box27654_6_gram38_run0_eq

def box27654_6_gram38 : Tree 12 := .close 28 0xa095a0b4b094b983b3729852b281852192703270b170217095407310a097b175b974217473414270435042509740b5404310b07450744071
private theorem box27654_6_gram38_checked : box27654_6_gram38.checkToFrom row27654Orientation.signs (fun _ => false) box27654_6_gram37_left = true :=
  Tree.checkToFrom_close_eq box27654_6_gram38_run (by decide +kernel)

private def box27654_6_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_6_gram37_right.bind (run row27654Orientation.signs 13 0xb3529540905332707341534143509540b2875071872121707310))).map Grid.toRows)
private def box27654_6_gram39_run0 : Option (Grid 12) := box27654_6_gram39_run0Rows.map Grid.ofRows
private theorem box27654_6_gram39_run0_eq : (box27654_6_gram37_right.bind (run row27654Orientation.signs 13 0xb3529540905332707341534143509540b2875071872121707310)) = box27654_6_gram39_run0 := by decide +kernel

private theorem box27654_6_gram39_run : box27654_6_gram37_right.bind (run row27654Orientation.signs 13 0xb3529540905332707341534143509540b2875071872121707310) = box27654_6_gram39_run0 :=
  box27654_6_gram39_run0_eq

private def box27654_6_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_6_gram39_run0 0 0 1 7 (-85281855074060) false).map Grid.toRows)
private def box27654_6_gram39_left : Option (Grid 12) := box27654_6_gram39_leftRows.map Grid.ofRows
private theorem box27654_6_gram39_left_eq : splitChild? row27654Orientation.signs box27654_6_gram39_run0 0 0 1 7 (-85281855074060) false = box27654_6_gram39_left := by decide +kernel

private def box27654_6_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_6_gram39_run0 0 0 1 7 (-85281855074060) true).map Grid.toRows)
private def box27654_6_gram39_right : Option (Grid 12) := box27654_6_gram39_rightRows.map Grid.ofRows
private theorem box27654_6_gram39_right_eq : splitChild? row27654Orientation.signs box27654_6_gram39_run0 0 0 1 7 (-85281855074060) true = box27654_6_gram39_right := by decide +kernel

private def box27654_6_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_6_gram39_left.bind (run row27654Orientation.signs 32 0x85b282b1b281b571854184b021b0b590b270b170b0a9a095b1758493b98390539852b352a052b53285328432b281b071534132709540b287a295b17592539053b532547143715071734187213270b17021707310))).map Grid.toRows)
private def box27654_6_gram40_run0 : Option (Grid 12) := box27654_6_gram40_run0Rows.map Grid.ofRows
private theorem box27654_6_gram40_run0_eq : (box27654_6_gram39_left.bind (run row27654Orientation.signs 32 0x85b282b1b281b571854184b021b0b590b270b170b0a9a095b1758493b98390539852b352a052b53285328432b281b071534132709540b287a295b17592539053b532547143715071734187213270b17021707310)) = box27654_6_gram40_run0 := by decide +kernel

private def box27654_6_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_6_gram40_run0.bind (run row27654Orientation.signs 10 0x85b282b1b281b571854184b021b0b590b270b170))).map Grid.toRows)
private def box27654_6_gram40_run32 : Option (Grid 12) := box27654_6_gram40_run32Rows.map Grid.ofRows
private theorem box27654_6_gram40_run32_eq : (box27654_6_gram40_run0.bind (run row27654Orientation.signs 10 0x85b282b1b281b571854184b021b0b590b270b170)) = box27654_6_gram40_run32 := by decide +kernel

private theorem box27654_6_gram40_run : box27654_6_gram39_left.bind (run row27654Orientation.signs 42 0x85b282b1b281b571854184b021b0b590b270b170b0a9a095b1758493b98390539852b352a052b53285328432b281b071534132709540b287a295b17592539053b532547143715071734187213270b17021707310) = box27654_6_gram40_run32 :=
  run_from_eq row27654Orientation.signs 32 10 0x85b282b1b281b571854184b021b0b590b270b170b0a9a095b1758493b98390539852b352a052b53285328432b281b071534132709540b287a295b17592539053b532547143715071734187213270b17021707310 box27654_6_gram40_run0_eq (box27654_6_gram40_run32_eq)

def box27654_6_gram40 : Tree 12 := .close 42 0x85b282b1b281b571854184b021b0b590b270b170b0a9a095b1758493b98390539852b352a052b53285328432b281b071534132709540b287a295b17592539053b532547143715071734187213270b17021707310
private theorem box27654_6_gram40_checked : box27654_6_gram40.checkToFrom row27654Orientation.signs (fun _ => false) box27654_6_gram39_left = true :=
  Tree.checkToFrom_close_eq box27654_6_gram40_run (by decide +kernel)

private def box27654_6_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_6_gram39_right.bind (run row27654Orientation.signs 32 0xb094b983b382b352b281b571b270b170b540b0a9a095b175b974b9839852b352a052b532853297409540a295975392539053b071534132709540b17490535471437150717341))).map Grid.toRows)
private def box27654_6_gram41_run0 : Option (Grid 12) := box27654_6_gram41_run0Rows.map Grid.ofRows
private theorem box27654_6_gram41_run0_eq : (box27654_6_gram39_right.bind (run row27654Orientation.signs 32 0xb094b983b382b352b281b571b270b170b540b0a9a095b175b974b9839852b352a052b532853297409540a295975392539053b071534132709540b17490535471437150717341)) = box27654_6_gram41_run0 := by decide +kernel

private def box27654_6_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_6_gram41_run0.bind (run row27654Orientation.signs 3 0xb094b983b382))).map Grid.toRows)
private def box27654_6_gram41_run32 : Option (Grid 12) := box27654_6_gram41_run32Rows.map Grid.ofRows
private theorem box27654_6_gram41_run32_eq : (box27654_6_gram41_run0.bind (run row27654Orientation.signs 3 0xb094b983b382)) = box27654_6_gram41_run32 := by decide +kernel

private theorem box27654_6_gram41_run : box27654_6_gram39_right.bind (run row27654Orientation.signs 35 0xb094b983b382b352b281b571b270b170b540b0a9a095b175b974b9839852b352a052b532853297409540a295975392539053b071534132709540b17490535471437150717341) = box27654_6_gram41_run32 :=
  run_from_eq row27654Orientation.signs 32 3 0xb094b983b382b352b281b571b270b170b540b0a9a095b175b974b9839852b352a052b532853297409540a295975392539053b071534132709540b17490535471437150717341 box27654_6_gram41_run0_eq (box27654_6_gram41_run32_eq)

def box27654_6_gram41 : Tree 12 := .close 35 0xb094b983b382b352b281b571b270b170b540b0a9a095b175b974b9839852b352a052b532853297409540a295975392539053b071534132709540b17490535471437150717341
private theorem box27654_6_gram41_checked : box27654_6_gram41.checkToFrom row27654Orientation.signs (fun _ => false) box27654_6_gram39_right = true :=
  Tree.checkToFrom_close_eq box27654_6_gram41_run (by decide +kernel)

def box27654_6_gram39 : Tree 12 := .split 13 0xb3529540905332707341534143509540b2875071872121707310 1 7 (-85281855074060) box27654_6_gram40 box27654_6_gram41
private theorem box27654_6_gram39_checked : box27654_6_gram39.checkToFrom row27654Orientation.signs (fun _ => false) box27654_6_gram37_right = true :=
  Tree.checkToFrom_split_eq box27654_6_gram39_run box27654_6_gram39_left_eq box27654_6_gram39_right_eq box27654_6_gram40_checked box27654_6_gram41_checked

def box27654_6_gram37 : Tree 12 := .split 3 0x547150719741 0 7 (108839046868538) box27654_6_gram38 box27654_6_gram39
private theorem box27654_6_gram37_checked : box27654_6_gram37.checkToFrom row27654Orientation.signs (fun _ => false) box27654_6_gram33_right = true :=
  Tree.checkToFrom_split_eq box27654_6_gram37_run box27654_6_gram37_left_eq box27654_6_gram37_right_eq box27654_6_gram38_checked box27654_6_gram39_checked

def box27654_6_gram33 : Tree 12 := .split 0 0x0 1 7 (-90298604842374) box27654_6_gram34 box27654_6_gram37
private theorem box27654_6_gram33_checked : box27654_6_gram33.checkToFrom row27654Orientation.signs (fun _ => false) box27654_6_gram27_right = true :=
  Tree.checkToFrom_split_eq box27654_6_gram33_run box27654_6_gram33_left_eq box27654_6_gram33_right_eq box27654_6_gram34_checked box27654_6_gram37_checked

def box27654_6_gram27 : Tree 12 := .split 0 0x0 0 7 (103119711423883) box27654_6_gram28 box27654_6_gram33
private theorem box27654_6_gram27_checked : box27654_6_gram27.checkToFrom row27654Orientation.signs (fun _ => false) box27654_6_gram26_left = true :=
  Tree.checkToFrom_split_eq box27654_6_gram27_run box27654_6_gram27_left_eq box27654_6_gram27_right_eq box27654_6_gram28_checked box27654_6_gram33_checked

private def box27654_6_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_6_gram26_right.bind (run row27654Orientation.signs 2 0xb1747351))).map Grid.toRows)
private def box27654_6_gram42_run0 : Option (Grid 12) := box27654_6_gram42_run0Rows.map Grid.ofRows
private theorem box27654_6_gram42_run0_eq : (box27654_6_gram26_right.bind (run row27654Orientation.signs 2 0xb1747351)) = box27654_6_gram42_run0 := by decide +kernel

private theorem box27654_6_gram42_run : box27654_6_gram26_right.bind (run row27654Orientation.signs 2 0xb1747351) = box27654_6_gram42_run0 :=
  box27654_6_gram42_run0_eq

private def box27654_6_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_6_gram42_run0 0 0 0 7 (103119711423883) false).map Grid.toRows)
private def box27654_6_gram42_left : Option (Grid 12) := box27654_6_gram42_leftRows.map Grid.ofRows
private theorem box27654_6_gram42_left_eq : splitChild? row27654Orientation.signs box27654_6_gram42_run0 0 0 0 7 (103119711423883) false = box27654_6_gram42_left := by decide +kernel

private def box27654_6_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_6_gram42_run0 0 0 0 7 (103119711423883) true).map Grid.toRows)
private def box27654_6_gram42_right : Option (Grid 12) := box27654_6_gram42_rightRows.map Grid.ofRows
private theorem box27654_6_gram42_right_eq : splitChild? row27654Orientation.signs box27654_6_gram42_run0 0 0 0 7 (103119711423883) true = box27654_6_gram42_right := by decide +kernel

private def box27654_6_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_6_gram42_left.bind (run row27654Orientation.signs 25 0x80b4b094b983b073b3728432b281849043909870b1709740423021308720b073807384714371407132709730873087207310))).map Grid.toRows)
private def box27654_6_gram43_run0 : Option (Grid 12) := box27654_6_gram43_run0Rows.map Grid.ofRows
private theorem box27654_6_gram43_run0_eq : (box27654_6_gram42_left.bind (run row27654Orientation.signs 25 0x80b4b094b983b073b3728432b281849043909870b1709740423021308720b073807384714371407132709730873087207310)) = box27654_6_gram43_run0 := by decide +kernel

private theorem box27654_6_gram43_run : box27654_6_gram42_left.bind (run row27654Orientation.signs 25 0x80b4b094b983b073b3728432b281849043909870b1709740423021308720b073807384714371407132709730873087207310) = box27654_6_gram43_run0 :=
  box27654_6_gram43_run0_eq

def box27654_6_gram43 : Tree 12 := .close 25 0x80b4b094b983b073b3728432b281849043909870b1709740423021308720b073807384714371407132709730873087207310
private theorem box27654_6_gram43_checked : box27654_6_gram43.checkToFrom row27654Orientation.signs (fun _ => false) box27654_6_gram42_left = true :=
  Tree.checkToFrom_close_eq box27654_6_gram43_run (by decide +kernel)

private theorem box27654_6_gram44_run : box27654_6_gram42_right.bind (run row27654Orientation.signs 0 0x0) = box27654_6_gram42_right :=
  run_from_zero row27654Orientation.signs 0 box27654_6_gram42_right

private def box27654_6_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_6_gram42_right 0 0 1 7 (-70231605769118) false).map Grid.toRows)
private def box27654_6_gram44_left : Option (Grid 12) := box27654_6_gram44_leftRows.map Grid.ofRows
private theorem box27654_6_gram44_left_eq : splitChild? row27654Orientation.signs box27654_6_gram42_right 0 0 1 7 (-70231605769118) false = box27654_6_gram44_left := by decide +kernel

private def box27654_6_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_6_gram42_right 0 0 1 7 (-70231605769118) true).map Grid.toRows)
private def box27654_6_gram44_right : Option (Grid 12) := box27654_6_gram44_rightRows.map Grid.ofRows
private theorem box27654_6_gram44_right_eq : splitChild? row27654Orientation.signs box27654_6_gram42_right 0 0 1 7 (-70231605769118) true = box27654_6_gram44_right := by decide +kernel

private def box27654_6_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_6_gram44_left.bind (run row27654Orientation.signs 29 0x80b780b4b0948493b983b0738073b372b2819871872184213270b170217097407310217497417341427043509140431042b7b287b07450714071))).map Grid.toRows)
private def box27654_6_gram45_run0 : Option (Grid 12) := box27654_6_gram45_run0Rows.map Grid.ofRows
private theorem box27654_6_gram45_run0_eq : (box27654_6_gram44_left.bind (run row27654Orientation.signs 29 0x80b780b4b0948493b983b0738073b372b2819871872184213270b170217097407310217497417341427043509140431042b7b287b07450714071)) = box27654_6_gram45_run0 := by decide +kernel

private theorem box27654_6_gram45_run : box27654_6_gram44_left.bind (run row27654Orientation.signs 29 0x80b780b4b0948493b983b0738073b372b2819871872184213270b170217097407310217497417341427043509140431042b7b287b07450714071) = box27654_6_gram45_run0 :=
  box27654_6_gram45_run0_eq

def box27654_6_gram45 : Tree 12 := .close 29 0x80b780b4b0948493b983b0738073b372b2819871872184213270b170217097407310217497417341427043509140431042b7b287b07450714071
private theorem box27654_6_gram45_checked : box27654_6_gram45.checkToFrom row27654Orientation.signs (fun _ => false) box27654_6_gram44_left = true :=
  Tree.checkToFrom_close_eq box27654_6_gram45_run (by decide +kernel)

private def box27654_6_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_6_gram44_right.bind (run row27654Orientation.signs 20 0x80b48493b07380739871437187212170435021509740914097307310b07450745471507140717351))).map Grid.toRows)
private def box27654_6_gram46_run0 : Option (Grid 12) := box27654_6_gram46_run0Rows.map Grid.ofRows
private theorem box27654_6_gram46_run0_eq : (box27654_6_gram44_right.bind (run row27654Orientation.signs 20 0x80b48493b07380739871437187212170435021509740914097307310b07450745471507140717351)) = box27654_6_gram46_run0 := by decide +kernel

private theorem box27654_6_gram46_run : box27654_6_gram44_right.bind (run row27654Orientation.signs 20 0x80b48493b07380739871437187212170435021509740914097307310b07450745471507140717351) = box27654_6_gram46_run0 :=
  box27654_6_gram46_run0_eq

def box27654_6_gram46 : Tree 12 := .close 20 0x80b48493b07380739871437187212170435021509740914097307310b07450745471507140717351
private theorem box27654_6_gram46_checked : box27654_6_gram46.checkToFrom row27654Orientation.signs (fun _ => false) box27654_6_gram44_right = true :=
  Tree.checkToFrom_close_eq box27654_6_gram46_run (by decide +kernel)

def box27654_6_gram44 : Tree 12 := .split 0 0x0 1 7 (-70231605769118) box27654_6_gram45 box27654_6_gram46
private theorem box27654_6_gram44_checked : box27654_6_gram44.checkToFrom row27654Orientation.signs (fun _ => false) box27654_6_gram42_right = true :=
  Tree.checkToFrom_split_eq box27654_6_gram44_run box27654_6_gram44_left_eq box27654_6_gram44_right_eq box27654_6_gram45_checked box27654_6_gram46_checked

def box27654_6_gram42 : Tree 12 := .split 2 0xb1747351 0 7 (103119711423883) box27654_6_gram43 box27654_6_gram44
private theorem box27654_6_gram42_checked : box27654_6_gram42.checkToFrom row27654Orientation.signs (fun _ => false) box27654_6_gram26_right = true :=
  Tree.checkToFrom_split_eq box27654_6_gram42_run box27654_6_gram42_left_eq box27654_6_gram42_right_eq box27654_6_gram43_checked box27654_6_gram44_checked

def box27654_6_gram26 : Tree 12 := .split 0 0x0 1 7 (-80265105305746) box27654_6_gram27 box27654_6_gram42
private theorem box27654_6_gram26_checked : box27654_6_gram26.checkToFrom row27654Orientation.signs (fun _ => false) box27654_6_gram22_right = true :=
  Tree.checkToFrom_split_eq box27654_6_gram26_run box27654_6_gram26_left_eq box27654_6_gram26_right_eq box27654_6_gram27_checked box27654_6_gram42_checked

def box27654_6_gram22 : Tree 12 := .split 0 0x0 0 7 (91681040534573) box27654_6_gram23 box27654_6_gram26
private theorem box27654_6_gram22_checked : box27654_6_gram22.checkToFrom row27654Orientation.signs (fun _ => false) box27654_6_gram21_left = true :=
  Tree.checkToFrom_split_eq box27654_6_gram22_run box27654_6_gram22_left_eq box27654_6_gram22_right_eq box27654_6_gram23_checked box27654_6_gram26_checked

private def box27654_6_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_6_gram21_right.bind (run row27654Orientation.signs 1 0x5471))).map Grid.toRows)
private def box27654_6_gram47_run0 : Option (Grid 12) := box27654_6_gram47_run0Rows.map Grid.ofRows
private theorem box27654_6_gram47_run0_eq : (box27654_6_gram21_right.bind (run row27654Orientation.signs 1 0x5471)) = box27654_6_gram47_run0 := by decide +kernel

private theorem box27654_6_gram47_run : box27654_6_gram21_right.bind (run row27654Orientation.signs 1 0x5471) = box27654_6_gram47_run0 :=
  box27654_6_gram47_run0_eq

def box27654_6_gram47 : Tree 12 := .close 1 0x5471
private theorem box27654_6_gram47_checked : box27654_6_gram47.checkToFrom row27654Orientation.signs (fun _ => false) box27654_6_gram21_right = true :=
  Tree.checkToFrom_close_eq box27654_6_gram47_run (by decide +kernel)

def box27654_6_gram21 : Tree 12 := .split 0 0x0 1 7 (-60198106232490) box27654_6_gram22 box27654_6_gram47
private theorem box27654_6_gram21_checked : box27654_6_gram21.checkToFrom row27654Orientation.signs (fun _ => false) box27654_6_gram19_right = true :=
  Tree.checkToFrom_split_eq box27654_6_gram21_run box27654_6_gram21_left_eq box27654_6_gram21_right_eq box27654_6_gram22_checked box27654_6_gram47_checked

def box27654_6_gram19 : Tree 12 := .split 0 0x0 0 7 (68803698755954) box27654_6_gram20 box27654_6_gram21
theorem box27654_6_gram19_checked : box27654_6_gram19.checkToFrom row27654Orientation.signs (fun _ => false) box27654_6_gram1_right = true :=
  Tree.checkToFrom_split_eq box27654_6_gram19_run box27654_6_gram19_left_eq box27654_6_gram19_right_eq box27654_6_gram20_checked box27654_6_gram21_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
