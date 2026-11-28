module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box03.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box03.Bounds

/-! # Gram checks for row 12112 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_3_gram336_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram260_right.bind (run row12112Orientation.signs 23 0x82312130321072839172213032102130321021303210213032102130612032107283425365826032823172302130))).map Grid.toRows)
private def box12112_3_gram336_run0 : Option (Grid 12) := box12112_3_gram336_run0Rows.map Grid.ofRows
private theorem box12112_3_gram336_run0_eq : (box12112_3_gram260_right.bind (run row12112Orientation.signs 23 0x82312130321072839172213032102130321021303210213032102130612032107283425365826032823172302130)) = box12112_3_gram336_run0 := by decide +kernel

private theorem box12112_3_gram336_run : box12112_3_gram260_right.bind (run row12112Orientation.signs 23 0x82312130321072839172213032102130321021303210213032102130612032107283425365826032823172302130) = box12112_3_gram336_run0 :=
  box12112_3_gram336_run0_eq

private def box12112_3_gram336_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram336_run0 0 0 3 6 (59123870560233) false).map Grid.toRows)
private def box12112_3_gram336_left : Option (Grid 12) := box12112_3_gram336_leftRows.map Grid.ofRows
private theorem box12112_3_gram336_left_eq : splitChild? row12112Orientation.signs box12112_3_gram336_run0 0 0 3 6 (59123870560233) false = box12112_3_gram336_left := by decide +kernel

private def box12112_3_gram336_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram336_run0 0 0 3 6 (59123870560233) true).map Grid.toRows)
private def box12112_3_gram336_right : Option (Grid 12) := box12112_3_gram336_rightRows.map Grid.ofRows
private theorem box12112_3_gram336_right_eq : splitChild? row12112Orientation.signs box12112_3_gram336_run0 0 0 3 6 (59123870560233) true = box12112_3_gram336_right := by decide +kernel

private def box12112_3_gram337_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram336_left.bind (run row12112Orientation.signs 5 0x75215132516265326132))).map Grid.toRows)
private def box12112_3_gram337_run0 : Option (Grid 12) := box12112_3_gram337_run0Rows.map Grid.ofRows
private theorem box12112_3_gram337_run0_eq : (box12112_3_gram336_left.bind (run row12112Orientation.signs 5 0x75215132516265326132)) = box12112_3_gram337_run0 := by decide +kernel

private theorem box12112_3_gram337_run : box12112_3_gram336_left.bind (run row12112Orientation.signs 5 0x75215132516265326132) = box12112_3_gram337_run0 :=
  box12112_3_gram337_run0_eq

private def box12112_3_gram337_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram337_run0 0 0 3 6 (34890056494875) false).map Grid.toRows)
private def box12112_3_gram337_left : Option (Grid 12) := box12112_3_gram337_leftRows.map Grid.ofRows
private theorem box12112_3_gram337_left_eq : splitChild? row12112Orientation.signs box12112_3_gram337_run0 0 0 3 6 (34890056494875) false = box12112_3_gram337_left := by decide +kernel

private def box12112_3_gram337_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram337_run0 0 0 3 6 (34890056494875) true).map Grid.toRows)
private def box12112_3_gram337_right : Option (Grid 12) := box12112_3_gram337_rightRows.map Grid.ofRows
private theorem box12112_3_gram337_right_eq : splitChild? row12112Orientation.signs box12112_3_gram337_run0 0 0 3 6 (34890056494875) true = box12112_3_gram337_right := by decide +kernel

private def box12112_3_gram338_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram337_left.bind (run row12112Orientation.signs 5 0x86929362927186326032))).map Grid.toRows)
private def box12112_3_gram338_run0 : Option (Grid 12) := box12112_3_gram338_run0Rows.map Grid.ofRows
private theorem box12112_3_gram338_run0_eq : (box12112_3_gram337_left.bind (run row12112Orientation.signs 5 0x86929362927186326032)) = box12112_3_gram338_run0 := by decide +kernel

private theorem box12112_3_gram338_run : box12112_3_gram337_left.bind (run row12112Orientation.signs 5 0x86929362927186326032) = box12112_3_gram338_run0 :=
  box12112_3_gram338_run0_eq

private def box12112_3_gram338_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram338_run0 0 0 2 8 (-131872118104254) false).map Grid.toRows)
private def box12112_3_gram338_left : Option (Grid 12) := box12112_3_gram338_leftRows.map Grid.ofRows
private theorem box12112_3_gram338_left_eq : splitChild? row12112Orientation.signs box12112_3_gram338_run0 0 0 2 8 (-131872118104254) false = box12112_3_gram338_left := by decide +kernel

private def box12112_3_gram338_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram338_run0 0 0 2 8 (-131872118104254) true).map Grid.toRows)
private def box12112_3_gram338_right : Option (Grid 12) := box12112_3_gram338_rightRows.map Grid.ofRows
private theorem box12112_3_gram338_right_eq : splitChild? row12112Orientation.signs box12112_3_gram338_run0 0 0 2 8 (-131872118104254) true = box12112_3_gram338_right := by decide +kernel

private def box12112_3_gram339_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram338_left.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_3_gram339_run0 : Option (Grid 12) := box12112_3_gram339_run0Rows.map Grid.ofRows
private theorem box12112_3_gram339_run0_eq : (box12112_3_gram338_left.bind (run row12112Orientation.signs 1 0x8032)) = box12112_3_gram339_run0 := by decide +kernel

private theorem box12112_3_gram339_run : box12112_3_gram338_left.bind (run row12112Orientation.signs 1 0x8032) = box12112_3_gram339_run0 :=
  box12112_3_gram339_run0_eq

def box12112_3_gram339 : Tree 12 := .close 1 0x8032
private theorem box12112_3_gram339_checked : box12112_3_gram339.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram338_left = true :=
  Tree.checkToFrom_close_eq box12112_3_gram339_run (by decide +kernel)

private def box12112_3_gram340_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram338_right.bind (run row12112Orientation.signs 12 0x768340318690439190719362703292719031728591838132))).map Grid.toRows)
private def box12112_3_gram340_run0 : Option (Grid 12) := box12112_3_gram340_run0Rows.map Grid.ofRows
private theorem box12112_3_gram340_run0_eq : (box12112_3_gram338_right.bind (run row12112Orientation.signs 12 0x768340318690439190719362703292719031728591838132)) = box12112_3_gram340_run0 := by decide +kernel

private theorem box12112_3_gram340_run : box12112_3_gram338_right.bind (run row12112Orientation.signs 12 0x768340318690439190719362703292719031728591838132) = box12112_3_gram340_run0 :=
  box12112_3_gram340_run0_eq

private def box12112_3_gram340_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram340_run0 0 0 3 6 (22773149462196) false).map Grid.toRows)
private def box12112_3_gram340_left : Option (Grid 12) := box12112_3_gram340_leftRows.map Grid.ofRows
private theorem box12112_3_gram340_left_eq : splitChild? row12112Orientation.signs box12112_3_gram340_run0 0 0 3 6 (22773149462196) false = box12112_3_gram340_left := by decide +kernel

private def box12112_3_gram340_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram340_run0 0 0 3 6 (22773149462196) true).map Grid.toRows)
private def box12112_3_gram340_right : Option (Grid 12) := box12112_3_gram340_rightRows.map Grid.ofRows
private theorem box12112_3_gram340_right_eq : splitChild? row12112Orientation.signs box12112_3_gram340_run0 0 0 3 6 (22773149462196) true = box12112_3_gram340_right := by decide +kernel

private def box12112_3_gram341_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram340_left.bind (run row12112Orientation.signs 25 0x6194645365824321869054964296928680636582956290719031869064809286918380637063936286327632653261326032))).map Grid.toRows)
private def box12112_3_gram341_run0 : Option (Grid 12) := box12112_3_gram341_run0Rows.map Grid.ofRows
private theorem box12112_3_gram341_run0_eq : (box12112_3_gram340_left.bind (run row12112Orientation.signs 25 0x6194645365824321869054964296928680636582956290719031869064809286918380637063936286327632653261326032)) = box12112_3_gram341_run0 := by decide +kernel

private theorem box12112_3_gram341_run : box12112_3_gram340_left.bind (run row12112Orientation.signs 25 0x6194645365824321869054964296928680636582956290719031869064809286918380637063936286327632653261326032) = box12112_3_gram341_run0 :=
  box12112_3_gram341_run0_eq

def box12112_3_gram341 : Tree 12 := .close 25 0x6194645365824321869054964296928680636582956290719031869064809286918380637063936286327632653261326032
private theorem box12112_3_gram341_checked : box12112_3_gram341.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram340_left = true :=
  Tree.checkToFrom_close_eq box12112_3_gram341_run (by decide +kernel)

private def box12112_3_gram342_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram340_right.bind (run row12112Orientation.signs 21 0x619464323261432142104296619464808063403186908063439190718690918370639362906261326032))).map Grid.toRows)
private def box12112_3_gram342_run0 : Option (Grid 12) := box12112_3_gram342_run0Rows.map Grid.ofRows
private theorem box12112_3_gram342_run0_eq : (box12112_3_gram340_right.bind (run row12112Orientation.signs 21 0x619464323261432142104296619464808063403186908063439190718690918370639362906261326032)) = box12112_3_gram342_run0 := by decide +kernel

private theorem box12112_3_gram342_run : box12112_3_gram340_right.bind (run row12112Orientation.signs 21 0x619464323261432142104296619464808063403186908063439190718690918370639362906261326032) = box12112_3_gram342_run0 :=
  box12112_3_gram342_run0_eq

def box12112_3_gram342 : Tree 12 := .close 21 0x619464323261432142104296619464808063403186908063439190718690918370639362906261326032
private theorem box12112_3_gram342_checked : box12112_3_gram342.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram340_right = true :=
  Tree.checkToFrom_close_eq box12112_3_gram342_run (by decide +kernel)

def box12112_3_gram340 : Tree 12 := .split 12 0x768340318690439190719362703292719031728591838132 3 6 (22773149462196) box12112_3_gram341 box12112_3_gram342
private theorem box12112_3_gram340_checked : box12112_3_gram340.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram338_right = true :=
  Tree.checkToFrom_split_eq box12112_3_gram340_run box12112_3_gram340_left_eq box12112_3_gram340_right_eq box12112_3_gram341_checked box12112_3_gram342_checked

def box12112_3_gram338 : Tree 12 := .split 5 0x86929362927186326032 2 8 (-131872118104254) box12112_3_gram339 box12112_3_gram340
private theorem box12112_3_gram338_checked : box12112_3_gram338.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram337_left = true :=
  Tree.checkToFrom_split_eq box12112_3_gram338_run box12112_3_gram338_left_eq box12112_3_gram338_right_eq box12112_3_gram339_checked box12112_3_gram340_checked

private def box12112_3_gram343_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram337_right.bind (run row12112Orientation.signs 2 0xb1628673))).map Grid.toRows)
private def box12112_3_gram343_run0 : Option (Grid 12) := box12112_3_gram343_run0Rows.map Grid.ofRows
private theorem box12112_3_gram343_run0_eq : (box12112_3_gram337_right.bind (run row12112Orientation.signs 2 0xb1628673)) = box12112_3_gram343_run0 := by decide +kernel

private theorem box12112_3_gram343_run : box12112_3_gram337_right.bind (run row12112Orientation.signs 2 0xb1628673) = box12112_3_gram343_run0 :=
  box12112_3_gram343_run0_eq

private def box12112_3_gram343_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram343_run0 0 0 2 8 (-131872118104254) false).map Grid.toRows)
private def box12112_3_gram343_left : Option (Grid 12) := box12112_3_gram343_leftRows.map Grid.ofRows
private theorem box12112_3_gram343_left_eq : splitChild? row12112Orientation.signs box12112_3_gram343_run0 0 0 2 8 (-131872118104254) false = box12112_3_gram343_left := by decide +kernel

private def box12112_3_gram343_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram343_run0 0 0 2 8 (-131872118104254) true).map Grid.toRows)
private def box12112_3_gram343_right : Option (Grid 12) := box12112_3_gram343_rightRows.map Grid.ofRows
private theorem box12112_3_gram343_right_eq : splitChild? row12112Orientation.signs box12112_3_gram343_run0 0 0 2 8 (-131872118104254) true = box12112_3_gram343_right := by decide +kernel

private def box12112_3_gram344_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram343_left.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_3_gram344_run0 : Option (Grid 12) := box12112_3_gram344_run0Rows.map Grid.ofRows
private theorem box12112_3_gram344_run0_eq : (box12112_3_gram343_left.bind (run row12112Orientation.signs 1 0x8032)) = box12112_3_gram344_run0 := by decide +kernel

private theorem box12112_3_gram344_run : box12112_3_gram343_left.bind (run row12112Orientation.signs 1 0x8032) = box12112_3_gram344_run0 :=
  box12112_3_gram344_run0_eq

def box12112_3_gram344 : Tree 12 := .close 1 0x8032
private theorem box12112_3_gram344_checked : box12112_3_gram344.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram343_left = true :=
  Tree.checkToFrom_close_eq box12112_3_gram344_run (by decide +kernel)

private def box12112_3_gram345_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram343_right.bind (run row12112Orientation.signs 13 0xb263b372b263b372b263b37292719183b2639362927172858132))).map Grid.toRows)
private def box12112_3_gram345_run0 : Option (Grid 12) := box12112_3_gram345_run0Rows.map Grid.ofRows
private theorem box12112_3_gram345_run0_eq : (box12112_3_gram343_right.bind (run row12112Orientation.signs 13 0xb263b372b263b372b263b37292719183b2639362927172858132)) = box12112_3_gram345_run0 := by decide +kernel

private theorem box12112_3_gram345_run : box12112_3_gram343_right.bind (run row12112Orientation.signs 13 0xb263b372b263b372b263b37292719183b2639362927172858132) = box12112_3_gram345_run0 :=
  box12112_3_gram345_run0_eq

private def box12112_3_gram345_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram345_run0 0 0 3 6 (47006963527554) false).map Grid.toRows)
private def box12112_3_gram345_left : Option (Grid 12) := box12112_3_gram345_leftRows.map Grid.ofRows
private theorem box12112_3_gram345_left_eq : splitChild? row12112Orientation.signs box12112_3_gram345_run0 0 0 3 6 (47006963527554) false = box12112_3_gram345_left := by decide +kernel

private def box12112_3_gram345_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram345_run0 0 0 3 6 (47006963527554) true).map Grid.toRows)
private def box12112_3_gram345_right : Option (Grid 12) := box12112_3_gram345_rightRows.map Grid.ofRows
private theorem box12112_3_gram345_right_eq : splitChild? row12112Orientation.signs box12112_3_gram345_run0 0 0 3 6 (47006963527554) true = box12112_3_gram345_right := by decide +kernel

private def box12112_3_gram346_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram345_left.bind (run row12112Orientation.signs 31 0xb241b42142304210b1a44063b4324031432142104296b263b372b1726480b2638063b3724031869043919071a1949183b2637063b3729362906276326032))).map Grid.toRows)
private def box12112_3_gram346_run0 : Option (Grid 12) := box12112_3_gram346_run0Rows.map Grid.ofRows
private theorem box12112_3_gram346_run0_eq : (box12112_3_gram345_left.bind (run row12112Orientation.signs 31 0xb241b42142304210b1a44063b4324031432142104296b263b372b1726480b2638063b3724031869043919071a1949183b2637063b3729362906276326032)) = box12112_3_gram346_run0 := by decide +kernel

private theorem box12112_3_gram346_run : box12112_3_gram345_left.bind (run row12112Orientation.signs 31 0xb241b42142304210b1a44063b4324031432142104296b263b372b1726480b2638063b3724031869043919071a1949183b2637063b3729362906276326032) = box12112_3_gram346_run0 :=
  box12112_3_gram346_run0_eq

def box12112_3_gram346 : Tree 12 := .close 31 0xb241b42142304210b1a44063b4324031432142104296b263b372b1726480b2638063b3724031869043919071a1949183b2637063b3729362906276326032
private theorem box12112_3_gram346_checked : box12112_3_gram346.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram345_left = true :=
  Tree.checkToFrom_close_eq box12112_3_gram346_run (by decide +kernel)

private def box12112_3_gram347_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram345_right.bind (run row12112Orientation.signs 32 0x2164615442b3546342636453b372b34243214230421054bab563b2634063b372b4324031432142966194b263b37264804210b263b37240318690b263b372439190719183b2637063b37293629062763265326032))).map Grid.toRows)
private def box12112_3_gram347_run0 : Option (Grid 12) := box12112_3_gram347_run0Rows.map Grid.ofRows
private theorem box12112_3_gram347_run0_eq : (box12112_3_gram345_right.bind (run row12112Orientation.signs 32 0x2164615442b3546342636453b372b34243214230421054bab563b2634063b372b4324031432142966194b263b37264804210b263b37240318690b263b372439190719183b2637063b37293629062763265326032)) = box12112_3_gram347_run0 := by decide +kernel

private def box12112_3_gram347_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram347_run0.bind (run row12112Orientation.signs 10 0x2164615442b3546342636453b372b34243214230))).map Grid.toRows)
private def box12112_3_gram347_run32 : Option (Grid 12) := box12112_3_gram347_run32Rows.map Grid.ofRows
private theorem box12112_3_gram347_run32_eq : (box12112_3_gram347_run0.bind (run row12112Orientation.signs 10 0x2164615442b3546342636453b372b34243214230)) = box12112_3_gram347_run32 := by decide +kernel

private theorem box12112_3_gram347_run : box12112_3_gram345_right.bind (run row12112Orientation.signs 42 0x2164615442b3546342636453b372b34243214230421054bab563b2634063b372b4324031432142966194b263b37264804210b263b37240318690b263b372439190719183b2637063b37293629062763265326032) = box12112_3_gram347_run32 :=
  run_from_eq row12112Orientation.signs 32 10 0x2164615442b3546342636453b372b34243214230421054bab563b2634063b372b4324031432142966194b263b37264804210b263b37240318690b263b372439190719183b2637063b37293629062763265326032 box12112_3_gram347_run0_eq (box12112_3_gram347_run32_eq)

def box12112_3_gram347 : Tree 12 := .close 42 0x2164615442b3546342636453b372b34243214230421054bab563b2634063b372b4324031432142966194b263b37264804210b263b37240318690b263b372439190719183b2637063b37293629062763265326032
private theorem box12112_3_gram347_checked : box12112_3_gram347.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram345_right = true :=
  Tree.checkToFrom_close_eq box12112_3_gram347_run (by decide +kernel)

def box12112_3_gram345 : Tree 12 := .split 13 0xb263b372b263b372b263b37292719183b2639362927172858132 3 6 (47006963527554) box12112_3_gram346 box12112_3_gram347
private theorem box12112_3_gram345_checked : box12112_3_gram345.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram343_right = true :=
  Tree.checkToFrom_split_eq box12112_3_gram345_run box12112_3_gram345_left_eq box12112_3_gram345_right_eq box12112_3_gram346_checked box12112_3_gram347_checked

def box12112_3_gram343 : Tree 12 := .split 2 0xb1628673 2 8 (-131872118104254) box12112_3_gram344 box12112_3_gram345
private theorem box12112_3_gram343_checked : box12112_3_gram343.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram337_right = true :=
  Tree.checkToFrom_split_eq box12112_3_gram343_run box12112_3_gram343_left_eq box12112_3_gram343_right_eq box12112_3_gram344_checked box12112_3_gram345_checked

def box12112_3_gram337 : Tree 12 := .split 5 0x75215132516265326132 3 6 (34890056494875) box12112_3_gram338 box12112_3_gram343
private theorem box12112_3_gram337_checked : box12112_3_gram337.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram336_left = true :=
  Tree.checkToFrom_split_eq box12112_3_gram337_run box12112_3_gram337_left_eq box12112_3_gram337_right_eq box12112_3_gram338_checked box12112_3_gram343_checked

private def box12112_3_gram348_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram336_right.bind (run row12112Orientation.signs 6 0x752151329271516265326132))).map Grid.toRows)
private def box12112_3_gram348_run0 : Option (Grid 12) := box12112_3_gram348_run0Rows.map Grid.ofRows
private theorem box12112_3_gram348_run0_eq : (box12112_3_gram336_right.bind (run row12112Orientation.signs 6 0x752151329271516265326132)) = box12112_3_gram348_run0 := by decide +kernel

private theorem box12112_3_gram348_run : box12112_3_gram336_right.bind (run row12112Orientation.signs 6 0x752151329271516265326132) = box12112_3_gram348_run0 :=
  box12112_3_gram348_run0_eq

private def box12112_3_gram348_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram348_run0 0 0 3 6 (83357684625590) false).map Grid.toRows)
private def box12112_3_gram348_left : Option (Grid 12) := box12112_3_gram348_leftRows.map Grid.ofRows
private theorem box12112_3_gram348_left_eq : splitChild? row12112Orientation.signs box12112_3_gram348_run0 0 0 3 6 (83357684625590) false = box12112_3_gram348_left := by decide +kernel

private def box12112_3_gram348_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram348_run0 0 0 3 6 (83357684625590) true).map Grid.toRows)
private def box12112_3_gram348_right : Option (Grid 12) := box12112_3_gram348_rightRows.map Grid.ofRows
private theorem box12112_3_gram348_right_eq : splitChild? row12112Orientation.signs box12112_3_gram348_run0 0 0 3 6 (83357684625590) true = box12112_3_gram348_right := by decide +kernel

private def box12112_3_gram349_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram348_left.bind (run row12112Orientation.signs 13 0x40314391907170639362927176838673b1629162906261326032))).map Grid.toRows)
private def box12112_3_gram349_run0 : Option (Grid 12) := box12112_3_gram349_run0Rows.map Grid.ofRows
private theorem box12112_3_gram349_run0_eq : (box12112_3_gram348_left.bind (run row12112Orientation.signs 13 0x40314391907170639362927176838673b1629162906261326032)) = box12112_3_gram349_run0 := by decide +kernel

private theorem box12112_3_gram349_run : box12112_3_gram348_left.bind (run row12112Orientation.signs 13 0x40314391907170639362927176838673b1629162906261326032) = box12112_3_gram349_run0 :=
  box12112_3_gram349_run0_eq

private def box12112_3_gram349_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram349_run0 0 0 2 8 (-131872118104254) false).map Grid.toRows)
private def box12112_3_gram349_left : Option (Grid 12) := box12112_3_gram349_leftRows.map Grid.ofRows
private theorem box12112_3_gram349_left_eq : splitChild? row12112Orientation.signs box12112_3_gram349_run0 0 0 2 8 (-131872118104254) false = box12112_3_gram349_left := by decide +kernel

private def box12112_3_gram349_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram349_run0 0 0 2 8 (-131872118104254) true).map Grid.toRows)
private def box12112_3_gram349_right : Option (Grid 12) := box12112_3_gram349_rightRows.map Grid.ofRows
private theorem box12112_3_gram349_right_eq : splitChild? row12112Orientation.signs box12112_3_gram349_run0 0 0 2 8 (-131872118104254) true = box12112_3_gram349_right := by decide +kernel

private def box12112_3_gram350_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram349_left.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_3_gram350_run0 : Option (Grid 12) := box12112_3_gram350_run0Rows.map Grid.ofRows
private theorem box12112_3_gram350_run0_eq : (box12112_3_gram349_left.bind (run row12112Orientation.signs 1 0x8032)) = box12112_3_gram350_run0 := by decide +kernel

private theorem box12112_3_gram350_run : box12112_3_gram349_left.bind (run row12112Orientation.signs 1 0x8032) = box12112_3_gram350_run0 :=
  box12112_3_gram350_run0_eq

def box12112_3_gram350 : Tree 12 := .close 1 0x8032
private theorem box12112_3_gram350_checked : box12112_3_gram350.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram349_left = true :=
  Tree.checkToFrom_close_eq box12112_3_gram350_run (by decide +kernel)

private def box12112_3_gram351_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram349_right.bind (run row12112Orientation.signs 8 0xb263b372b263b372b263b3727285b263))).map Grid.toRows)
private def box12112_3_gram351_run0 : Option (Grid 12) := box12112_3_gram351_run0Rows.map Grid.ofRows
private theorem box12112_3_gram351_run0_eq : (box12112_3_gram349_right.bind (run row12112Orientation.signs 8 0xb263b372b263b372b263b3727285b263)) = box12112_3_gram351_run0 := by decide +kernel

private theorem box12112_3_gram351_run : box12112_3_gram349_right.bind (run row12112Orientation.signs 8 0xb263b372b263b372b263b3727285b263) = box12112_3_gram351_run0 :=
  box12112_3_gram351_run0_eq

private def box12112_3_gram351_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram351_run0 0 0 3 6 (71240777592911) false).map Grid.toRows)
private def box12112_3_gram351_left : Option (Grid 12) := box12112_3_gram351_leftRows.map Grid.ofRows
private theorem box12112_3_gram351_left_eq : splitChild? row12112Orientation.signs box12112_3_gram351_run0 0 0 3 6 (71240777592911) false = box12112_3_gram351_left := by decide +kernel

private def box12112_3_gram351_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram351_run0 0 0 3 6 (71240777592911) true).map Grid.toRows)
private def box12112_3_gram351_right : Option (Grid 12) := box12112_3_gram351_rightRows.map Grid.ofRows
private theorem box12112_3_gram351_right_eq : splitChild? row12112Orientation.signs box12112_3_gram351_run0 0 0 3 6 (71240777592911) true = box12112_3_gram351_right := by decide +kernel

private def box12112_3_gram352_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram351_left.bind (run row12112Orientation.signs 23 0x6194645343214230421054bab563b4324031432142104296b263b372439164808690936291629062653261326032))).map Grid.toRows)
private def box12112_3_gram352_run0 : Option (Grid 12) := box12112_3_gram352_run0Rows.map Grid.ofRows
private theorem box12112_3_gram352_run0_eq : (box12112_3_gram351_left.bind (run row12112Orientation.signs 23 0x6194645343214230421054bab563b4324031432142104296b263b372439164808690936291629062653261326032)) = box12112_3_gram352_run0 := by decide +kernel

private theorem box12112_3_gram352_run : box12112_3_gram351_left.bind (run row12112Orientation.signs 23 0x6194645343214230421054bab563b4324031432142104296b263b372439164808690936291629062653261326032) = box12112_3_gram352_run0 :=
  box12112_3_gram352_run0_eq

def box12112_3_gram352 : Tree 12 := .close 23 0x6194645343214230421054bab563b4324031432142104296b263b372439164808690936291629062653261326032
private theorem box12112_3_gram352_checked : box12112_3_gram352.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram351_left = true :=
  Tree.checkToFrom_close_eq box12112_3_gram352_run (by decide +kernel)

private def box12112_3_gram353_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram351_right.bind (run row12112Orientation.signs 24 0xb1a4a152b432a2b1432142104296a152a2b16430b1a5b563b263b372b1724391a194b263b37293629162653261326032))).map Grid.toRows)
private def box12112_3_gram353_run0 : Option (Grid 12) := box12112_3_gram353_run0Rows.map Grid.ofRows
private theorem box12112_3_gram353_run0_eq : (box12112_3_gram351_right.bind (run row12112Orientation.signs 24 0xb1a4a152b432a2b1432142104296a152a2b16430b1a5b563b263b372b1724391a194b263b37293629162653261326032)) = box12112_3_gram353_run0 := by decide +kernel

private theorem box12112_3_gram353_run : box12112_3_gram351_right.bind (run row12112Orientation.signs 24 0xb1a4a152b432a2b1432142104296a152a2b16430b1a5b563b263b372b1724391a194b263b37293629162653261326032) = box12112_3_gram353_run0 :=
  box12112_3_gram353_run0_eq

def box12112_3_gram353 : Tree 12 := .close 24 0xb1a4a152b432a2b1432142104296a152a2b16430b1a5b563b263b372b1724391a194b263b37293629162653261326032
private theorem box12112_3_gram353_checked : box12112_3_gram353.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram351_right = true :=
  Tree.checkToFrom_close_eq box12112_3_gram353_run (by decide +kernel)

def box12112_3_gram351 : Tree 12 := .split 8 0xb263b372b263b372b263b3727285b263 3 6 (71240777592911) box12112_3_gram352 box12112_3_gram353
private theorem box12112_3_gram351_checked : box12112_3_gram351.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram349_right = true :=
  Tree.checkToFrom_split_eq box12112_3_gram351_run box12112_3_gram351_left_eq box12112_3_gram351_right_eq box12112_3_gram352_checked box12112_3_gram353_checked

def box12112_3_gram349 : Tree 12 := .split 13 0x40314391907170639362927176838673b1629162906261326032 2 8 (-131872118104254) box12112_3_gram350 box12112_3_gram351
private theorem box12112_3_gram349_checked : box12112_3_gram349.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram348_left = true :=
  Tree.checkToFrom_split_eq box12112_3_gram349_run box12112_3_gram349_left_eq box12112_3_gram349_right_eq box12112_3_gram350_checked box12112_3_gram351_checked

private def box12112_3_gram354_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram348_right.bind (run row12112Orientation.signs 11 0x42104031439193629271b120a194b063916261326032))).map Grid.toRows)
private def box12112_3_gram354_run0 : Option (Grid 12) := box12112_3_gram354_run0Rows.map Grid.ofRows
private theorem box12112_3_gram354_run0_eq : (box12112_3_gram348_right.bind (run row12112Orientation.signs 11 0x42104031439193629271b120a194b063916261326032)) = box12112_3_gram354_run0 := by decide +kernel

private theorem box12112_3_gram354_run : box12112_3_gram348_right.bind (run row12112Orientation.signs 11 0x42104031439193629271b120a194b063916261326032) = box12112_3_gram354_run0 :=
  box12112_3_gram354_run0_eq

private def box12112_3_gram354_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram354_run0 0 0 2 8 (-131872118104254) false).map Grid.toRows)
private def box12112_3_gram354_left : Option (Grid 12) := box12112_3_gram354_leftRows.map Grid.ofRows
private theorem box12112_3_gram354_left_eq : splitChild? row12112Orientation.signs box12112_3_gram354_run0 0 0 2 8 (-131872118104254) false = box12112_3_gram354_left := by decide +kernel

private def box12112_3_gram354_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram354_run0 0 0 2 8 (-131872118104254) true).map Grid.toRows)
private def box12112_3_gram354_right : Option (Grid 12) := box12112_3_gram354_rightRows.map Grid.ofRows
private theorem box12112_3_gram354_right_eq : splitChild? row12112Orientation.signs box12112_3_gram354_run0 0 0 2 8 (-131872118104254) true = box12112_3_gram354_right := by decide +kernel

private def box12112_3_gram355_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram354_left.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_3_gram355_run0 : Option (Grid 12) := box12112_3_gram355_run0Rows.map Grid.ofRows
private theorem box12112_3_gram355_run0_eq : (box12112_3_gram354_left.bind (run row12112Orientation.signs 1 0x8032)) = box12112_3_gram355_run0 := by decide +kernel

private theorem box12112_3_gram355_run : box12112_3_gram354_left.bind (run row12112Orientation.signs 1 0x8032) = box12112_3_gram355_run0 :=
  box12112_3_gram355_run0_eq

def box12112_3_gram355 : Tree 12 := .close 1 0x8032
private theorem box12112_3_gram355_checked : box12112_3_gram355.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram354_left = true :=
  Tree.checkToFrom_close_eq box12112_3_gram355_run (by decide +kernel)

private def box12112_3_gram356_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram354_right.bind (run row12112Orientation.signs 21 0xb263b372b362b263b372b362b263b372b362b263b372b362b263b372b362b263b372b263b3727285b263))).map Grid.toRows)
private def box12112_3_gram356_run0 : Option (Grid 12) := box12112_3_gram356_run0Rows.map Grid.ofRows
private theorem box12112_3_gram356_run0_eq : (box12112_3_gram354_right.bind (run row12112Orientation.signs 21 0xb263b372b362b263b372b362b263b372b362b263b372b362b263b372b362b263b372b263b3727285b263)) = box12112_3_gram356_run0 := by decide +kernel

private theorem box12112_3_gram356_run : box12112_3_gram354_right.bind (run row12112Orientation.signs 21 0xb263b372b362b263b372b362b263b372b362b263b372b362b263b372b362b263b372b263b3727285b263) = box12112_3_gram356_run0 :=
  box12112_3_gram356_run0_eq

private def box12112_3_gram356_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram356_run0 0 0 3 6 (95474591658269) false).map Grid.toRows)
private def box12112_3_gram356_left : Option (Grid 12) := box12112_3_gram356_leftRows.map Grid.ofRows
private theorem box12112_3_gram356_left_eq : splitChild? row12112Orientation.signs box12112_3_gram356_run0 0 0 3 6 (95474591658269) false = box12112_3_gram356_left := by decide +kernel

private def box12112_3_gram356_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram356_run0 0 0 3 6 (95474591658269) true).map Grid.toRows)
private def box12112_3_gram356_right : Option (Grid 12) := box12112_3_gram356_rightRows.map Grid.ofRows
private theorem box12112_3_gram356_right_eq : splitChild? row12112Orientation.signs box12112_3_gram356_run0 0 0 3 6 (95474591658269) true = box12112_3_gram356_right := by decide +kernel

private def box12112_3_gram357_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram356_left.bind (run row12112Orientation.signs 20 0xb1a4a152a2b1b1a4a152b432a2b143214296b1a5b263b372b17264808673b563b263763265326032))).map Grid.toRows)
private def box12112_3_gram357_run0 : Option (Grid 12) := box12112_3_gram357_run0Rows.map Grid.ofRows
private theorem box12112_3_gram357_run0_eq : (box12112_3_gram356_left.bind (run row12112Orientation.signs 20 0xb1a4a152a2b1b1a4a152b432a2b143214296b1a5b263b372b17264808673b563b263763265326032)) = box12112_3_gram357_run0 := by decide +kernel

private theorem box12112_3_gram357_run : box12112_3_gram356_left.bind (run row12112Orientation.signs 20 0xb1a4a152a2b1b1a4a152b432a2b143214296b1a5b263b372b17264808673b563b263763265326032) = box12112_3_gram357_run0 :=
  box12112_3_gram357_run0_eq

def box12112_3_gram357 : Tree 12 := .close 20 0xb1a4a152a2b1b1a4a152b432a2b143214296b1a5b263b372b17264808673b563b263763265326032
private theorem box12112_3_gram357_checked : box12112_3_gram357.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram356_left = true :=
  Tree.checkToFrom_close_eq box12112_3_gram357_run (by decide +kernel)

private def box12112_3_gram358_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram356_right.bind (run row12112Orientation.signs 32 0xa042a2b142b1b421b4804296b1a4b873b263b0638453b372b172b362a152b432a2b140314321643042967285b1a47563b2637263b372b172b362a152b432a2b143916480b1a576838673b563b263b372b172b36293629162b0627632653261326032))).map Grid.toRows)
private def box12112_3_gram358_run0 : Option (Grid 12) := box12112_3_gram358_run0Rows.map Grid.ofRows
private theorem box12112_3_gram358_run0_eq : (box12112_3_gram356_right.bind (run row12112Orientation.signs 32 0xa042a2b142b1b421b4804296b1a4b873b263b0638453b372b172b362a152b432a2b140314321643042967285b1a47563b2637263b372b172b362a152b432a2b143916480b1a576838673b563b263b372b172b36293629162b0627632653261326032)) = box12112_3_gram358_run0 := by decide +kernel

private def box12112_3_gram358_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram358_run0.bind (run row12112Orientation.signs 17 0xa042a2b142b1b421b4804296b1a4b873b263b0638453b372b172b362a152b432a2b1))).map Grid.toRows)
private def box12112_3_gram358_run32 : Option (Grid 12) := box12112_3_gram358_run32Rows.map Grid.ofRows
private theorem box12112_3_gram358_run32_eq : (box12112_3_gram358_run0.bind (run row12112Orientation.signs 17 0xa042a2b142b1b421b4804296b1a4b873b263b0638453b372b172b362a152b432a2b1)) = box12112_3_gram358_run32 := by decide +kernel

private theorem box12112_3_gram358_run : box12112_3_gram356_right.bind (run row12112Orientation.signs 49 0xa042a2b142b1b421b4804296b1a4b873b263b0638453b372b172b362a152b432a2b140314321643042967285b1a47563b2637263b372b172b362a152b432a2b143916480b1a576838673b563b263b372b172b36293629162b0627632653261326032) = box12112_3_gram358_run32 :=
  run_from_eq row12112Orientation.signs 32 17 0xa042a2b142b1b421b4804296b1a4b873b263b0638453b372b172b362a152b432a2b140314321643042967285b1a47563b2637263b372b172b362a152b432a2b143916480b1a576838673b563b263b372b172b36293629162b0627632653261326032 box12112_3_gram358_run0_eq (box12112_3_gram358_run32_eq)

def box12112_3_gram358 : Tree 12 := .close 49 0xa042a2b142b1b421b4804296b1a4b873b263b0638453b372b172b362a152b432a2b140314321643042967285b1a47563b2637263b372b172b362a152b432a2b143916480b1a576838673b563b263b372b172b36293629162b0627632653261326032
private theorem box12112_3_gram358_checked : box12112_3_gram358.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram356_right = true :=
  Tree.checkToFrom_close_eq box12112_3_gram358_run (by decide +kernel)

def box12112_3_gram356 : Tree 12 := .split 21 0xb263b372b362b263b372b362b263b372b362b263b372b362b263b372b362b263b372b263b3727285b263 3 6 (95474591658269) box12112_3_gram357 box12112_3_gram358
private theorem box12112_3_gram356_checked : box12112_3_gram356.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram354_right = true :=
  Tree.checkToFrom_split_eq box12112_3_gram356_run box12112_3_gram356_left_eq box12112_3_gram356_right_eq box12112_3_gram357_checked box12112_3_gram358_checked

def box12112_3_gram354 : Tree 12 := .split 11 0x42104031439193629271b120a194b063916261326032 2 8 (-131872118104254) box12112_3_gram355 box12112_3_gram356
private theorem box12112_3_gram354_checked : box12112_3_gram354.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram348_right = true :=
  Tree.checkToFrom_split_eq box12112_3_gram354_run box12112_3_gram354_left_eq box12112_3_gram354_right_eq box12112_3_gram355_checked box12112_3_gram356_checked

def box12112_3_gram348 : Tree 12 := .split 6 0x752151329271516265326132 3 6 (83357684625590) box12112_3_gram349 box12112_3_gram354
private theorem box12112_3_gram348_checked : box12112_3_gram348.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram336_right = true :=
  Tree.checkToFrom_split_eq box12112_3_gram348_run box12112_3_gram348_left_eq box12112_3_gram348_right_eq box12112_3_gram349_checked box12112_3_gram354_checked

def box12112_3_gram336 : Tree 12 := .split 23 0x82312130321072839172213032102130321021303210213032102130612032107283425365826032823172302130 3 6 (59123870560233) box12112_3_gram337 box12112_3_gram348
theorem box12112_3_gram336_checked : box12112_3_gram336.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram260_right = true :=
  Tree.checkToFrom_split_eq box12112_3_gram336_run box12112_3_gram336_left_eq box12112_3_gram336_right_eq box12112_3_gram337_checked box12112_3_gram348_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
