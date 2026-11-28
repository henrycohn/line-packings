module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11104Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11104Box07.Bounds

/-! # Gram checks for row 11104 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box11104_7_gram18_run : box11104_7_gram2_right.bind (run row11104Orientation.signs 0 0x0) = box11104_7_gram2_right :=
  run_from_zero row11104Orientation.signs 0 box11104_7_gram2_right

private def box11104_7_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_7_gram2_right 0 0 3 4 (61666581357052) false).map Grid.toRows)
private def box11104_7_gram18_left : Option (Grid 12) := box11104_7_gram18_leftRows.map Grid.ofRows
private theorem box11104_7_gram18_left_eq : splitChild? row11104Orientation.signs box11104_7_gram2_right 0 0 3 4 (61666581357052) false = box11104_7_gram18_left := by decide +kernel

private def box11104_7_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_7_gram2_right 0 0 3 4 (61666581357052) true).map Grid.toRows)
private def box11104_7_gram18_right : Option (Grid 12) := box11104_7_gram18_rightRows.map Grid.ofRows
private theorem box11104_7_gram18_right_eq : splitChild? row11104Orientation.signs box11104_7_gram2_right 0 0 3 4 (61666581357052) true = box11104_7_gram18_right := by decide +kernel

private def box11104_7_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_7_gram18_left.bind (run row11104Orientation.signs 1 0x4031))).map Grid.toRows)
private def box11104_7_gram19_run0 : Option (Grid 12) := box11104_7_gram19_run0Rows.map Grid.ofRows
private theorem box11104_7_gram19_run0_eq : (box11104_7_gram18_left.bind (run row11104Orientation.signs 1 0x4031)) = box11104_7_gram19_run0 := by decide +kernel

private theorem box11104_7_gram19_run : box11104_7_gram18_left.bind (run row11104Orientation.signs 1 0x4031) = box11104_7_gram19_run0 :=
  box11104_7_gram19_run0_eq

private def box11104_7_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_7_gram19_run0 0 0 3 6 (90071136145687) false).map Grid.toRows)
private def box11104_7_gram19_left : Option (Grid 12) := box11104_7_gram19_leftRows.map Grid.ofRows
private theorem box11104_7_gram19_left_eq : splitChild? row11104Orientation.signs box11104_7_gram19_run0 0 0 3 6 (90071136145687) false = box11104_7_gram19_left := by decide +kernel

private def box11104_7_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_7_gram19_run0 0 0 3 6 (90071136145687) true).map Grid.toRows)
private def box11104_7_gram19_right : Option (Grid 12) := box11104_7_gram19_rightRows.map Grid.ofRows
private theorem box11104_7_gram19_right_eq : splitChild? row11104Orientation.signs box11104_7_gram19_run0 0 0 3 6 (90071136145687) true = box11104_7_gram19_right := by decide +kernel

private def box11104_7_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_7_gram19_left.bind (run row11104Orientation.signs 1 0x9364))).map Grid.toRows)
private def box11104_7_gram20_run0 : Option (Grid 12) := box11104_7_gram20_run0Rows.map Grid.ofRows
private theorem box11104_7_gram20_run0_eq : (box11104_7_gram19_left.bind (run row11104Orientation.signs 1 0x9364)) = box11104_7_gram20_run0 := by decide +kernel

private theorem box11104_7_gram20_run : box11104_7_gram19_left.bind (run row11104Orientation.signs 1 0x9364) = box11104_7_gram20_run0 :=
  box11104_7_gram20_run0_eq

private def box11104_7_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_7_gram20_run0 0 0 3 4 (41406591414916) false).map Grid.toRows)
private def box11104_7_gram20_left : Option (Grid 12) := box11104_7_gram20_leftRows.map Grid.ofRows
private theorem box11104_7_gram20_left_eq : splitChild? row11104Orientation.signs box11104_7_gram20_run0 0 0 3 4 (41406591414916) false = box11104_7_gram20_left := by decide +kernel

private def box11104_7_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_7_gram20_run0 0 0 3 4 (41406591414916) true).map Grid.toRows)
private def box11104_7_gram20_right : Option (Grid 12) := box11104_7_gram20_rightRows.map Grid.ofRows
private theorem box11104_7_gram20_right_eq : splitChild? row11104Orientation.signs box11104_7_gram20_run0 0 0 3 4 (41406591414916) true = box11104_7_gram20_right := by decide +kernel

private def box11104_7_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_7_gram20_left.bind (run row11104Orientation.signs 3 0x3240a3414031))).map Grid.toRows)
private def box11104_7_gram21_run0 : Option (Grid 12) := box11104_7_gram21_run0Rows.map Grid.ofRows
private theorem box11104_7_gram21_run0_eq : (box11104_7_gram20_left.bind (run row11104Orientation.signs 3 0x3240a3414031)) = box11104_7_gram21_run0 := by decide +kernel

private theorem box11104_7_gram21_run : box11104_7_gram20_left.bind (run row11104Orientation.signs 3 0x3240a3414031) = box11104_7_gram21_run0 :=
  box11104_7_gram21_run0_eq

private def box11104_7_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_7_gram21_run0 0 0 3 6 (78583713700202) false).map Grid.toRows)
private def box11104_7_gram21_left : Option (Grid 12) := box11104_7_gram21_leftRows.map Grid.ofRows
private theorem box11104_7_gram21_left_eq : splitChild? row11104Orientation.signs box11104_7_gram21_run0 0 0 3 6 (78583713700202) false = box11104_7_gram21_left := by decide +kernel

private def box11104_7_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_7_gram21_run0 0 0 3 6 (78583713700202) true).map Grid.toRows)
private def box11104_7_gram21_right : Option (Grid 12) := box11104_7_gram21_rightRows.map Grid.ofRows
private theorem box11104_7_gram21_right_eq : splitChild? row11104Orientation.signs box11104_7_gram21_run0 0 0 3 6 (78583713700202) true = box11104_7_gram21_right := by decide +kernel

private def box11104_7_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_7_gram21_left.bind (run row11104Orientation.signs 32 0x42a55463a24365323260a365605265323260a643654350436052a37654a3a64365435043a361a376a16454a3a643a361a37654634263a6433260a376a164a643a3766194a674a764746391436031743093647063614360436031))).map Grid.toRows)
private def box11104_7_gram22_run0 : Option (Grid 12) := box11104_7_gram22_run0Rows.map Grid.ofRows
private theorem box11104_7_gram22_run0_eq : (box11104_7_gram21_left.bind (run row11104Orientation.signs 32 0x42a55463a24365323260a365605265323260a643654350436052a37654a3a64365435043a361a376a16454a3a643a361a37654634263a6433260a376a164a643a3766194a674a764746391436031743093647063614360436031)) = box11104_7_gram22_run0 := by decide +kernel

private def box11104_7_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_7_gram22_run0.bind (run row11104Orientation.signs 13 0x42a55463a24365323260a365605265323260a643654350436052))).map Grid.toRows)
private def box11104_7_gram22_run32 : Option (Grid 12) := box11104_7_gram22_run32Rows.map Grid.ofRows
private theorem box11104_7_gram22_run32_eq : (box11104_7_gram22_run0.bind (run row11104Orientation.signs 13 0x42a55463a24365323260a365605265323260a643654350436052)) = box11104_7_gram22_run32 := by decide +kernel

private theorem box11104_7_gram22_run : box11104_7_gram21_left.bind (run row11104Orientation.signs 45 0x42a55463a24365323260a365605265323260a643654350436052a37654a3a64365435043a361a376a16454a3a643a361a37654634263a6433260a376a164a643a3766194a674a764746391436031743093647063614360436031) = box11104_7_gram22_run32 :=
  run_from_eq row11104Orientation.signs 32 13 0x42a55463a24365323260a365605265323260a643654350436052a37654a3a64365435043a361a376a16454a3a643a361a37654634263a6433260a376a164a643a3766194a674a764746391436031743093647063614360436031 box11104_7_gram22_run0_eq (box11104_7_gram22_run32_eq)

def box11104_7_gram22 : Tree 12 := .close 45 0x42a55463a24365323260a365605265323260a643654350436052a37654a3a64365435043a361a376a16454a3a643a361a37654634263a6433260a376a164a643a3766194a674a764746391436031743093647063614360436031
private theorem box11104_7_gram22_checked : box11104_7_gram22.checkToFrom row11104Orientation.signs (fun _ => false) box11104_7_gram21_left = true :=
  Tree.checkToFrom_close_eq box11104_7_gram22_run (by decide +kernel)

private def box11104_7_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_7_gram21_right.bind (run row11104Orientation.signs 21 0xa164a376a643a376a6436031a3766194a674746351639143756265327430936472637063654360436031))).map Grid.toRows)
private def box11104_7_gram23_run0 : Option (Grid 12) := box11104_7_gram23_run0Rows.map Grid.ofRows
private theorem box11104_7_gram23_run0_eq : (box11104_7_gram21_right.bind (run row11104Orientation.signs 21 0xa164a376a643a376a6436031a3766194a674746351639143756265327430936472637063654360436031)) = box11104_7_gram23_run0 := by decide +kernel

private theorem box11104_7_gram23_run : box11104_7_gram21_right.bind (run row11104Orientation.signs 21 0xa164a376a643a376a6436031a3766194a674746351639143756265327430936472637063654360436031) = box11104_7_gram23_run0 :=
  box11104_7_gram23_run0_eq

private def box11104_7_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_7_gram23_run0 0 0 3 4 (31276596443848) false).map Grid.toRows)
private def box11104_7_gram23_left : Option (Grid 12) := box11104_7_gram23_leftRows.map Grid.ofRows
private theorem box11104_7_gram23_left_eq : splitChild? row11104Orientation.signs box11104_7_gram23_run0 0 0 3 4 (31276596443848) false = box11104_7_gram23_left := by decide +kernel

private def box11104_7_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_7_gram23_run0 0 0 3 4 (31276596443848) true).map Grid.toRows)
private def box11104_7_gram23_right : Option (Grid 12) := box11104_7_gram23_rightRows.map Grid.ofRows
private theorem box11104_7_gram23_right_eq : splitChild? row11104Orientation.signs box11104_7_gram23_run0 0 0 3 4 (31276596443848) true = box11104_7_gram23_right := by decide +kernel

private def box11104_7_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_7_gram23_left.bind (run row11104Orientation.signs 32 0x75a454a3756354636532a3613240a3764276327672a575a4a25454a375635463a643a2436532a361752132602140a376a764a164746342637163a643614360434031))).map Grid.toRows)
private def box11104_7_gram24_run0 : Option (Grid 12) := box11104_7_gram24_run0Rows.map Grid.ofRows
private theorem box11104_7_gram24_run0_eq : (box11104_7_gram23_left.bind (run row11104Orientation.signs 32 0x75a454a3756354636532a3613240a3764276327672a575a4a25454a375635463a643a2436532a361752132602140a376a764a164746342637163a643614360434031)) = box11104_7_gram24_run0 := by decide +kernel

private def box11104_7_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_7_gram24_run0.bind (run row11104Orientation.signs 1 0x75a4))).map Grid.toRows)
private def box11104_7_gram24_run32 : Option (Grid 12) := box11104_7_gram24_run32Rows.map Grid.ofRows
private theorem box11104_7_gram24_run32_eq : (box11104_7_gram24_run0.bind (run row11104Orientation.signs 1 0x75a4)) = box11104_7_gram24_run32 := by decide +kernel

private theorem box11104_7_gram24_run : box11104_7_gram23_left.bind (run row11104Orientation.signs 33 0x75a454a3756354636532a3613240a3764276327672a575a4a25454a375635463a643a2436532a361752132602140a376a764a164746342637163a643614360434031) = box11104_7_gram24_run32 :=
  run_from_eq row11104Orientation.signs 32 1 0x75a454a3756354636532a3613240a3764276327672a575a4a25454a375635463a643a2436532a361752132602140a376a764a164746342637163a643614360434031 box11104_7_gram24_run0_eq (box11104_7_gram24_run32_eq)

def box11104_7_gram24 : Tree 12 := .close 33 0x75a454a3756354636532a3613240a3764276327672a575a4a25454a375635463a643a2436532a361752132602140a376a764a164746342637163a643614360434031
private theorem box11104_7_gram24_checked : box11104_7_gram24.checkToFrom row11104Orientation.signs (fun _ => false) box11104_7_gram23_left = true :=
  Tree.checkToFrom_close_eq box11104_7_gram24_run (by decide +kernel)

private def box11104_7_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_7_gram23_right.bind (run row11104Orientation.signs 10 0xa543a352534254323240325454a3a243a3414031))).map Grid.toRows)
private def box11104_7_gram25_run0 : Option (Grid 12) := box11104_7_gram25_run0Rows.map Grid.ofRows
private theorem box11104_7_gram25_run0_eq : (box11104_7_gram23_right.bind (run row11104Orientation.signs 10 0xa543a352534254323240325454a3a243a3414031)) = box11104_7_gram25_run0 := by decide +kernel

private theorem box11104_7_gram25_run : box11104_7_gram23_right.bind (run row11104Orientation.signs 10 0xa543a352534254323240325454a3a243a3414031) = box11104_7_gram25_run0 :=
  box11104_7_gram25_run0_eq

def box11104_7_gram25 : Tree 12 := .close 10 0xa543a352534254323240325454a3a243a3414031
private theorem box11104_7_gram25_checked : box11104_7_gram25.checkToFrom row11104Orientation.signs (fun _ => false) box11104_7_gram23_right = true :=
  Tree.checkToFrom_close_eq box11104_7_gram25_run (by decide +kernel)

def box11104_7_gram23 : Tree 12 := .split 21 0xa164a376a643a376a6436031a3766194a674746351639143756265327430936472637063654360436031 3 4 (31276596443848) box11104_7_gram24 box11104_7_gram25
private theorem box11104_7_gram23_checked : box11104_7_gram23.checkToFrom row11104Orientation.signs (fun _ => false) box11104_7_gram21_right = true :=
  Tree.checkToFrom_split_eq box11104_7_gram23_run box11104_7_gram23_left_eq box11104_7_gram23_right_eq box11104_7_gram24_checked box11104_7_gram25_checked

def box11104_7_gram21 : Tree 12 := .split 3 0x3240a3414031 3 6 (78583713700202) box11104_7_gram22 box11104_7_gram23
private theorem box11104_7_gram21_checked : box11104_7_gram21.checkToFrom row11104Orientation.signs (fun _ => false) box11104_7_gram20_left = true :=
  Tree.checkToFrom_split_eq box11104_7_gram21_run box11104_7_gram21_left_eq box11104_7_gram21_right_eq box11104_7_gram22_checked box11104_7_gram23_checked

private def box11104_7_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_7_gram20_right.bind (run row11104Orientation.signs 26 0x75327561537675a4a764746372635163a653756265325432a34032407430a09754637263706390436043a341a041904140313240))).map Grid.toRows)
private def box11104_7_gram26_run0 : Option (Grid 12) := box11104_7_gram26_run0Rows.map Grid.ofRows
private theorem box11104_7_gram26_run0_eq : (box11104_7_gram20_right.bind (run row11104Orientation.signs 26 0x75327561537675a4a764746372635163a653756265325432a34032407430a09754637263706390436043a341a041904140313240)) = box11104_7_gram26_run0 := by decide +kernel

private theorem box11104_7_gram26_run : box11104_7_gram20_right.bind (run row11104Orientation.signs 26 0x75327561537675a4a764746372635163a653756265325432a34032407430a09754637263706390436043a341a041904140313240) = box11104_7_gram26_run0 :=
  box11104_7_gram26_run0_eq

def box11104_7_gram26 : Tree 12 := .close 26 0x75327561537675a4a764746372635163a653756265325432a34032407430a09754637263706390436043a341a041904140313240
private theorem box11104_7_gram26_checked : box11104_7_gram26.checkToFrom row11104Orientation.signs (fun _ => false) box11104_7_gram20_right = true :=
  Tree.checkToFrom_close_eq box11104_7_gram26_run (by decide +kernel)

def box11104_7_gram20 : Tree 12 := .split 1 0x9364 3 4 (41406591414916) box11104_7_gram21 box11104_7_gram26
private theorem box11104_7_gram20_checked : box11104_7_gram20.checkToFrom row11104Orientation.signs (fun _ => false) box11104_7_gram19_left = true :=
  Tree.checkToFrom_split_eq box11104_7_gram20_run box11104_7_gram20_left_eq box11104_7_gram20_right_eq box11104_7_gram21_checked box11104_7_gram26_checked

private theorem box11104_7_gram27_run : box11104_7_gram19_right.bind (run row11104Orientation.signs 0 0x0) = box11104_7_gram19_right :=
  run_from_zero row11104Orientation.signs 0 box11104_7_gram19_right

private def box11104_7_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_7_gram19_right 0 0 3 4 (41406591414916) false).map Grid.toRows)
private def box11104_7_gram27_left : Option (Grid 12) := box11104_7_gram27_leftRows.map Grid.ofRows
private theorem box11104_7_gram27_left_eq : splitChild? row11104Orientation.signs box11104_7_gram19_right 0 0 3 4 (41406591414916) false = box11104_7_gram27_left := by decide +kernel

private def box11104_7_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_7_gram19_right 0 0 3 4 (41406591414916) true).map Grid.toRows)
private def box11104_7_gram27_right : Option (Grid 12) := box11104_7_gram27_rightRows.map Grid.ofRows
private theorem box11104_7_gram27_right_eq : splitChild? row11104Orientation.signs box11104_7_gram19_right 0 0 3 4 (41406591414916) true = box11104_7_gram27_right := by decide +kernel

private def box11104_7_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_7_gram27_left.bind (run row11104Orientation.signs 7 0x74327263904132406543a3414031))).map Grid.toRows)
private def box11104_7_gram28_run0 : Option (Grid 12) := box11104_7_gram28_run0Rows.map Grid.ofRows
private theorem box11104_7_gram28_run0_eq : (box11104_7_gram27_left.bind (run row11104Orientation.signs 7 0x74327263904132406543a3414031)) = box11104_7_gram28_run0 := by decide +kernel

private theorem box11104_7_gram28_run : box11104_7_gram27_left.bind (run row11104Orientation.signs 7 0x74327263904132406543a3414031) = box11104_7_gram28_run0 :=
  box11104_7_gram28_run0_eq

private def box11104_7_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_7_gram28_run0 0 0 3 6 (101558558591171) false).map Grid.toRows)
private def box11104_7_gram28_left : Option (Grid 12) := box11104_7_gram28_leftRows.map Grid.ofRows
private theorem box11104_7_gram28_left_eq : splitChild? row11104Orientation.signs box11104_7_gram28_run0 0 0 3 6 (101558558591171) false = box11104_7_gram28_left := by decide +kernel

private def box11104_7_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_7_gram28_run0 0 0 3 6 (101558558591171) true).map Grid.toRows)
private def box11104_7_gram28_right : Option (Grid 12) := box11104_7_gram28_rightRows.map Grid.ofRows
private theorem box11104_7_gram28_right_eq : splitChild? row11104Orientation.signs box11104_7_gram28_run0 0 0 3 6 (101558558591171) true = box11104_7_gram28_right := by decide +kernel

private def box11104_7_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_7_gram28_left.bind (run row11104Orientation.signs 10 0xa376a164a643a376a643a376a674746354637263))).map Grid.toRows)
private def box11104_7_gram29_run0 : Option (Grid 12) := box11104_7_gram29_run0Rows.map Grid.ofRows
private theorem box11104_7_gram29_run0_eq : (box11104_7_gram28_left.bind (run row11104Orientation.signs 10 0xa376a164a643a376a643a376a674746354637263)) = box11104_7_gram29_run0 := by decide +kernel

private theorem box11104_7_gram29_run : box11104_7_gram28_left.bind (run row11104Orientation.signs 10 0xa376a164a643a376a643a376a674746354637263) = box11104_7_gram29_run0 :=
  box11104_7_gram29_run0_eq

private def box11104_7_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_7_gram29_run0 0 0 3 4 (31276596443848) false).map Grid.toRows)
private def box11104_7_gram29_left : Option (Grid 12) := box11104_7_gram29_leftRows.map Grid.ofRows
private theorem box11104_7_gram29_left_eq : splitChild? row11104Orientation.signs box11104_7_gram29_run0 0 0 3 4 (31276596443848) false = box11104_7_gram29_left := by decide +kernel

private def box11104_7_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_7_gram29_run0 0 0 3 4 (31276596443848) true).map Grid.toRows)
private def box11104_7_gram29_right : Option (Grid 12) := box11104_7_gram29_rightRows.map Grid.ofRows
private theorem box11104_7_gram29_right_eq : splitChild? row11104Orientation.signs box11104_7_gram29_run0 0 0 3 4 (31276596443848) true = box11104_7_gram29_right := by decide +kernel

private def box11104_7_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_7_gram29_left.bind (run row11104Orientation.signs 32 0x75a4a164a254a643a24354baa376b183b573a643a36175baa376619484938193b483b5737563a643914365327521324021407520b5a8b398b4a7a37675a4a7649364a16454a3746351637063a843a64360435043a3414031))).map Grid.toRows)
private def box11104_7_gram30_run0 : Option (Grid 12) := box11104_7_gram30_run0Rows.map Grid.ofRows
private theorem box11104_7_gram30_run0_eq : (box11104_7_gram29_left.bind (run row11104Orientation.signs 32 0x75a4a164a254a643a24354baa376b183b573a643a36175baa376619484938193b483b5737563a643914365327521324021407520b5a8b398b4a7a37675a4a7649364a16454a3746351637063a843a64360435043a3414031)) = box11104_7_gram30_run0 := by decide +kernel

private def box11104_7_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_7_gram30_run0.bind (run row11104Orientation.signs 12 0x75a4a164a254a643a24354baa376b183b573a643a36175ba))).map Grid.toRows)
private def box11104_7_gram30_run32 : Option (Grid 12) := box11104_7_gram30_run32Rows.map Grid.ofRows
private theorem box11104_7_gram30_run32_eq : (box11104_7_gram30_run0.bind (run row11104Orientation.signs 12 0x75a4a164a254a643a24354baa376b183b573a643a36175ba)) = box11104_7_gram30_run32 := by decide +kernel

private theorem box11104_7_gram30_run : box11104_7_gram29_left.bind (run row11104Orientation.signs 44 0x75a4a164a254a643a24354baa376b183b573a643a36175baa376619484938193b483b5737563a643914365327521324021407520b5a8b398b4a7a37675a4a7649364a16454a3746351637063a843a64360435043a3414031) = box11104_7_gram30_run32 :=
  run_from_eq row11104Orientation.signs 32 12 0x75a4a164a254a643a24354baa376b183b573a643a36175baa376619484938193b483b5737563a643914365327521324021407520b5a8b398b4a7a37675a4a7649364a16454a3746351637063a843a64360435043a3414031 box11104_7_gram30_run0_eq (box11104_7_gram30_run32_eq)

private def box11104_7_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_7_gram30_run32 0 0 3 6 (95814847368429) false).map Grid.toRows)
private def box11104_7_gram30_left : Option (Grid 12) := box11104_7_gram30_leftRows.map Grid.ofRows
private theorem box11104_7_gram30_left_eq : splitChild? row11104Orientation.signs box11104_7_gram30_run32 0 0 3 6 (95814847368429) false = box11104_7_gram30_left := by decide +kernel

private def box11104_7_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_7_gram30_run32 0 0 3 6 (95814847368429) true).map Grid.toRows)
private def box11104_7_gram30_right : Option (Grid 12) := box11104_7_gram30_rightRows.map Grid.ofRows
private theorem box11104_7_gram30_right_eq : splitChild? row11104Orientation.signs box11104_7_gram30_run32 0 0 3 6 (95814847368429) true = box11104_7_gram30_right := by decide +kernel

private def box11104_7_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_7_gram30_left.bind (run row11104Orientation.signs 26 0x637575a46573756354636532326075ba54baa7b9b4a7327672a575a4a7649764a25454a3b57375637463a24360436532a3616031))).map Grid.toRows)
private def box11104_7_gram31_run0 : Option (Grid 12) := box11104_7_gram31_run0Rows.map Grid.ofRows
private theorem box11104_7_gram31_run0_eq : (box11104_7_gram30_left.bind (run row11104Orientation.signs 26 0x637575a46573756354636532326075ba54baa7b9b4a7327672a575a4a7649764a25454a3b57375637463a24360436532a3616031)) = box11104_7_gram31_run0 := by decide +kernel

private theorem box11104_7_gram31_run : box11104_7_gram30_left.bind (run row11104Orientation.signs 26 0x637575a46573756354636532326075ba54baa7b9b4a7327672a575a4a7649764a25454a3b57375637463a24360436532a3616031) = box11104_7_gram31_run0 :=
  box11104_7_gram31_run0_eq

def box11104_7_gram31 : Tree 12 := .close 26 0x637575a46573756354636532326075ba54baa7b9b4a7327672a575a4a7649764a25454a3b57375637463a24360436532a3616031
private theorem box11104_7_gram31_checked : box11104_7_gram31.checkToFrom row11104Orientation.signs (fun _ => false) box11104_7_gram30_left = true :=
  Tree.checkToFrom_close_eq box11104_7_gram31_run (by decide +kernel)

private def box11104_7_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_7_gram30_right.bind (run row11104Orientation.signs 32 0x21b7b1a6217672a5b685b285826575a4a254b673b57365737263a643a2438243217075ba54baa7b9b398b4a7b397b197a376327672a575a4a76497649364b57375637463716386436532))).map Grid.toRows)
private def box11104_7_gram32_run0 : Option (Grid 12) := box11104_7_gram32_run0Rows.map Grid.ofRows
private theorem box11104_7_gram32_run0_eq : (box11104_7_gram30_right.bind (run row11104Orientation.signs 32 0x21b7b1a6217672a5b685b285826575a4a254b673b57365737263a643a2438243217075ba54baa7b9b398b4a7b397b197a376327672a575a4a76497649364b57375637463716386436532)) = box11104_7_gram32_run0 := by decide +kernel

private def box11104_7_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_7_gram32_run0.bind (run row11104Orientation.signs 5 0x21b7b1a6217672a5b685))).map Grid.toRows)
private def box11104_7_gram32_run32 : Option (Grid 12) := box11104_7_gram32_run32Rows.map Grid.ofRows
private theorem box11104_7_gram32_run32_eq : (box11104_7_gram32_run0.bind (run row11104Orientation.signs 5 0x21b7b1a6217672a5b685)) = box11104_7_gram32_run32 := by decide +kernel

private theorem box11104_7_gram32_run : box11104_7_gram30_right.bind (run row11104Orientation.signs 37 0x21b7b1a6217672a5b685b285826575a4a254b673b57365737263a643a2438243217075ba54baa7b9b398b4a7b397b197a376327672a575a4a76497649364b57375637463716386436532) = box11104_7_gram32_run32 :=
  run_from_eq row11104Orientation.signs 32 5 0x21b7b1a6217672a5b685b285826575a4a254b673b57365737263a643a2438243217075ba54baa7b9b398b4a7b397b197a376327672a575a4a76497649364b57375637463716386436532 box11104_7_gram32_run0_eq (box11104_7_gram32_run32_eq)

def box11104_7_gram32 : Tree 12 := .close 37 0x21b7b1a6217672a5b685b285826575a4a254b673b57365737263a643a2438243217075ba54baa7b9b398b4a7b397b197a376327672a575a4a76497649364b57375637463716386436532
private theorem box11104_7_gram32_checked : box11104_7_gram32.checkToFrom row11104Orientation.signs (fun _ => false) box11104_7_gram30_right = true :=
  Tree.checkToFrom_close_eq box11104_7_gram32_run (by decide +kernel)

def box11104_7_gram30 : Tree 12 := .split 44 0x75a4a164a254a643a24354baa376b183b573a643a36175baa376619484938193b483b5737563a643914365327521324021407520b5a8b398b4a7a37675a4a7649364a16454a3746351637063a843a64360435043a3414031 3 6 (95814847368429) box11104_7_gram31 box11104_7_gram32
private theorem box11104_7_gram30_checked : box11104_7_gram30.checkToFrom row11104Orientation.signs (fun _ => false) box11104_7_gram29_left = true :=
  Tree.checkToFrom_split_eq box11104_7_gram30_run box11104_7_gram30_left_eq box11104_7_gram30_right_eq box11104_7_gram31_checked box11104_7_gram32_checked

private def box11104_7_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_7_gram29_right.bind (run row11104Orientation.signs 16 0x4320327672a575a4a25454a3a76375637463a643a24375626532a34140313240))).map Grid.toRows)
private def box11104_7_gram33_run0 : Option (Grid 12) := box11104_7_gram33_run0Rows.map Grid.ofRows
private theorem box11104_7_gram33_run0_eq : (box11104_7_gram29_right.bind (run row11104Orientation.signs 16 0x4320327672a575a4a25454a3a76375637463a643a24375626532a34140313240)) = box11104_7_gram33_run0 := by decide +kernel

private theorem box11104_7_gram33_run : box11104_7_gram29_right.bind (run row11104Orientation.signs 16 0x4320327672a575a4a25454a3a76375637463a643a24375626532a34140313240) = box11104_7_gram33_run0 :=
  box11104_7_gram33_run0_eq

def box11104_7_gram33 : Tree 12 := .close 16 0x4320327672a575a4a25454a3a76375637463a643a24375626532a34140313240
private theorem box11104_7_gram33_checked : box11104_7_gram33.checkToFrom row11104Orientation.signs (fun _ => false) box11104_7_gram29_right = true :=
  Tree.checkToFrom_close_eq box11104_7_gram33_run (by decide +kernel)

def box11104_7_gram29 : Tree 12 := .split 10 0xa376a164a643a376a643a376a674746354637263 3 4 (31276596443848) box11104_7_gram30 box11104_7_gram33
private theorem box11104_7_gram29_checked : box11104_7_gram29.checkToFrom row11104Orientation.signs (fun _ => false) box11104_7_gram28_left = true :=
  Tree.checkToFrom_split_eq box11104_7_gram29_run box11104_7_gram29_left_eq box11104_7_gram29_right_eq box11104_7_gram30_checked box11104_7_gram33_checked

private def box11104_7_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_7_gram28_right.bind (run row11104Orientation.signs 14 0xa376a164a643a376a643a376a643a376a643a376a674746354637263))).map Grid.toRows)
private def box11104_7_gram34_run0 : Option (Grid 12) := box11104_7_gram34_run0Rows.map Grid.ofRows
private theorem box11104_7_gram34_run0_eq : (box11104_7_gram28_right.bind (run row11104Orientation.signs 14 0xa376a164a643a376a643a376a643a376a643a376a674746354637263)) = box11104_7_gram34_run0 := by decide +kernel

private theorem box11104_7_gram34_run : box11104_7_gram28_right.bind (run row11104Orientation.signs 14 0xa376a164a643a376a643a376a643a376a643a376a674746354637263) = box11104_7_gram34_run0 :=
  box11104_7_gram34_run0_eq

private def box11104_7_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_7_gram34_run0 0 0 3 4 (31276596443848) false).map Grid.toRows)
private def box11104_7_gram34_left : Option (Grid 12) := box11104_7_gram34_leftRows.map Grid.ofRows
private theorem box11104_7_gram34_left_eq : splitChild? row11104Orientation.signs box11104_7_gram34_run0 0 0 3 4 (31276596443848) false = box11104_7_gram34_left := by decide +kernel

private def box11104_7_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_7_gram34_run0 0 0 3 4 (31276596443848) true).map Grid.toRows)
private def box11104_7_gram34_right : Option (Grid 12) := box11104_7_gram34_rightRows.map Grid.ofRows
private theorem box11104_7_gram34_right_eq : splitChild? row11104Orientation.signs box11104_7_gram34_run0 0 0 3 4 (31276596443848) true = box11104_7_gram34_right := by decide +kernel

private def box11104_7_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_7_gram34_left.bind (run row11104Orientation.signs 32 0xb072b062605272b1b2717261b621213065bab0a9b197b097b1a63276b2a572a5b0a575a4a164a25471637063a643a24350435062605265ba54ba53b8a097a3766194b493b483b183b673b5737563a6439143a04390435043653232407520b398b397a37675a4a764936454a374637063a643814360435043a3414031))).map Grid.toRows)
private def box11104_7_gram35_run0 : Option (Grid 12) := box11104_7_gram35_run0Rows.map Grid.ofRows
private theorem box11104_7_gram35_run0_eq : (box11104_7_gram34_left.bind (run row11104Orientation.signs 32 0xb072b062605272b1b2717261b621213065bab0a9b197b097b1a63276b2a572a5b0a575a4a164a25471637063a643a24350435062605265ba54ba53b8a097a3766194b493b483b183b673b5737563a6439143a04390435043653232407520b398b397a37675a4a764936454a374637063a643814360435043a3414031)) = box11104_7_gram35_run0 := by decide +kernel

private def box11104_7_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_7_gram35_run0.bind (run row11104Orientation.signs 30 0xb072b062605272b1b2717261b621213065bab0a9b197b097b1a63276b2a572a5b0a575a4a164a25471637063a643a24350435062605265ba54ba53b8))).map Grid.toRows)
private def box11104_7_gram35_run32 : Option (Grid 12) := box11104_7_gram35_run32Rows.map Grid.ofRows
private theorem box11104_7_gram35_run32_eq : (box11104_7_gram35_run0.bind (run row11104Orientation.signs 30 0xb072b062605272b1b2717261b621213065bab0a9b197b097b1a63276b2a572a5b0a575a4a164a25471637063a643a24350435062605265ba54ba53b8)) = box11104_7_gram35_run32 := by decide +kernel

private theorem box11104_7_gram35_run : box11104_7_gram34_left.bind (run row11104Orientation.signs 62 0xb072b062605272b1b2717261b621213065bab0a9b197b097b1a63276b2a572a5b0a575a4a164a25471637063a643a24350435062605265ba54ba53b8a097a3766194b493b483b183b673b5737563a6439143a04390435043653232407520b398b397a37675a4a764936454a374637063a643814360435043a3414031) = box11104_7_gram35_run32 :=
  run_from_eq row11104Orientation.signs 32 30 0xb072b062605272b1b2717261b621213065bab0a9b197b097b1a63276b2a572a5b0a575a4a164a25471637063a643a24350435062605265ba54ba53b8a097a3766194b493b483b183b673b5737563a6439143a04390435043653232407520b398b397a37675a4a764936454a374637063a643814360435043a3414031 box11104_7_gram35_run0_eq (box11104_7_gram35_run32_eq)

def box11104_7_gram35 : Tree 12 := .close 62 0xb072b062605272b1b2717261b621213065bab0a9b197b097b1a63276b2a572a5b0a575a4a164a25471637063a643a24350435062605265ba54ba53b8a097a3766194b493b483b183b673b5737563a6439143a04390435043653232407520b398b397a37675a4a764936454a374637063a643814360435043a3414031
private theorem box11104_7_gram35_checked : box11104_7_gram35.checkToFrom row11104Orientation.signs (fun _ => false) box11104_7_gram34_left = true :=
  Tree.checkToFrom_close_eq box11104_7_gram35_run (by decide +kernel)

private def box11104_7_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_7_gram34_right.bind (run row11104Orientation.signs 18 0x31203276217672a575a4a25454a3a763756374637163a643a243614375626532a3413240))).map Grid.toRows)
private def box11104_7_gram36_run0 : Option (Grid 12) := box11104_7_gram36_run0Rows.map Grid.ofRows
private theorem box11104_7_gram36_run0_eq : (box11104_7_gram34_right.bind (run row11104Orientation.signs 18 0x31203276217672a575a4a25454a3a763756374637163a643a243614375626532a3413240)) = box11104_7_gram36_run0 := by decide +kernel

private theorem box11104_7_gram36_run : box11104_7_gram34_right.bind (run row11104Orientation.signs 18 0x31203276217672a575a4a25454a3a763756374637163a643a243614375626532a3413240) = box11104_7_gram36_run0 :=
  box11104_7_gram36_run0_eq

def box11104_7_gram36 : Tree 12 := .close 18 0x31203276217672a575a4a25454a3a763756374637163a643a243614375626532a3413240
private theorem box11104_7_gram36_checked : box11104_7_gram36.checkToFrom row11104Orientation.signs (fun _ => false) box11104_7_gram34_right = true :=
  Tree.checkToFrom_close_eq box11104_7_gram36_run (by decide +kernel)

def box11104_7_gram34 : Tree 12 := .split 14 0xa376a164a643a376a643a376a643a376a643a376a674746354637263 3 4 (31276596443848) box11104_7_gram35 box11104_7_gram36
private theorem box11104_7_gram34_checked : box11104_7_gram34.checkToFrom row11104Orientation.signs (fun _ => false) box11104_7_gram28_right = true :=
  Tree.checkToFrom_split_eq box11104_7_gram34_run box11104_7_gram34_left_eq box11104_7_gram34_right_eq box11104_7_gram35_checked box11104_7_gram36_checked

def box11104_7_gram28 : Tree 12 := .split 7 0x74327263904132406543a3414031 3 6 (101558558591171) box11104_7_gram29 box11104_7_gram34
private theorem box11104_7_gram28_checked : box11104_7_gram28.checkToFrom row11104Orientation.signs (fun _ => false) box11104_7_gram27_left = true :=
  Tree.checkToFrom_split_eq box11104_7_gram28_run box11104_7_gram28_left_eq box11104_7_gram28_right_eq box11104_7_gram29_checked box11104_7_gram34_checked

private def box11104_7_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_7_gram27_right.bind (run row11104Orientation.signs 14 0x637575a4756374637562653274325432324054637263654340313240))).map Grid.toRows)
private def box11104_7_gram37_run0 : Option (Grid 12) := box11104_7_gram37_run0Rows.map Grid.ofRows
private theorem box11104_7_gram37_run0_eq : (box11104_7_gram27_right.bind (run row11104Orientation.signs 14 0x637575a4756374637562653274325432324054637263654340313240)) = box11104_7_gram37_run0 := by decide +kernel

private theorem box11104_7_gram37_run : box11104_7_gram27_right.bind (run row11104Orientation.signs 14 0x637575a4756374637562653274325432324054637263654340313240) = box11104_7_gram37_run0 :=
  box11104_7_gram37_run0_eq

def box11104_7_gram37 : Tree 12 := .close 14 0x637575a4756374637562653274325432324054637263654340313240
private theorem box11104_7_gram37_checked : box11104_7_gram37.checkToFrom row11104Orientation.signs (fun _ => false) box11104_7_gram27_right = true :=
  Tree.checkToFrom_close_eq box11104_7_gram37_run (by decide +kernel)

def box11104_7_gram27 : Tree 12 := .split 0 0x0 3 4 (41406591414916) box11104_7_gram28 box11104_7_gram37
private theorem box11104_7_gram27_checked : box11104_7_gram27.checkToFrom row11104Orientation.signs (fun _ => false) box11104_7_gram19_right = true :=
  Tree.checkToFrom_split_eq box11104_7_gram27_run box11104_7_gram27_left_eq box11104_7_gram27_right_eq box11104_7_gram28_checked box11104_7_gram37_checked

def box11104_7_gram19 : Tree 12 := .split 1 0x4031 3 6 (90071136145687) box11104_7_gram20 box11104_7_gram27
private theorem box11104_7_gram19_checked : box11104_7_gram19.checkToFrom row11104Orientation.signs (fun _ => false) box11104_7_gram18_left = true :=
  Tree.checkToFrom_split_eq box11104_7_gram19_run box11104_7_gram19_left_eq box11104_7_gram19_right_eq box11104_7_gram20_checked box11104_7_gram27_checked

private def box11104_7_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_7_gram18_right.bind (run row11104Orientation.signs 32 0x327672a3a253a372a342a732a340324072a9a09772634263a253a342a042a2539062604270326032a3403240a097a2547263a0439062a042543292644263924370326032324093645463a3414031))).map Grid.toRows)
private def box11104_7_gram38_run0 : Option (Grid 12) := box11104_7_gram38_run0Rows.map Grid.ofRows
private theorem box11104_7_gram38_run0_eq : (box11104_7_gram18_right.bind (run row11104Orientation.signs 32 0x327672a3a253a372a342a732a340324072a9a09772634263a253a342a042a2539062604270326032a3403240a097a2547263a0439062a042543292644263924370326032324093645463a3414031)) = box11104_7_gram38_run0 := by decide +kernel

private def box11104_7_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_7_gram38_run0.bind (run row11104Orientation.signs 7 0x327672a3a253a372a342a732a340))).map Grid.toRows)
private def box11104_7_gram38_run32 : Option (Grid 12) := box11104_7_gram38_run32Rows.map Grid.ofRows
private theorem box11104_7_gram38_run32_eq : (box11104_7_gram38_run0.bind (run row11104Orientation.signs 7 0x327672a3a253a372a342a732a340)) = box11104_7_gram38_run32 := by decide +kernel

private theorem box11104_7_gram38_run : box11104_7_gram18_right.bind (run row11104Orientation.signs 39 0x327672a3a253a372a342a732a340324072a9a09772634263a253a342a042a2539062604270326032a3403240a097a2547263a0439062a042543292644263924370326032324093645463a3414031) = box11104_7_gram38_run32 :=
  run_from_eq row11104Orientation.signs 32 7 0x327672a3a253a372a342a732a340324072a9a09772634263a253a342a042a2539062604270326032a3403240a097a2547263a0439062a042543292644263924370326032324093645463a3414031 box11104_7_gram38_run0_eq (box11104_7_gram38_run32_eq)

def box11104_7_gram38 : Tree 12 := .close 39 0x327672a3a253a372a342a732a340324072a9a09772634263a253a342a042a2539062604270326032a3403240a097a2547263a0439062a042543292644263924370326032324093645463a3414031
private theorem box11104_7_gram38_checked : box11104_7_gram38.checkToFrom row11104Orientation.signs (fun _ => false) box11104_7_gram18_right = true :=
  Tree.checkToFrom_close_eq box11104_7_gram38_run (by decide +kernel)

def box11104_7_gram18 : Tree 12 := .split 0 0x0 3 4 (61666581357052) box11104_7_gram19 box11104_7_gram38
theorem box11104_7_gram18_checked : box11104_7_gram18.checkToFrom row11104Orientation.signs (fun _ => false) box11104_7_gram2_right = true :=
  Tree.checkToFrom_split_eq box11104_7_gram18_run box11104_7_gram18_left_eq box11104_7_gram18_right_eq box11104_7_gram19_checked box11104_7_gram38_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
