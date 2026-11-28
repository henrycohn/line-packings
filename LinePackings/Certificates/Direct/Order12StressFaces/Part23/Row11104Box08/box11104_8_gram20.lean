module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11104Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11104Box08.Bounds

/-! # Gram checks for row 11104 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box11104_8_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_8_gram2_right.bind (run row11104Orientation.signs 1 0xb386))).map Grid.toRows)
private def box11104_8_gram20_run0 : Option (Grid 12) := box11104_8_gram20_run0Rows.map Grid.ofRows
private theorem box11104_8_gram20_run0_eq : (box11104_8_gram2_right.bind (run row11104Orientation.signs 1 0xb386)) = box11104_8_gram20_run0 := by decide +kernel

private theorem box11104_8_gram20_run : box11104_8_gram2_right.bind (run row11104Orientation.signs 1 0xb386) = box11104_8_gram20_run0 :=
  box11104_8_gram20_run0_eq

private def box11104_8_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_8_gram20_run0 0 0 3 4 (62456216840595) false).map Grid.toRows)
private def box11104_8_gram20_left : Option (Grid 12) := box11104_8_gram20_leftRows.map Grid.ofRows
private theorem box11104_8_gram20_left_eq : splitChild? row11104Orientation.signs box11104_8_gram20_run0 0 0 3 4 (62456216840595) false = box11104_8_gram20_left := by decide +kernel

private def box11104_8_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_8_gram20_run0 0 0 3 4 (62456216840595) true).map Grid.toRows)
private def box11104_8_gram20_right : Option (Grid 12) := box11104_8_gram20_rightRows.map Grid.ofRows
private theorem box11104_8_gram20_right_eq : splitChild? row11104Orientation.signs box11104_8_gram20_run0 0 0 3 4 (62456216840595) true = box11104_8_gram20_right := by decide +kernel

private def box11104_8_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_8_gram20_left.bind (run row11104Orientation.signs 1 0x4031))).map Grid.toRows)
private def box11104_8_gram21_run0 : Option (Grid 12) := box11104_8_gram21_run0Rows.map Grid.ofRows
private theorem box11104_8_gram21_run0_eq : (box11104_8_gram20_left.bind (run row11104Orientation.signs 1 0x4031)) = box11104_8_gram21_run0 := by decide +kernel

private theorem box11104_8_gram21_run : box11104_8_gram20_left.bind (run row11104Orientation.signs 1 0x4031) = box11104_8_gram21_run0 :=
  box11104_8_gram21_run0_eq

private def box11104_8_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_8_gram21_run0 0 0 3 6 (90152801521133) false).map Grid.toRows)
private def box11104_8_gram21_left : Option (Grid 12) := box11104_8_gram21_leftRows.map Grid.ofRows
private theorem box11104_8_gram21_left_eq : splitChild? row11104Orientation.signs box11104_8_gram21_run0 0 0 3 6 (90152801521133) false = box11104_8_gram21_left := by decide +kernel

private def box11104_8_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_8_gram21_run0 0 0 3 6 (90152801521133) true).map Grid.toRows)
private def box11104_8_gram21_right : Option (Grid 12) := box11104_8_gram21_rightRows.map Grid.ofRows
private theorem box11104_8_gram21_right_eq : splitChild? row11104Orientation.signs box11104_8_gram21_run0 0 0 3 6 (90152801521133) true = box11104_8_gram21_right := by decide +kernel

private def box11104_8_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_8_gram21_left.bind (run row11104Orientation.signs 1 0x9364))).map Grid.toRows)
private def box11104_8_gram22_run0 : Option (Grid 12) := box11104_8_gram22_run0Rows.map Grid.ofRows
private theorem box11104_8_gram22_run0_eq : (box11104_8_gram21_left.bind (run row11104Orientation.signs 1 0x9364)) = box11104_8_gram22_run0 := by decide +kernel

private theorem box11104_8_gram22_run : box11104_8_gram21_left.bind (run row11104Orientation.signs 1 0x9364) = box11104_8_gram22_run0 :=
  box11104_8_gram22_run0_eq

private def box11104_8_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_8_gram22_run0 0 0 3 4 (42343625619343) false).map Grid.toRows)
private def box11104_8_gram22_left : Option (Grid 12) := box11104_8_gram22_leftRows.map Grid.ofRows
private theorem box11104_8_gram22_left_eq : splitChild? row11104Orientation.signs box11104_8_gram22_run0 0 0 3 4 (42343625619343) false = box11104_8_gram22_left := by decide +kernel

private def box11104_8_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_8_gram22_run0 0 0 3 4 (42343625619343) true).map Grid.toRows)
private def box11104_8_gram22_right : Option (Grid 12) := box11104_8_gram22_rightRows.map Grid.ofRows
private theorem box11104_8_gram22_right_eq : splitChild? row11104Orientation.signs box11104_8_gram22_run0 0 0 3 4 (42343625619343) true = box11104_8_gram22_right := by decide +kernel

private def box11104_8_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_8_gram22_left.bind (run row11104Orientation.signs 4 0x32406543a3414031))).map Grid.toRows)
private def box11104_8_gram23_run0 : Option (Grid 12) := box11104_8_gram23_run0Rows.map Grid.ofRows
private theorem box11104_8_gram23_run0_eq : (box11104_8_gram22_left.bind (run row11104Orientation.signs 4 0x32406543a3414031)) = box11104_8_gram23_run0 := by decide +kernel

private theorem box11104_8_gram23_run : box11104_8_gram22_left.bind (run row11104Orientation.signs 4 0x32406543a3414031) = box11104_8_gram23_run0 :=
  box11104_8_gram23_run0_eq

private def box11104_8_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_8_gram23_run0 0 0 3 6 (78832507000626) false).map Grid.toRows)
private def box11104_8_gram23_left : Option (Grid 12) := box11104_8_gram23_leftRows.map Grid.ofRows
private theorem box11104_8_gram23_left_eq : splitChild? row11104Orientation.signs box11104_8_gram23_run0 0 0 3 6 (78832507000626) false = box11104_8_gram23_left := by decide +kernel

private def box11104_8_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_8_gram23_run0 0 0 3 6 (78832507000626) true).map Grid.toRows)
private def box11104_8_gram23_right : Option (Grid 12) := box11104_8_gram23_rightRows.map Grid.ofRows
private theorem box11104_8_gram23_right_eq : splitChild? row11104Orientation.signs box11104_8_gram23_run0 0 0 3 6 (78832507000626) true = box11104_8_gram23_right := by decide +kernel

private def box11104_8_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_8_gram23_left.bind (run row11104Orientation.signs 26 0xa376a164a643a376726342635163a6433260a376a6436031a3766194a67474639143756265323260743093647263706360436031))).map Grid.toRows)
private def box11104_8_gram24_run0 : Option (Grid 12) := box11104_8_gram24_run0Rows.map Grid.ofRows
private theorem box11104_8_gram24_run0_eq : (box11104_8_gram23_left.bind (run row11104Orientation.signs 26 0xa376a164a643a376726342635163a6433260a376a6436031a3766194a67474639143756265323260743093647263706360436031)) = box11104_8_gram24_run0 := by decide +kernel

private theorem box11104_8_gram24_run : box11104_8_gram23_left.bind (run row11104Orientation.signs 26 0xa376a164a643a376726342635163a6433260a376a6436031a3766194a67474639143756265323260743093647263706360436031) = box11104_8_gram24_run0 :=
  box11104_8_gram24_run0_eq

private def box11104_8_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_8_gram24_run0 0 0 3 4 (32287330008717) false).map Grid.toRows)
private def box11104_8_gram24_left : Option (Grid 12) := box11104_8_gram24_leftRows.map Grid.ofRows
private theorem box11104_8_gram24_left_eq : splitChild? row11104Orientation.signs box11104_8_gram24_run0 0 0 3 4 (32287330008717) false = box11104_8_gram24_left := by decide +kernel

private def box11104_8_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_8_gram24_run0 0 0 3 4 (32287330008717) true).map Grid.toRows)
private def box11104_8_gram24_right : Option (Grid 12) := box11104_8_gram24_rightRows.map Grid.ofRows
private theorem box11104_8_gram24_right_eq : splitChild? row11104Orientation.signs box11104_8_gram24_run0 0 0 3 4 (32287330008717) true = box11104_8_gram24_right := by decide +kernel

private def box11104_8_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_8_gram24_left.bind (run row11104Orientation.signs 15 0x75a454a3756354636532a361752132602140a76474637163614360434031))).map Grid.toRows)
private def box11104_8_gram25_run0 : Option (Grid 12) := box11104_8_gram25_run0Rows.map Grid.ofRows
private theorem box11104_8_gram25_run0_eq : (box11104_8_gram24_left.bind (run row11104Orientation.signs 15 0x75a454a3756354636532a361752132602140a76474637163614360434031)) = box11104_8_gram25_run0 := by decide +kernel

private theorem box11104_8_gram25_run : box11104_8_gram24_left.bind (run row11104Orientation.signs 15 0x75a454a3756354636532a361752132602140a76474637163614360434031) = box11104_8_gram25_run0 :=
  box11104_8_gram25_run0_eq

def box11104_8_gram25 : Tree 12 := .close 15 0x75a454a3756354636532a361752132602140a76474637163614360434031
private theorem box11104_8_gram25_checked : box11104_8_gram25.checkToFrom row11104Orientation.signs (fun _ => false) box11104_8_gram24_left = true :=
  Tree.checkToFrom_close_eq box11104_8_gram25_run (by decide +kernel)

private def box11104_8_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_8_gram24_right.bind (run row11104Orientation.signs 19 0xa15454a35463a1635163a653a6435143a352534265323240325454a34263a2436143a3414031))).map Grid.toRows)
private def box11104_8_gram26_run0 : Option (Grid 12) := box11104_8_gram26_run0Rows.map Grid.ofRows
private theorem box11104_8_gram26_run0_eq : (box11104_8_gram24_right.bind (run row11104Orientation.signs 19 0xa15454a35463a1635163a653a6435143a352534265323240325454a34263a2436143a3414031)) = box11104_8_gram26_run0 := by decide +kernel

private theorem box11104_8_gram26_run : box11104_8_gram24_right.bind (run row11104Orientation.signs 19 0xa15454a35463a1635163a653a6435143a352534265323240325454a34263a2436143a3414031) = box11104_8_gram26_run0 :=
  box11104_8_gram26_run0_eq

def box11104_8_gram26 : Tree 12 := .close 19 0xa15454a35463a1635163a653a6435143a352534265323240325454a34263a2436143a3414031
private theorem box11104_8_gram26_checked : box11104_8_gram26.checkToFrom row11104Orientation.signs (fun _ => false) box11104_8_gram24_right = true :=
  Tree.checkToFrom_close_eq box11104_8_gram26_run (by decide +kernel)

def box11104_8_gram24 : Tree 12 := .split 26 0xa376a164a643a376726342635163a6433260a376a6436031a3766194a67474639143756265323260743093647263706360436031 3 4 (32287330008717) box11104_8_gram25 box11104_8_gram26
private theorem box11104_8_gram24_checked : box11104_8_gram24.checkToFrom row11104Orientation.signs (fun _ => false) box11104_8_gram23_left = true :=
  Tree.checkToFrom_split_eq box11104_8_gram24_run box11104_8_gram24_left_eq box11104_8_gram24_right_eq box11104_8_gram25_checked box11104_8_gram26_checked

private def box11104_8_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_8_gram23_right.bind (run row11104Orientation.signs 21 0xa376a643a376a643a376a643a376a6436031a3766194a674746391437430936454637263706360436031))).map Grid.toRows)
private def box11104_8_gram27_run0 : Option (Grid 12) := box11104_8_gram27_run0Rows.map Grid.ofRows
private theorem box11104_8_gram27_run0_eq : (box11104_8_gram23_right.bind (run row11104Orientation.signs 21 0xa376a643a376a643a376a643a376a6436031a3766194a674746391437430936454637263706360436031)) = box11104_8_gram27_run0 := by decide +kernel

private theorem box11104_8_gram27_run : box11104_8_gram23_right.bind (run row11104Orientation.signs 21 0xa376a643a376a643a376a643a376a6436031a3766194a674746391437430936454637263706360436031) = box11104_8_gram27_run0 :=
  box11104_8_gram27_run0_eq

private def box11104_8_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_8_gram27_run0 0 0 3 4 (32287330008717) false).map Grid.toRows)
private def box11104_8_gram27_left : Option (Grid 12) := box11104_8_gram27_leftRows.map Grid.ofRows
private theorem box11104_8_gram27_left_eq : splitChild? row11104Orientation.signs box11104_8_gram27_run0 0 0 3 4 (32287330008717) false = box11104_8_gram27_left := by decide +kernel

private def box11104_8_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_8_gram27_run0 0 0 3 4 (32287330008717) true).map Grid.toRows)
private def box11104_8_gram27_right : Option (Grid 12) := box11104_8_gram27_rightRows.map Grid.ofRows
private theorem box11104_8_gram27_right_eq : splitChild? row11104Orientation.signs box11104_8_gram27_run0 0 0 3 4 (32287330008717) true = box11104_8_gram27_right := by decide +kernel

private def box11104_8_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_8_gram27_left.bind (run row11104Orientation.signs 32 0x72617251517021303276517672a575a4a25475635463706350626052653254ba3254b483b57365435043b342504254bab2a5a25454a3b483b573a243b342a361b280b097a376b2a575a4a25454a3b573756354634263a643a24382436532a36190313260a37675a4a16454a3b5938493b4834263a643a3616031752132602140a7b9b397a376a76497649364a164b073746371635163a6439543754361436043a3414031))).map Grid.toRows)
private def box11104_8_gram28_run0 : Option (Grid 12) := box11104_8_gram28_run0Rows.map Grid.ofRows
private theorem box11104_8_gram28_run0_eq : (box11104_8_gram27_left.bind (run row11104Orientation.signs 32 0x72617251517021303276517672a575a4a25475635463706350626052653254ba3254b483b57365435043b342504254bab2a5a25454a3b483b573a243b342a361b280b097a376b2a575a4a25454a3b573756354634263a643a24382436532a36190313260a37675a4a16454a3b5938493b4834263a643a3616031752132602140a7b9b397a376a76497649364a164b073746371635163a6439543754361436043a3414031)) = box11104_8_gram28_run0 := by decide +kernel

private def box11104_8_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_8_gram28_run0.bind (run row11104Orientation.signs 32 0x72617251517021303276517672a575a4a25475635463706350626052653254ba3254b483b57365435043b342504254bab2a5a25454a3b483b573a243b342a361b280b097a376b2a575a4a25454a3b573756354634263a643a24382436532a36190313260))).map Grid.toRows)
private def box11104_8_gram28_run32 : Option (Grid 12) := box11104_8_gram28_run32Rows.map Grid.ofRows
private theorem box11104_8_gram28_run32_eq : (box11104_8_gram28_run0.bind (run row11104Orientation.signs 32 0x72617251517021303276517672a575a4a25475635463706350626052653254ba3254b483b57365435043b342504254bab2a5a25454a3b483b573a243b342a361b280b097a376b2a575a4a25454a3b573756354634263a643a24382436532a36190313260)) = box11104_8_gram28_run32 := by decide +kernel

private def box11104_8_gram28_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_8_gram28_run32.bind (run row11104Orientation.signs 18 0x72617251517021303276517672a575a4a25475635463706350626052653254ba3254b483))).map Grid.toRows)
private def box11104_8_gram28_run64 : Option (Grid 12) := box11104_8_gram28_run64Rows.map Grid.ofRows
private theorem box11104_8_gram28_run64_eq : (box11104_8_gram28_run32.bind (run row11104Orientation.signs 18 0x72617251517021303276517672a575a4a25475635463706350626052653254ba3254b483)) = box11104_8_gram28_run64 := by decide +kernel

private theorem box11104_8_gram28_run : box11104_8_gram27_left.bind (run row11104Orientation.signs 82 0x72617251517021303276517672a575a4a25475635463706350626052653254ba3254b483b57365435043b342504254bab2a5a25454a3b483b573a243b342a361b280b097a376b2a575a4a25454a3b573756354634263a643a24382436532a36190313260a37675a4a16454a3b5938493b4834263a643a3616031752132602140a7b9b397a376a76497649364a164b073746371635163a6439543754361436043a3414031) = box11104_8_gram28_run64 :=
  run_from_eq row11104Orientation.signs 32 50 0x72617251517021303276517672a575a4a25475635463706350626052653254ba3254b483b57365435043b342504254bab2a5a25454a3b483b573a243b342a361b280b097a376b2a575a4a25454a3b573756354634263a643a24382436532a36190313260a37675a4a16454a3b5938493b4834263a643a3616031752132602140a7b9b397a376a76497649364a164b073746371635163a6439543754361436043a3414031 box11104_8_gram28_run0_eq (run_from_eq row11104Orientation.signs 32 18 0x72617251517021303276517672a575a4a25475635463706350626052653254ba3254b483b57365435043b342504254bab2a5a25454a3b483b573a243b342a361b280b097a376b2a575a4a25454a3b573756354634263a643a24382436532a36190313260 box11104_8_gram28_run32_eq (box11104_8_gram28_run64_eq))

def box11104_8_gram28 : Tree 12 := .close 82 0x72617251517021303276517672a575a4a25475635463706350626052653254ba3254b483b57365435043b342504254bab2a5a25454a3b483b573a243b342a361b280b097a376b2a575a4a25454a3b573756354634263a643a24382436532a36190313260a37675a4a16454a3b5938493b4834263a643a3616031752132602140a7b9b397a376a76497649364a164b073746371635163a6439543754361436043a3414031
private theorem box11104_8_gram28_checked : box11104_8_gram28.checkToFrom row11104Orientation.signs (fun _ => false) box11104_8_gram27_left = true :=
  Tree.checkToFrom_close_eq box11104_8_gram28_run (by decide +kernel)

private def box11104_8_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_8_gram27_right.bind (run row11104Orientation.signs 7 0xa25454a3a2435432a34132404031))).map Grid.toRows)
private def box11104_8_gram29_run0 : Option (Grid 12) := box11104_8_gram29_run0Rows.map Grid.ofRows
private theorem box11104_8_gram29_run0_eq : (box11104_8_gram27_right.bind (run row11104Orientation.signs 7 0xa25454a3a2435432a34132404031)) = box11104_8_gram29_run0 := by decide +kernel

private theorem box11104_8_gram29_run : box11104_8_gram27_right.bind (run row11104Orientation.signs 7 0xa25454a3a2435432a34132404031) = box11104_8_gram29_run0 :=
  box11104_8_gram29_run0_eq

def box11104_8_gram29 : Tree 12 := .close 7 0xa25454a3a2435432a34132404031
private theorem box11104_8_gram29_checked : box11104_8_gram29.checkToFrom row11104Orientation.signs (fun _ => false) box11104_8_gram27_right = true :=
  Tree.checkToFrom_close_eq box11104_8_gram29_run (by decide +kernel)

def box11104_8_gram27 : Tree 12 := .split 21 0xa376a643a376a643a376a643a376a6436031a3766194a674746391437430936454637263706360436031 3 4 (32287330008717) box11104_8_gram28 box11104_8_gram29
private theorem box11104_8_gram27_checked : box11104_8_gram27.checkToFrom row11104Orientation.signs (fun _ => false) box11104_8_gram23_right = true :=
  Tree.checkToFrom_split_eq box11104_8_gram27_run box11104_8_gram27_left_eq box11104_8_gram27_right_eq box11104_8_gram28_checked box11104_8_gram29_checked

def box11104_8_gram23 : Tree 12 := .split 4 0x32406543a3414031 3 6 (78832507000626) box11104_8_gram24 box11104_8_gram27
private theorem box11104_8_gram23_checked : box11104_8_gram23.checkToFrom row11104Orientation.signs (fun _ => false) box11104_8_gram22_left = true :=
  Tree.checkToFrom_split_eq box11104_8_gram23_run box11104_8_gram23_left_eq box11104_8_gram23_right_eq box11104_8_gram24_checked box11104_8_gram27_checked

private def box11104_8_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_8_gram22_right.bind (run row11104Orientation.signs 30 0x75a4a76454a37563a65354327561a3413240a197a376a674a764746342635163a65375626532a34032407430a097706390436043a341a04190414031))).map Grid.toRows)
private def box11104_8_gram30_run0 : Option (Grid 12) := box11104_8_gram30_run0Rows.map Grid.ofRows
private theorem box11104_8_gram30_run0_eq : (box11104_8_gram22_right.bind (run row11104Orientation.signs 30 0x75a4a76454a37563a65354327561a3413240a197a376a674a764746342635163a65375626532a34032407430a097706390436043a341a04190414031)) = box11104_8_gram30_run0 := by decide +kernel

private theorem box11104_8_gram30_run : box11104_8_gram22_right.bind (run row11104Orientation.signs 30 0x75a4a76454a37563a65354327561a3413240a197a376a674a764746342635163a65375626532a34032407430a097706390436043a341a04190414031) = box11104_8_gram30_run0 :=
  box11104_8_gram30_run0_eq

def box11104_8_gram30 : Tree 12 := .close 30 0x75a4a76454a37563a65354327561a3413240a197a376a674a764746342635163a65375626532a34032407430a097706390436043a341a04190414031
private theorem box11104_8_gram30_checked : box11104_8_gram30.checkToFrom row11104Orientation.signs (fun _ => false) box11104_8_gram22_right = true :=
  Tree.checkToFrom_close_eq box11104_8_gram30_run (by decide +kernel)

def box11104_8_gram22 : Tree 12 := .split 1 0x9364 3 4 (42343625619343) box11104_8_gram23 box11104_8_gram30
private theorem box11104_8_gram22_checked : box11104_8_gram22.checkToFrom row11104Orientation.signs (fun _ => false) box11104_8_gram21_left = true :=
  Tree.checkToFrom_split_eq box11104_8_gram22_run box11104_8_gram22_left_eq box11104_8_gram22_right_eq box11104_8_gram23_checked box11104_8_gram30_checked

private def box11104_8_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_8_gram21_right.bind (run row11104Orientation.signs 1 0x6031))).map Grid.toRows)
private def box11104_8_gram31_run0 : Option (Grid 12) := box11104_8_gram31_run0Rows.map Grid.ofRows
private theorem box11104_8_gram31_run0_eq : (box11104_8_gram21_right.bind (run row11104Orientation.signs 1 0x6031)) = box11104_8_gram31_run0 := by decide +kernel

private theorem box11104_8_gram31_run : box11104_8_gram21_right.bind (run row11104Orientation.signs 1 0x6031) = box11104_8_gram31_run0 :=
  box11104_8_gram31_run0_eq

private def box11104_8_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_8_gram31_run0 0 0 3 4 (42343625619343) false).map Grid.toRows)
private def box11104_8_gram31_left : Option (Grid 12) := box11104_8_gram31_leftRows.map Grid.ofRows
private theorem box11104_8_gram31_left_eq : splitChild? row11104Orientation.signs box11104_8_gram31_run0 0 0 3 4 (42343625619343) false = box11104_8_gram31_left := by decide +kernel

private def box11104_8_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_8_gram31_run0 0 0 3 4 (42343625619343) true).map Grid.toRows)
private def box11104_8_gram31_right : Option (Grid 12) := box11104_8_gram31_rightRows.map Grid.ofRows
private theorem box11104_8_gram31_right_eq : splitChild? row11104Orientation.signs box11104_8_gram31_run0 0 0 3 4 (42343625619343) true = box11104_8_gram31_right := by decide +kernel

private def box11104_8_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_8_gram31_left.bind (run row11104Orientation.signs 3 0x3240a3414031))).map Grid.toRows)
private def box11104_8_gram32_run0 : Option (Grid 12) := box11104_8_gram32_run0Rows.map Grid.ofRows
private theorem box11104_8_gram32_run0_eq : (box11104_8_gram31_left.bind (run row11104Orientation.signs 3 0x3240a3414031)) = box11104_8_gram32_run0 := by decide +kernel

private theorem box11104_8_gram32_run : box11104_8_gram31_left.bind (run row11104Orientation.signs 3 0x3240a3414031) = box11104_8_gram32_run0 :=
  box11104_8_gram32_run0_eq

private def box11104_8_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_8_gram32_run0 0 0 3 6 (101473096041640) false).map Grid.toRows)
private def box11104_8_gram32_left : Option (Grid 12) := box11104_8_gram32_leftRows.map Grid.ofRows
private theorem box11104_8_gram32_left_eq : splitChild? row11104Orientation.signs box11104_8_gram32_run0 0 0 3 6 (101473096041640) false = box11104_8_gram32_left := by decide +kernel

private def box11104_8_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_8_gram32_run0 0 0 3 6 (101473096041640) true).map Grid.toRows)
private def box11104_8_gram32_right : Option (Grid 12) := box11104_8_gram32_rightRows.map Grid.ofRows
private theorem box11104_8_gram32_right_eq : splitChild? row11104Orientation.signs box11104_8_gram32_run0 0 0 3 6 (101473096041640) true = box11104_8_gram32_right := by decide +kernel

private def box11104_8_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_8_gram32_left.bind (run row11104Orientation.signs 13 0xa376a164a643a376a643a376a643a376a6747463743254637263))).map Grid.toRows)
private def box11104_8_gram33_run0 : Option (Grid 12) := box11104_8_gram33_run0Rows.map Grid.ofRows
private theorem box11104_8_gram33_run0_eq : (box11104_8_gram32_left.bind (run row11104Orientation.signs 13 0xa376a164a643a376a643a376a643a376a6747463743254637263)) = box11104_8_gram33_run0 := by decide +kernel

private theorem box11104_8_gram33_run : box11104_8_gram32_left.bind (run row11104Orientation.signs 13 0xa376a164a643a376a643a376a643a376a6747463743254637263) = box11104_8_gram33_run0 :=
  box11104_8_gram33_run0_eq

private def box11104_8_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_8_gram33_run0 0 0 3 4 (32287330008717) false).map Grid.toRows)
private def box11104_8_gram33_left : Option (Grid 12) := box11104_8_gram33_leftRows.map Grid.ofRows
private theorem box11104_8_gram33_left_eq : splitChild? row11104Orientation.signs box11104_8_gram33_run0 0 0 3 4 (32287330008717) false = box11104_8_gram33_left := by decide +kernel

private def box11104_8_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_8_gram33_run0 0 0 3 4 (32287330008717) true).map Grid.toRows)
private def box11104_8_gram33_right : Option (Grid 12) := box11104_8_gram33_rightRows.map Grid.ofRows
private theorem box11104_8_gram33_right_eq : splitChild? row11104Orientation.signs box11104_8_gram33_run0 0 0 3 4 (32287330008717) true = box11104_8_gram33_right := by decide +kernel

private def box11104_8_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_8_gram33_left.bind (run row11104Orientation.signs 28 0xb483b1838243814380439031b5938493b27372639543914390437261752132402140b39875a4936454a37463716351637543654361434031))).map Grid.toRows)
private def box11104_8_gram34_run0 : Option (Grid 12) := box11104_8_gram34_run0Rows.map Grid.ofRows
private theorem box11104_8_gram34_run0_eq : (box11104_8_gram33_left.bind (run row11104Orientation.signs 28 0xb483b1838243814380439031b5938493b27372639543914390437261752132402140b39875a4936454a37463716351637543654361434031)) = box11104_8_gram34_run0 := by decide +kernel

private theorem box11104_8_gram34_run : box11104_8_gram33_left.bind (run row11104Orientation.signs 28 0xb483b1838243814380439031b5938493b27372639543914390437261752132402140b39875a4936454a37463716351637543654361434031) = box11104_8_gram34_run0 :=
  box11104_8_gram34_run0_eq

private def box11104_8_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_8_gram34_run0 0 0 3 6 (95812948781386) false).map Grid.toRows)
private def box11104_8_gram34_left : Option (Grid 12) := box11104_8_gram34_leftRows.map Grid.ofRows
private theorem box11104_8_gram34_left_eq : splitChild? row11104Orientation.signs box11104_8_gram34_run0 0 0 3 6 (95812948781386) false = box11104_8_gram34_left := by decide +kernel

private def box11104_8_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_8_gram34_run0 0 0 3 6 (95812948781386) true).map Grid.toRows)
private def box11104_8_gram34_right : Option (Grid 12) := box11104_8_gram34_rightRows.map Grid.ofRows
private theorem box11104_8_gram34_right_eq : splitChild? row11104Orientation.signs box11104_8_gram34_run0 0 0 3 6 (95812948781386) true = box11104_8_gram34_right := by decide +kernel

private def box11104_8_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_8_gram34_left.bind (run row11104Orientation.signs 32 0x42b7b476427672a5b685b285826575a4a254b5736573756372638643a24382436532326054ba75b8a3768793b4938493b573876375636031879075baa7b9b397a76497649364746370638643614360436532))).map Grid.toRows)
private def box11104_8_gram35_run0 : Option (Grid 12) := box11104_8_gram35_run0Rows.map Grid.ofRows
private theorem box11104_8_gram35_run0_eq : (box11104_8_gram34_left.bind (run row11104Orientation.signs 32 0x42b7b476427672a5b685b285826575a4a254b5736573756372638643a24382436532326054ba75b8a3768793b4938493b573876375636031879075baa7b9b397a76497649364746370638643614360436532)) = box11104_8_gram35_run0 := by decide +kernel

private def box11104_8_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_8_gram35_run0.bind (run row11104Orientation.signs 9 0x42b7b476427672a5b685b285826575a4a254))).map Grid.toRows)
private def box11104_8_gram35_run32 : Option (Grid 12) := box11104_8_gram35_run32Rows.map Grid.ofRows
private theorem box11104_8_gram35_run32_eq : (box11104_8_gram35_run0.bind (run row11104Orientation.signs 9 0x42b7b476427672a5b685b285826575a4a254)) = box11104_8_gram35_run32 := by decide +kernel

private theorem box11104_8_gram35_run : box11104_8_gram34_left.bind (run row11104Orientation.signs 41 0x42b7b476427672a5b685b285826575a4a254b5736573756372638643a24382436532326054ba75b8a3768793b4938493b573876375636031879075baa7b9b397a76497649364746370638643614360436532) = box11104_8_gram35_run32 :=
  run_from_eq row11104Orientation.signs 32 9 0x42b7b476427672a5b685b285826575a4a254b5736573756372638643a24382436532326054ba75b8a3768793b4938493b573876375636031879075baa7b9b397a76497649364746370638643614360436532 box11104_8_gram35_run0_eq (box11104_8_gram35_run32_eq)

def box11104_8_gram35 : Tree 12 := .close 41 0x42b7b476427672a5b685b285826575a4a254b5736573756372638643a24382436532326054ba75b8a3768793b4938493b573876375636031879075baa7b9b397a76497649364746370638643614360436532
private theorem box11104_8_gram35_checked : box11104_8_gram35.checkToFrom row11104Orientation.signs (fun _ => false) box11104_8_gram34_left = true :=
  Tree.checkToFrom_close_eq box11104_8_gram35_run (by decide +kernel)

private def box11104_8_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_8_gram34_right.bind (run row11104Orientation.signs 32 0x21b7b1a6b685b2852175826575a4a154657351625142217054ba72b975b8b497b2858265b493b673b57365738763a6439243b271879075baa7b9b398b397b197b274a76497649364b5737563746372637163516370638643604365326031))).map Grid.toRows)
private def box11104_8_gram36_run0 : Option (Grid 12) := box11104_8_gram36_run0Rows.map Grid.ofRows
private theorem box11104_8_gram36_run0_eq : (box11104_8_gram34_right.bind (run row11104Orientation.signs 32 0x21b7b1a6b685b2852175826575a4a154657351625142217054ba72b975b8b497b2858265b493b673b57365738763a6439243b271879075baa7b9b398b397b197b274a76497649364b5737563746372637163516370638643604365326031)) = box11104_8_gram36_run0 := by decide +kernel

private def box11104_8_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_8_gram36_run0.bind (run row11104Orientation.signs 15 0x21b7b1a6b685b2852175826575a4a154657351625142217054ba72b975b8))).map Grid.toRows)
private def box11104_8_gram36_run32 : Option (Grid 12) := box11104_8_gram36_run32Rows.map Grid.ofRows
private theorem box11104_8_gram36_run32_eq : (box11104_8_gram36_run0.bind (run row11104Orientation.signs 15 0x21b7b1a6b685b2852175826575a4a154657351625142217054ba72b975b8)) = box11104_8_gram36_run32 := by decide +kernel

private theorem box11104_8_gram36_run : box11104_8_gram34_right.bind (run row11104Orientation.signs 47 0x21b7b1a6b685b2852175826575a4a154657351625142217054ba72b975b8b497b2858265b493b673b57365738763a6439243b271879075baa7b9b398b397b197b274a76497649364b5737563746372637163516370638643604365326031) = box11104_8_gram36_run32 :=
  run_from_eq row11104Orientation.signs 32 15 0x21b7b1a6b685b2852175826575a4a154657351625142217054ba72b975b8b497b2858265b493b673b57365738763a6439243b271879075baa7b9b398b397b197b274a76497649364b5737563746372637163516370638643604365326031 box11104_8_gram36_run0_eq (box11104_8_gram36_run32_eq)

def box11104_8_gram36 : Tree 12 := .close 47 0x21b7b1a6b685b2852175826575a4a154657351625142217054ba72b975b8b497b2858265b493b673b57365738763a6439243b271879075baa7b9b398b397b197b274a76497649364b5737563746372637163516370638643604365326031
private theorem box11104_8_gram36_checked : box11104_8_gram36.checkToFrom row11104Orientation.signs (fun _ => false) box11104_8_gram34_right = true :=
  Tree.checkToFrom_close_eq box11104_8_gram36_run (by decide +kernel)

def box11104_8_gram34 : Tree 12 := .split 28 0xb483b1838243814380439031b5938493b27372639543914390437261752132402140b39875a4936454a37463716351637543654361434031 3 6 (95812948781386) box11104_8_gram35 box11104_8_gram36
private theorem box11104_8_gram34_checked : box11104_8_gram34.checkToFrom row11104Orientation.signs (fun _ => false) box11104_8_gram33_left = true :=
  Tree.checkToFrom_split_eq box11104_8_gram34_run box11104_8_gram34_left_eq box11104_8_gram34_right_eq box11104_8_gram35_checked box11104_8_gram36_checked

private def box11104_8_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_8_gram33_right.bind (run row11104Orientation.signs 15 0x65737563534265323240752075a4325454a37463706360435043a3414031))).map Grid.toRows)
private def box11104_8_gram37_run0 : Option (Grid 12) := box11104_8_gram37_run0Rows.map Grid.ofRows
private theorem box11104_8_gram37_run0_eq : (box11104_8_gram33_right.bind (run row11104Orientation.signs 15 0x65737563534265323240752075a4325454a37463706360435043a3414031)) = box11104_8_gram37_run0 := by decide +kernel

private theorem box11104_8_gram37_run : box11104_8_gram33_right.bind (run row11104Orientation.signs 15 0x65737563534265323240752075a4325454a37463706360435043a3414031) = box11104_8_gram37_run0 :=
  box11104_8_gram37_run0_eq

def box11104_8_gram37 : Tree 12 := .close 15 0x65737563534265323240752075a4325454a37463706360435043a3414031
private theorem box11104_8_gram37_checked : box11104_8_gram37.checkToFrom row11104Orientation.signs (fun _ => false) box11104_8_gram33_right = true :=
  Tree.checkToFrom_close_eq box11104_8_gram37_run (by decide +kernel)

def box11104_8_gram33 : Tree 12 := .split 13 0xa376a164a643a376a643a376a643a376a6747463743254637263 3 4 (32287330008717) box11104_8_gram34 box11104_8_gram37
private theorem box11104_8_gram33_checked : box11104_8_gram33.checkToFrom row11104Orientation.signs (fun _ => false) box11104_8_gram32_left = true :=
  Tree.checkToFrom_split_eq box11104_8_gram33_run box11104_8_gram33_left_eq box11104_8_gram33_right_eq box11104_8_gram34_checked box11104_8_gram37_checked

private def box11104_8_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_8_gram32_right.bind (run row11104Orientation.signs 20 0xa376a164a643a376a643a376a643a376a643a376a643a376a674b67374637432b386546372636543))).map Grid.toRows)
private def box11104_8_gram38_run0 : Option (Grid 12) := box11104_8_gram38_run0Rows.map Grid.ofRows
private theorem box11104_8_gram38_run0_eq : (box11104_8_gram32_right.bind (run row11104Orientation.signs 20 0xa376a164a643a376a643a376a643a376a643a376a643a376a674b67374637432b386546372636543)) = box11104_8_gram38_run0 := by decide +kernel

private theorem box11104_8_gram38_run : box11104_8_gram32_right.bind (run row11104Orientation.signs 20 0xa376a164a643a376a643a376a643a376a643a376a643a376a674b67374637432b386546372636543) = box11104_8_gram38_run0 :=
  box11104_8_gram38_run0_eq

private def box11104_8_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_8_gram38_run0 0 0 3 4 (32287330008717) false).map Grid.toRows)
private def box11104_8_gram38_left : Option (Grid 12) := box11104_8_gram38_leftRows.map Grid.ofRows
private theorem box11104_8_gram38_left_eq : splitChild? row11104Orientation.signs box11104_8_gram38_run0 0 0 3 4 (32287330008717) false = box11104_8_gram38_left := by decide +kernel

private def box11104_8_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_8_gram38_run0 0 0 3 4 (32287330008717) true).map Grid.toRows)
private def box11104_8_gram38_right : Option (Grid 12) := box11104_8_gram38_rightRows.map Grid.ofRows
private theorem box11104_8_gram38_right_eq : splitChild? row11104Orientation.signs box11104_8_gram38_run0 0 0 3 4 (32287330008717) true = box11104_8_gram38_right := by decide +kernel

private def box11104_8_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_8_gram38_left.bind (run row11104Orientation.signs 32 0x532151702130512053b832b732b6b376b2a575a4a254b673b5737563726370635043b36250626052b621213054ba72b953b8b297b1a6b4763276b2a5a164a254b57365737263a2435043b63254ba72b9b197a376b2a575a4a2543254b5737163a643a243b271217075ba54bab197b1a6a3766194b493b483b183b673b573b273b56375637263a643924391436532726132407520b398b397a37675a4a764936454a3746371637063a6438143614360435043a3414031))).map Grid.toRows)
private def box11104_8_gram39_run0 : Option (Grid 12) := box11104_8_gram39_run0Rows.map Grid.ofRows
private theorem box11104_8_gram39_run0_eq : (box11104_8_gram38_left.bind (run row11104Orientation.signs 32 0x532151702130512053b832b732b6b376b2a575a4a254b673b5737563726370635043b36250626052b621213054ba72b953b8b297b1a6b4763276b2a5a164a254b57365737263a2435043b63254ba72b9b197a376b2a575a4a2543254b5737163a643a243b271217075ba54bab197b1a6a3766194b493b483b183b673b573b273b56375637263a643924391436532726132407520b398b397a37675a4a764936454a3746371637063a6438143614360435043a3414031)) = box11104_8_gram39_run0 := by decide +kernel

private def box11104_8_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_8_gram39_run0.bind (run row11104Orientation.signs 32 0x532151702130512053b832b732b6b376b2a575a4a254b673b5737563726370635043b36250626052b621213054ba72b953b8b297b1a6b4763276b2a5a164a254b57365737263a2435043b63254ba72b9b197a376b2a575a4a2543254b5737163a643a243b271217075ba54bab197b1a6a3766194b493))).map Grid.toRows)
private def box11104_8_gram39_run32 : Option (Grid 12) := box11104_8_gram39_run32Rows.map Grid.ofRows
private theorem box11104_8_gram39_run32_eq : (box11104_8_gram39_run0.bind (run row11104Orientation.signs 32 0x532151702130512053b832b732b6b376b2a575a4a254b673b5737563726370635043b36250626052b621213054ba72b953b8b297b1a6b4763276b2a5a164a254b57365737263a2435043b63254ba72b9b197a376b2a575a4a2543254b5737163a643a243b271217075ba54bab197b1a6a3766194b493)) = box11104_8_gram39_run32 := by decide +kernel

private def box11104_8_gram39_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_8_gram39_run32.bind (run row11104Orientation.signs 27 0x532151702130512053b832b732b6b376b2a575a4a254b673b5737563726370635043b36250626052b621213054ba72b953b8b297b1a6))).map Grid.toRows)
private def box11104_8_gram39_run64 : Option (Grid 12) := box11104_8_gram39_run64Rows.map Grid.ofRows
private theorem box11104_8_gram39_run64_eq : (box11104_8_gram39_run32.bind (run row11104Orientation.signs 27 0x532151702130512053b832b732b6b376b2a575a4a254b673b5737563726370635043b36250626052b621213054ba72b953b8b297b1a6)) = box11104_8_gram39_run64 := by decide +kernel

private theorem box11104_8_gram39_run : box11104_8_gram38_left.bind (run row11104Orientation.signs 91 0x532151702130512053b832b732b6b376b2a575a4a254b673b5737563726370635043b36250626052b621213054ba72b953b8b297b1a6b4763276b2a5a164a254b57365737263a2435043b63254ba72b9b197a376b2a575a4a2543254b5737163a643a243b271217075ba54bab197b1a6a3766194b493b483b183b673b573b273b56375637263a643924391436532726132407520b398b397a37675a4a764936454a3746371637063a6438143614360435043a3414031) = box11104_8_gram39_run64 :=
  run_from_eq row11104Orientation.signs 32 59 0x532151702130512053b832b732b6b376b2a575a4a254b673b5737563726370635043b36250626052b621213054ba72b953b8b297b1a6b4763276b2a5a164a254b57365737263a2435043b63254ba72b9b197a376b2a575a4a2543254b5737163a643a243b271217075ba54bab197b1a6a3766194b493b483b183b673b573b273b56375637263a643924391436532726132407520b398b397a37675a4a764936454a3746371637063a6438143614360435043a3414031 box11104_8_gram39_run0_eq (run_from_eq row11104Orientation.signs 32 27 0x532151702130512053b832b732b6b376b2a575a4a254b673b5737563726370635043b36250626052b621213054ba72b953b8b297b1a6b4763276b2a5a164a254b57365737263a2435043b63254ba72b9b197a376b2a575a4a2543254b5737163a643a243b271217075ba54bab197b1a6a3766194b493 box11104_8_gram39_run32_eq (box11104_8_gram39_run64_eq))

def box11104_8_gram39 : Tree 12 := .close 91 0x532151702130512053b832b732b6b376b2a575a4a254b673b5737563726370635043b36250626052b621213054ba72b953b8b297b1a6b4763276b2a5a164a254b57365737263a2435043b63254ba72b9b197a376b2a575a4a2543254b5737163a643a243b271217075ba54bab197b1a6a3766194b493b483b183b673b573b273b56375637263a643924391436532726132407520b398b397a37675a4a764936454a3746371637063a6438143614360435043a3414031
private theorem box11104_8_gram39_checked : box11104_8_gram39.checkToFrom row11104Orientation.signs (fun _ => false) box11104_8_gram38_left = true :=
  Tree.checkToFrom_close_eq box11104_8_gram39_run (by decide +kernel)

private def box11104_8_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_8_gram38_right.bind (run row11104Orientation.signs 12 0x6573756353426532324075a4325454a374637562a3414031))).map Grid.toRows)
private def box11104_8_gram40_run0 : Option (Grid 12) := box11104_8_gram40_run0Rows.map Grid.ofRows
private theorem box11104_8_gram40_run0_eq : (box11104_8_gram38_right.bind (run row11104Orientation.signs 12 0x6573756353426532324075a4325454a374637562a3414031)) = box11104_8_gram40_run0 := by decide +kernel

private theorem box11104_8_gram40_run : box11104_8_gram38_right.bind (run row11104Orientation.signs 12 0x6573756353426532324075a4325454a374637562a3414031) = box11104_8_gram40_run0 :=
  box11104_8_gram40_run0_eq

def box11104_8_gram40 : Tree 12 := .close 12 0x6573756353426532324075a4325454a374637562a3414031
private theorem box11104_8_gram40_checked : box11104_8_gram40.checkToFrom row11104Orientation.signs (fun _ => false) box11104_8_gram38_right = true :=
  Tree.checkToFrom_close_eq box11104_8_gram40_run (by decide +kernel)

def box11104_8_gram38 : Tree 12 := .split 20 0xa376a164a643a376a643a376a643a376a643a376a643a376a674b67374637432b386546372636543 3 4 (32287330008717) box11104_8_gram39 box11104_8_gram40
private theorem box11104_8_gram38_checked : box11104_8_gram38.checkToFrom row11104Orientation.signs (fun _ => false) box11104_8_gram32_right = true :=
  Tree.checkToFrom_split_eq box11104_8_gram38_run box11104_8_gram38_left_eq box11104_8_gram38_right_eq box11104_8_gram39_checked box11104_8_gram40_checked

def box11104_8_gram32 : Tree 12 := .split 3 0x3240a3414031 3 6 (101473096041640) box11104_8_gram33 box11104_8_gram38
private theorem box11104_8_gram32_checked : box11104_8_gram32.checkToFrom row11104Orientation.signs (fun _ => false) box11104_8_gram31_left = true :=
  Tree.checkToFrom_split_eq box11104_8_gram32_run box11104_8_gram32_left_eq box11104_8_gram32_right_eq box11104_8_gram33_checked box11104_8_gram38_checked

private def box11104_8_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_8_gram31_right.bind (run row11104Orientation.signs 17 0x637575a4756374637562653274325432324074305463726370636543604340313240))).map Grid.toRows)
private def box11104_8_gram41_run0 : Option (Grid 12) := box11104_8_gram41_run0Rows.map Grid.ofRows
private theorem box11104_8_gram41_run0_eq : (box11104_8_gram31_right.bind (run row11104Orientation.signs 17 0x637575a4756374637562653274325432324074305463726370636543604340313240)) = box11104_8_gram41_run0 := by decide +kernel

private theorem box11104_8_gram41_run : box11104_8_gram31_right.bind (run row11104Orientation.signs 17 0x637575a4756374637562653274325432324074305463726370636543604340313240) = box11104_8_gram41_run0 :=
  box11104_8_gram41_run0_eq

def box11104_8_gram41 : Tree 12 := .close 17 0x637575a4756374637562653274325432324074305463726370636543604340313240
private theorem box11104_8_gram41_checked : box11104_8_gram41.checkToFrom row11104Orientation.signs (fun _ => false) box11104_8_gram31_right = true :=
  Tree.checkToFrom_close_eq box11104_8_gram41_run (by decide +kernel)

def box11104_8_gram31 : Tree 12 := .split 1 0x6031 3 4 (42343625619343) box11104_8_gram32 box11104_8_gram41
private theorem box11104_8_gram31_checked : box11104_8_gram31.checkToFrom row11104Orientation.signs (fun _ => false) box11104_8_gram21_right = true :=
  Tree.checkToFrom_split_eq box11104_8_gram31_run box11104_8_gram31_left_eq box11104_8_gram31_right_eq box11104_8_gram32_checked box11104_8_gram41_checked

def box11104_8_gram21 : Tree 12 := .split 1 0x4031 3 6 (90152801521133) box11104_8_gram22 box11104_8_gram31
private theorem box11104_8_gram21_checked : box11104_8_gram21.checkToFrom row11104Orientation.signs (fun _ => false) box11104_8_gram20_left = true :=
  Tree.checkToFrom_split_eq box11104_8_gram21_run box11104_8_gram21_left_eq box11104_8_gram21_right_eq box11104_8_gram22_checked box11104_8_gram31_checked

private def box11104_8_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_8_gram20_right.bind (run row11104Orientation.signs 32 0x43213240423021304320327672a3a253a372a342a732a3b7a253a342a732a340a0977263a2539062a342a042a73260327261a340324070a9a097a25321439062a342a042a253a342a340a09792644263a2539062604270327261a3403240a0979264a254726342639062a0425432703260323240926442639243324093645463a341a0414031))).map Grid.toRows)
private def box11104_8_gram42_run0 : Option (Grid 12) := box11104_8_gram42_run0Rows.map Grid.ofRows
private theorem box11104_8_gram42_run0_eq : (box11104_8_gram20_right.bind (run row11104Orientation.signs 32 0x43213240423021304320327672a3a253a372a342a732a3b7a253a342a732a340a0977263a2539062a342a042a73260327261a340324070a9a097a25321439062a342a042a253a342a340a09792644263a2539062604270327261a3403240a0979264a254726342639062a0425432703260323240926442639243324093645463a341a0414031)) = box11104_8_gram42_run0 := by decide +kernel

private def box11104_8_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_8_gram42_run0.bind (run row11104Orientation.signs 32 0x43213240423021304320327672a3a253a372a342a732a3b7a253a342a732a340a0977263a2539062a342a042a73260327261a340324070a9a097a25321439062a342a042a253))).map Grid.toRows)
private def box11104_8_gram42_run32 : Option (Grid 12) := box11104_8_gram42_run32Rows.map Grid.ofRows
private theorem box11104_8_gram42_run32_eq : (box11104_8_gram42_run0.bind (run row11104Orientation.signs 32 0x43213240423021304320327672a3a253a372a342a732a3b7a253a342a732a340a0977263a2539062a342a042a73260327261a340324070a9a097a25321439062a342a042a253)) = box11104_8_gram42_run32 := by decide +kernel

private def box11104_8_gram42_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_8_gram42_run32.bind (run row11104Orientation.signs 3 0x432132404230))).map Grid.toRows)
private def box11104_8_gram42_run64 : Option (Grid 12) := box11104_8_gram42_run64Rows.map Grid.ofRows
private theorem box11104_8_gram42_run64_eq : (box11104_8_gram42_run32.bind (run row11104Orientation.signs 3 0x432132404230)) = box11104_8_gram42_run64 := by decide +kernel

private theorem box11104_8_gram42_run : box11104_8_gram20_right.bind (run row11104Orientation.signs 67 0x43213240423021304320327672a3a253a372a342a732a3b7a253a342a732a340a0977263a2539062a342a042a73260327261a340324070a9a097a25321439062a342a042a253a342a340a09792644263a2539062604270327261a3403240a0979264a254726342639062a0425432703260323240926442639243324093645463a341a0414031) = box11104_8_gram42_run64 :=
  run_from_eq row11104Orientation.signs 32 35 0x43213240423021304320327672a3a253a372a342a732a3b7a253a342a732a340a0977263a2539062a342a042a73260327261a340324070a9a097a25321439062a342a042a253a342a340a09792644263a2539062604270327261a3403240a0979264a254726342639062a0425432703260323240926442639243324093645463a341a0414031 box11104_8_gram42_run0_eq (run_from_eq row11104Orientation.signs 32 3 0x43213240423021304320327672a3a253a372a342a732a3b7a253a342a732a340a0977263a2539062a342a042a73260327261a340324070a9a097a25321439062a342a042a253 box11104_8_gram42_run32_eq (box11104_8_gram42_run64_eq))

def box11104_8_gram42 : Tree 12 := .close 67 0x43213240423021304320327672a3a253a372a342a732a3b7a253a342a732a340a0977263a2539062a342a042a73260327261a340324070a9a097a25321439062a342a042a253a342a340a09792644263a2539062604270327261a3403240a0979264a254726342639062a0425432703260323240926442639243324093645463a341a0414031
private theorem box11104_8_gram42_checked : box11104_8_gram42.checkToFrom row11104Orientation.signs (fun _ => false) box11104_8_gram20_right = true :=
  Tree.checkToFrom_close_eq box11104_8_gram42_run (by decide +kernel)

def box11104_8_gram20 : Tree 12 := .split 1 0xb386 3 4 (62456216840595) box11104_8_gram21 box11104_8_gram42
theorem box11104_8_gram20_checked : box11104_8_gram20.checkToFrom row11104Orientation.signs (fun _ => false) box11104_8_gram2_right = true :=
  Tree.checkToFrom_split_eq box11104_8_gram20_run box11104_8_gram20_left_eq box11104_8_gram20_right_eq box11104_8_gram21_checked box11104_8_gram42_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
