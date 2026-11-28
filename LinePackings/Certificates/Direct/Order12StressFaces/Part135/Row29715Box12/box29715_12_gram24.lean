module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29715Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29715Box12.Bounds

/-! # Gram checks for row 29715 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box29715_12_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_12_gram0_right.bind (run row29715Orientation.signs 1 0x8742))).map Grid.toRows)
private def box29715_12_gram24_run0 : Option (Grid 12) := box29715_12_gram24_run0Rows.map Grid.ofRows
private theorem box29715_12_gram24_run0_eq : (box29715_12_gram0_right.bind (run row29715Orientation.signs 1 0x8742)) = box29715_12_gram24_run0 := by decide +kernel

private theorem box29715_12_gram24_run : box29715_12_gram0_right.bind (run row29715Orientation.signs 1 0x8742) = box29715_12_gram24_run0 :=
  box29715_12_gram24_run0_eq

private def box29715_12_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_12_gram24_run0 0 0 1 2 (91611540559708) false).map Grid.toRows)
private def box29715_12_gram24_left : Option (Grid 12) := box29715_12_gram24_leftRows.map Grid.ofRows
private theorem box29715_12_gram24_left_eq : splitChild? row29715Orientation.signs box29715_12_gram24_run0 0 0 1 2 (91611540559708) false = box29715_12_gram24_left := by decide +kernel

private def box29715_12_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_12_gram24_run0 0 0 1 2 (91611540559708) true).map Grid.toRows)
private def box29715_12_gram24_right : Option (Grid 12) := box29715_12_gram24_rightRows.map Grid.ofRows
private theorem box29715_12_gram24_right_eq : splitChild? row29715Orientation.signs box29715_12_gram24_run0 0 0 1 2 (91611540559708) true = box29715_12_gram24_right := by decide +kernel

private theorem box29715_12_gram25_run : box29715_12_gram24_left.bind (run row29715Orientation.signs 0 0x0) = box29715_12_gram24_left :=
  run_from_zero row29715Orientation.signs 0 box29715_12_gram24_left

private def box29715_12_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_12_gram24_left 0 0 2 4 (-67906363565221) false).map Grid.toRows)
private def box29715_12_gram25_left : Option (Grid 12) := box29715_12_gram25_leftRows.map Grid.ofRows
private theorem box29715_12_gram25_left_eq : splitChild? row29715Orientation.signs box29715_12_gram24_left 0 0 2 4 (-67906363565221) false = box29715_12_gram25_left := by decide +kernel

private def box29715_12_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_12_gram24_left 0 0 2 4 (-67906363565221) true).map Grid.toRows)
private def box29715_12_gram25_right : Option (Grid 12) := box29715_12_gram25_rightRows.map Grid.ofRows
private theorem box29715_12_gram25_right_eq : splitChild? row29715Orientation.signs box29715_12_gram24_left 0 0 2 4 (-67906363565221) true = box29715_12_gram25_right := by decide +kernel

private theorem box29715_12_gram26_run : box29715_12_gram25_left.bind (run row29715Orientation.signs 0 0x0) = box29715_12_gram25_left :=
  run_from_zero row29715Orientation.signs 0 box29715_12_gram25_left

private def box29715_12_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_12_gram25_left 0 0 1 2 (59646916331018) false).map Grid.toRows)
private def box29715_12_gram26_left : Option (Grid 12) := box29715_12_gram26_leftRows.map Grid.ofRows
private theorem box29715_12_gram26_left_eq : splitChild? row29715Orientation.signs box29715_12_gram25_left 0 0 1 2 (59646916331018) false = box29715_12_gram26_left := by decide +kernel

private def box29715_12_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_12_gram25_left 0 0 1 2 (59646916331018) true).map Grid.toRows)
private def box29715_12_gram26_right : Option (Grid 12) := box29715_12_gram26_rightRows.map Grid.ofRows
private theorem box29715_12_gram26_right_eq : splitChild? row29715Orientation.signs box29715_12_gram25_left 0 0 1 2 (59646916331018) true = box29715_12_gram26_right := by decide +kernel

private def box29715_12_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_12_gram26_left.bind (run row29715Orientation.signs 10 0x52b6b26552b6b26552b6b2657182928152413210))).map Grid.toRows)
private def box29715_12_gram27_run0 : Option (Grid 12) := box29715_12_gram27_run0Rows.map Grid.ofRows
private theorem box29715_12_gram27_run0_eq : (box29715_12_gram26_left.bind (run row29715Orientation.signs 10 0x52b6b26552b6b26552b6b2657182928152413210)) = box29715_12_gram27_run0 := by decide +kernel

private theorem box29715_12_gram27_run : box29715_12_gram26_left.bind (run row29715Orientation.signs 10 0x52b6b26552b6b26552b6b2657182928152413210) = box29715_12_gram27_run0 :=
  box29715_12_gram27_run0_eq

private def box29715_12_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_12_gram27_run0 0 0 2 4 (-88018399296668) false).map Grid.toRows)
private def box29715_12_gram27_left : Option (Grid 12) := box29715_12_gram27_leftRows.map Grid.ofRows
private theorem box29715_12_gram27_left_eq : splitChild? row29715Orientation.signs box29715_12_gram27_run0 0 0 2 4 (-88018399296668) false = box29715_12_gram27_left := by decide +kernel

private def box29715_12_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_12_gram27_run0 0 0 2 4 (-88018399296668) true).map Grid.toRows)
private def box29715_12_gram27_right : Option (Grid 12) := box29715_12_gram27_rightRows.map Grid.ofRows
private theorem box29715_12_gram27_right_eq : splitChild? row29715Orientation.signs box29715_12_gram27_run0 0 0 2 4 (-88018399296668) true = box29715_12_gram27_right := by decide +kernel

private def box29715_12_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_12_gram27_left.bind (run row29715Orientation.signs 1 0x8742))).map Grid.toRows)
private def box29715_12_gram28_run0 : Option (Grid 12) := box29715_12_gram28_run0Rows.map Grid.ofRows
private theorem box29715_12_gram28_run0_eq : (box29715_12_gram27_left.bind (run row29715Orientation.signs 1 0x8742)) = box29715_12_gram28_run0 := by decide +kernel

private theorem box29715_12_gram28_run : box29715_12_gram27_left.bind (run row29715Orientation.signs 1 0x8742) = box29715_12_gram28_run0 :=
  box29715_12_gram28_run0_eq

private def box29715_12_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_12_gram28_run0 0 0 1 2 (43664604216673) false).map Grid.toRows)
private def box29715_12_gram28_left : Option (Grid 12) := box29715_12_gram28_leftRows.map Grid.ofRows
private theorem box29715_12_gram28_left_eq : splitChild? row29715Orientation.signs box29715_12_gram28_run0 0 0 1 2 (43664604216673) false = box29715_12_gram28_left := by decide +kernel

private def box29715_12_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_12_gram28_run0 0 0 1 2 (43664604216673) true).map Grid.toRows)
private def box29715_12_gram28_right : Option (Grid 12) := box29715_12_gram28_rightRows.map Grid.ofRows
private theorem box29715_12_gram28_right_eq : splitChild? row29715Orientation.signs box29715_12_gram28_run0 0 0 1 2 (43664604216673) true = box29715_12_gram28_right := by decide +kernel

private def box29715_12_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_12_gram28_left.bind (run row29715Orientation.signs 22 0x219661b5b165b19261926152913292b19281328183b9b265817471b2b821b32152b6b2658174714252413210))).map Grid.toRows)
private def box29715_12_gram29_run0 : Option (Grid 12) := box29715_12_gram29_run0Rows.map Grid.ofRows
private theorem box29715_12_gram29_run0_eq : (box29715_12_gram28_left.bind (run row29715Orientation.signs 22 0x219661b5b165b19261926152913292b19281328183b9b265817471b2b821b32152b6b2658174714252413210)) = box29715_12_gram29_run0 := by decide +kernel

private theorem box29715_12_gram29_run : box29715_12_gram28_left.bind (run row29715Orientation.signs 22 0x219661b5b165b19261926152913292b19281328183b9b265817471b2b821b32152b6b2658174714252413210) = box29715_12_gram29_run0 :=
  box29715_12_gram29_run0_eq

def box29715_12_gram29 : Tree 12 := .close 22 0x219661b5b165b19261926152913292b19281328183b9b265817471b2b821b32152b6b2658174714252413210
private theorem box29715_12_gram29_checked : box29715_12_gram29.checkToFrom row29715Orientation.signs (fun _ => false) box29715_12_gram28_left = true :=
  Tree.checkToFrom_close_eq box29715_12_gram29_run (by decide +kernel)

private def box29715_12_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_12_gram28_right.bind (run row29715Orientation.signs 7 0x91329281b2658174714252413210))).map Grid.toRows)
private def box29715_12_gram30_run0 : Option (Grid 12) := box29715_12_gram30_run0Rows.map Grid.ofRows
private theorem box29715_12_gram30_run0_eq : (box29715_12_gram28_right.bind (run row29715Orientation.signs 7 0x91329281b2658174714252413210)) = box29715_12_gram30_run0 := by decide +kernel

private theorem box29715_12_gram30_run : box29715_12_gram28_right.bind (run row29715Orientation.signs 7 0x91329281b2658174714252413210) = box29715_12_gram30_run0 :=
  box29715_12_gram30_run0_eq

private def box29715_12_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_12_gram30_run0 0 0 2 4 (-98074417162391) false).map Grid.toRows)
private def box29715_12_gram30_left : Option (Grid 12) := box29715_12_gram30_leftRows.map Grid.ofRows
private theorem box29715_12_gram30_left_eq : splitChild? row29715Orientation.signs box29715_12_gram30_run0 0 0 2 4 (-98074417162391) false = box29715_12_gram30_left := by decide +kernel

private def box29715_12_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_12_gram30_run0 0 0 2 4 (-98074417162391) true).map Grid.toRows)
private def box29715_12_gram30_right : Option (Grid 12) := box29715_12_gram30_rightRows.map Grid.ofRows
private theorem box29715_12_gram30_right_eq : splitChild? row29715Orientation.signs box29715_12_gram30_run0 0 0 2 4 (-98074417162391) true = box29715_12_gram30_right := by decide +kernel

private def box29715_12_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_12_gram30_left.bind (run row29715Orientation.signs 14 0xb253b39292b1b2919281b3215321b26581747182b152874281425241))).map Grid.toRows)
private def box29715_12_gram31_run0 : Option (Grid 12) := box29715_12_gram31_run0Rows.map Grid.ofRows
private theorem box29715_12_gram31_run0_eq : (box29715_12_gram30_left.bind (run row29715Orientation.signs 14 0xb253b39292b1b2919281b3215321b26581747182b152874281425241)) = box29715_12_gram31_run0 := by decide +kernel

private theorem box29715_12_gram31_run : box29715_12_gram30_left.bind (run row29715Orientation.signs 14 0xb253b39292b1b2919281b3215321b26581747182b152874281425241) = box29715_12_gram31_run0 :=
  box29715_12_gram31_run0_eq

def box29715_12_gram31 : Tree 12 := .close 14 0xb253b39292b1b2919281b3215321b26581747182b152874281425241
private theorem box29715_12_gram31_checked : box29715_12_gram31.checkToFrom row29715Orientation.signs (fun _ => false) box29715_12_gram30_left = true :=
  Tree.checkToFrom_close_eq box29715_12_gram31_run (by decide +kernel)

private def box29715_12_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_12_gram30_right.bind (run row29715Orientation.signs 12 0xb562b291928152b6b265817487427142913292b192815241))).map Grid.toRows)
private def box29715_12_gram32_run0 : Option (Grid 12) := box29715_12_gram32_run0Rows.map Grid.ofRows
private theorem box29715_12_gram32_run0_eq : (box29715_12_gram30_right.bind (run row29715Orientation.signs 12 0xb562b291928152b6b265817487427142913292b192815241)) = box29715_12_gram32_run0 := by decide +kernel

private theorem box29715_12_gram32_run : box29715_12_gram30_right.bind (run row29715Orientation.signs 12 0xb562b291928152b6b265817487427142913292b192815241) = box29715_12_gram32_run0 :=
  box29715_12_gram32_run0_eq

def box29715_12_gram32 : Tree 12 := .close 12 0xb562b291928152b6b265817487427142913292b192815241
private theorem box29715_12_gram32_checked : box29715_12_gram32.checkToFrom row29715Orientation.signs (fun _ => false) box29715_12_gram30_right = true :=
  Tree.checkToFrom_close_eq box29715_12_gram32_run (by decide +kernel)

def box29715_12_gram30 : Tree 12 := .split 7 0x91329281b2658174714252413210 2 4 (-98074417162391) box29715_12_gram31 box29715_12_gram32
private theorem box29715_12_gram30_checked : box29715_12_gram30.checkToFrom row29715Orientation.signs (fun _ => false) box29715_12_gram28_right = true :=
  Tree.checkToFrom_split_eq box29715_12_gram30_run box29715_12_gram30_left_eq box29715_12_gram30_right_eq box29715_12_gram31_checked box29715_12_gram32_checked

def box29715_12_gram28 : Tree 12 := .split 1 0x8742 1 2 (43664604216673) box29715_12_gram29 box29715_12_gram30
private theorem box29715_12_gram28_checked : box29715_12_gram28.checkToFrom row29715Orientation.signs (fun _ => false) box29715_12_gram27_left = true :=
  Tree.checkToFrom_split_eq box29715_12_gram28_run box29715_12_gram28_left_eq box29715_12_gram28_right_eq box29715_12_gram29_checked box29715_12_gram30_checked

private def box29715_12_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_12_gram27_right.bind (run row29715Orientation.signs 32 0x643232816431432163ba83b932b94396948664b5b365b26532649463b3928672b47276426142968163819281b86192615341432163ba619852b683964396948664b5b2658174916471b2b3928672b472b15276426142968163819281328194619261b421b32163ba619852b68396948664b5b265817471b28672b472b1527642614232819621b421b321a6406340324063ba83b9a4b652b664b5b265817471b2b472b1526142604292b19281b821b421b3214321a6403240a4b652b664b5b26576848174a6b271b2b472b4214321324052b664b5a2b5b2657142b421432152b6a275b2657182615287426042439152419421))).map Grid.toRows)
private def box29715_12_gram33_run0 : Option (Grid 12) := box29715_12_gram33_run0Rows.map Grid.ofRows
private theorem box29715_12_gram33_run0_eq : (box29715_12_gram27_right.bind (run row29715Orientation.signs 32 0x643232816431432163ba83b932b94396948664b5b365b26532649463b3928672b47276426142968163819281b86192615341432163ba619852b683964396948664b5b2658174916471b2b3928672b472b15276426142968163819281328194619261b421b32163ba619852b68396948664b5b265817471b28672b472b1527642614232819621b421b321a6406340324063ba83b9a4b652b664b5b265817471b2b472b1526142604292b19281b821b421b3214321a6403240a4b652b664b5b26576848174a6b271b2b472b4214321324052b664b5a2b5b2657142b421432152b6a275b2657182615287426042439152419421)) = box29715_12_gram33_run0 := by decide +kernel

private def box29715_12_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_12_gram33_run0.bind (run row29715Orientation.signs 32 0x643232816431432163ba83b932b94396948664b5b365b26532649463b3928672b47276426142968163819281b86192615341432163ba619852b683964396948664b5b2658174916471b2b3928672b472b15276426142968163819281328194619261b421b32163ba619852b68396948664b5b265817471b28672b472b1527642614232819621b421b321a6406340324063ba83b9a4b652b664b5b265817471b2b472b1526142604292b19281b821b421b321))).map Grid.toRows)
private def box29715_12_gram33_run32 : Option (Grid 12) := box29715_12_gram33_run32Rows.map Grid.ofRows
private theorem box29715_12_gram33_run32_eq : (box29715_12_gram33_run0.bind (run row29715Orientation.signs 32 0x643232816431432163ba83b932b94396948664b5b365b26532649463b3928672b47276426142968163819281b86192615341432163ba619852b683964396948664b5b2658174916471b2b3928672b472b15276426142968163819281328194619261b421b32163ba619852b68396948664b5b265817471b28672b472b1527642614232819621b421b321a6406340324063ba83b9a4b652b664b5b265817471b2b472b1526142604292b19281b821b421b321)) = box29715_12_gram33_run32 := by decide +kernel

private def box29715_12_gram33_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_12_gram33_run32.bind (run row29715Orientation.signs 32 0x643232816431432163ba83b932b94396948664b5b365b26532649463b3928672b47276426142968163819281b86192615341432163ba619852b683964396948664b5b2658174916471b2b3928672b472b15276426142968163819281328194619261b421b32163ba619852b68396948664b5))).map Grid.toRows)
private def box29715_12_gram33_run64 : Option (Grid 12) := box29715_12_gram33_run64Rows.map Grid.ofRows
private theorem box29715_12_gram33_run64_eq : (box29715_12_gram33_run32.bind (run row29715Orientation.signs 32 0x643232816431432163ba83b932b94396948664b5b365b26532649463b3928672b47276426142968163819281b86192615341432163ba619852b683964396948664b5b2658174916471b2b3928672b472b15276426142968163819281328194619261b421b32163ba619852b68396948664b5)) = box29715_12_gram33_run64 := by decide +kernel

private def box29715_12_gram33_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_12_gram33_run64.bind (run row29715Orientation.signs 25 0x643232816431432163ba83b932b94396948664b5b365b26532649463b3928672b47276426142968163819281b86192615341))).map Grid.toRows)
private def box29715_12_gram33_run96 : Option (Grid 12) := box29715_12_gram33_run96Rows.map Grid.ofRows
private theorem box29715_12_gram33_run96_eq : (box29715_12_gram33_run64.bind (run row29715Orientation.signs 25 0x643232816431432163ba83b932b94396948664b5b365b26532649463b3928672b47276426142968163819281b86192615341)) = box29715_12_gram33_run96 := by decide +kernel

private theorem box29715_12_gram33_run : box29715_12_gram27_right.bind (run row29715Orientation.signs 121 0x643232816431432163ba83b932b94396948664b5b365b26532649463b3928672b47276426142968163819281b86192615341432163ba619852b683964396948664b5b2658174916471b2b3928672b472b15276426142968163819281328194619261b421b32163ba619852b68396948664b5b265817471b28672b472b1527642614232819621b421b321a6406340324063ba83b9a4b652b664b5b265817471b2b472b1526142604292b19281b821b421b3214321a6403240a4b652b664b5b26576848174a6b271b2b472b4214321324052b664b5a2b5b2657142b421432152b6a275b2657182615287426042439152419421) = box29715_12_gram33_run96 :=
  run_from_eq row29715Orientation.signs 32 89 0x643232816431432163ba83b932b94396948664b5b365b26532649463b3928672b47276426142968163819281b86192615341432163ba619852b683964396948664b5b2658174916471b2b3928672b472b15276426142968163819281328194619261b421b32163ba619852b68396948664b5b265817471b28672b472b1527642614232819621b421b321a6406340324063ba83b9a4b652b664b5b265817471b2b472b1526142604292b19281b821b421b3214321a6403240a4b652b664b5b26576848174a6b271b2b472b4214321324052b664b5a2b5b2657142b421432152b6a275b2657182615287426042439152419421 box29715_12_gram33_run0_eq (run_from_eq row29715Orientation.signs 32 57 0x643232816431432163ba83b932b94396948664b5b365b26532649463b3928672b47276426142968163819281b86192615341432163ba619852b683964396948664b5b2658174916471b2b3928672b472b15276426142968163819281328194619261b421b32163ba619852b68396948664b5b265817471b28672b472b1527642614232819621b421b321a6406340324063ba83b9a4b652b664b5b265817471b2b472b1526142604292b19281b821b421b321 box29715_12_gram33_run32_eq (run_from_eq row29715Orientation.signs 32 25 0x643232816431432163ba83b932b94396948664b5b365b26532649463b3928672b47276426142968163819281b86192615341432163ba619852b683964396948664b5b2658174916471b2b3928672b472b15276426142968163819281328194619261b421b32163ba619852b68396948664b5 box29715_12_gram33_run64_eq (box29715_12_gram33_run96_eq)))

def box29715_12_gram33 : Tree 12 := .close 121 0x643232816431432163ba83b932b94396948664b5b365b26532649463b3928672b47276426142968163819281b86192615341432163ba619852b683964396948664b5b2658174916471b2b3928672b472b15276426142968163819281328194619261b421b32163ba619852b68396948664b5b265817471b28672b472b1527642614232819621b421b321a6406340324063ba83b9a4b652b664b5b265817471b2b472b1526142604292b19281b821b421b3214321a6403240a4b652b664b5b26576848174a6b271b2b472b4214321324052b664b5a2b5b2657142b421432152b6a275b2657182615287426042439152419421
private theorem box29715_12_gram33_checked : box29715_12_gram33.checkToFrom row29715Orientation.signs (fun _ => false) box29715_12_gram27_right = true :=
  Tree.checkToFrom_close_eq box29715_12_gram33_run (by decide +kernel)

def box29715_12_gram27 : Tree 12 := .split 10 0x52b6b26552b6b26552b6b2657182928152413210 2 4 (-88018399296668) box29715_12_gram28 box29715_12_gram33
private theorem box29715_12_gram27_checked : box29715_12_gram27.checkToFrom row29715Orientation.signs (fun _ => false) box29715_12_gram26_left = true :=
  Tree.checkToFrom_split_eq box29715_12_gram27_run box29715_12_gram27_left_eq box29715_12_gram27_right_eq box29715_12_gram28_checked box29715_12_gram33_checked

private def box29715_12_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_12_gram26_right.bind (run row29715Orientation.signs 3 0x803263203210))).map Grid.toRows)
private def box29715_12_gram34_run0 : Option (Grid 12) := box29715_12_gram34_run0Rows.map Grid.ofRows
private theorem box29715_12_gram34_run0_eq : (box29715_12_gram26_right.bind (run row29715Orientation.signs 3 0x803263203210)) = box29715_12_gram34_run0 := by decide +kernel

private theorem box29715_12_gram34_run : box29715_12_gram26_right.bind (run row29715Orientation.signs 3 0x803263203210) = box29715_12_gram34_run0 :=
  box29715_12_gram34_run0_eq

private def box29715_12_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_12_gram34_run0 0 0 2 4 (-88018399296668) false).map Grid.toRows)
private def box29715_12_gram34_left : Option (Grid 12) := box29715_12_gram34_leftRows.map Grid.ofRows
private theorem box29715_12_gram34_left_eq : splitChild? row29715Orientation.signs box29715_12_gram34_run0 0 0 2 4 (-88018399296668) false = box29715_12_gram34_left := by decide +kernel

private def box29715_12_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_12_gram34_run0 0 0 2 4 (-88018399296668) true).map Grid.toRows)
private def box29715_12_gram34_right : Option (Grid 12) := box29715_12_gram34_rightRows.map Grid.ofRows
private theorem box29715_12_gram34_right_eq : splitChild? row29715Orientation.signs box29715_12_gram34_run0 0 0 2 4 (-88018399296668) true = box29715_12_gram34_right := by decide +kernel

private def box29715_12_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_12_gram34_left.bind (run row29715Orientation.signs 2 0x87425241))).map Grid.toRows)
private def box29715_12_gram35_run0 : Option (Grid 12) := box29715_12_gram35_run0Rows.map Grid.ofRows
private theorem box29715_12_gram35_run0_eq : (box29715_12_gram34_left.bind (run row29715Orientation.signs 2 0x87425241)) = box29715_12_gram35_run0 := by decide +kernel

private theorem box29715_12_gram35_run : box29715_12_gram34_left.bind (run row29715Orientation.signs 2 0x87425241) = box29715_12_gram35_run0 :=
  box29715_12_gram35_run0_eq

private def box29715_12_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_12_gram35_run0 0 0 1 2 (75629228445363) false).map Grid.toRows)
private def box29715_12_gram35_left : Option (Grid 12) := box29715_12_gram35_leftRows.map Grid.ofRows
private theorem box29715_12_gram35_left_eq : splitChild? row29715Orientation.signs box29715_12_gram35_run0 0 0 1 2 (75629228445363) false = box29715_12_gram35_left := by decide +kernel

private def box29715_12_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_12_gram35_run0 0 0 1 2 (75629228445363) true).map Grid.toRows)
private def box29715_12_gram35_right : Option (Grid 12) := box29715_12_gram35_rightRows.map Grid.ofRows
private theorem box29715_12_gram35_right_eq : splitChild? row29715Orientation.signs box29715_12_gram35_run0 0 0 1 2 (75629228445363) true = box29715_12_gram35_right := by decide +kernel

private def box29715_12_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_12_gram35_left.bind (run row29715Orientation.signs 32 0x63baa642a470a274a043a470a043a470a640a453a043708243728021a47073a58174a2537382708271428042b321832153214021b265718281425241403143213210))).map Grid.toRows)
private def box29715_12_gram36_run0 : Option (Grid 12) := box29715_12_gram36_run0Rows.map Grid.ofRows
private theorem box29715_12_gram36_run0_eq : (box29715_12_gram35_left.bind (run row29715Orientation.signs 32 0x63baa642a470a274a043a470a043a470a640a453a043708243728021a47073a58174a2537382708271428042b321832153214021b265718281425241403143213210)) = box29715_12_gram36_run0 := by decide +kernel

private def box29715_12_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_12_gram36_run0.bind (run row29715Orientation.signs 1 0x63ba))).map Grid.toRows)
private def box29715_12_gram36_run32 : Option (Grid 12) := box29715_12_gram36_run32Rows.map Grid.ofRows
private theorem box29715_12_gram36_run32_eq : (box29715_12_gram36_run0.bind (run row29715Orientation.signs 1 0x63ba)) = box29715_12_gram36_run32 := by decide +kernel

private theorem box29715_12_gram36_run : box29715_12_gram35_left.bind (run row29715Orientation.signs 33 0x63baa642a470a274a043a470a043a470a640a453a043708243728021a47073a58174a2537382708271428042b321832153214021b265718281425241403143213210) = box29715_12_gram36_run32 :=
  run_from_eq row29715Orientation.signs 32 1 0x63baa642a470a274a043a470a043a470a640a453a043708243728021a47073a58174a2537382708271428042b321832153214021b265718281425241403143213210 box29715_12_gram36_run0_eq (box29715_12_gram36_run32_eq)

private def box29715_12_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_12_gram36_run32 0 0 2 4 (-98074417162391) false).map Grid.toRows)
private def box29715_12_gram36_left : Option (Grid 12) := box29715_12_gram36_leftRows.map Grid.ofRows
private theorem box29715_12_gram36_left_eq : splitChild? row29715Orientation.signs box29715_12_gram36_run32 0 0 2 4 (-98074417162391) false = box29715_12_gram36_left := by decide +kernel

private def box29715_12_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_12_gram36_run32 0 0 2 4 (-98074417162391) true).map Grid.toRows)
private def box29715_12_gram36_right : Option (Grid 12) := box29715_12_gram36_rightRows.map Grid.ofRows
private theorem box29715_12_gram36_right_eq : splitChild? row29715Orientation.signs box29715_12_gram36_run32 0 0 2 4 (-98074417162391) true = box29715_12_gram36_right := by decide +kernel

private def box29715_12_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_12_gram36_left.bind (run row29715Orientation.signs 5 0x715475a3738287427142))).map Grid.toRows)
private def box29715_12_gram37_run0 : Option (Grid 12) := box29715_12_gram37_run0Rows.map Grid.ofRows
private theorem box29715_12_gram37_run0_eq : (box29715_12_gram36_left.bind (run row29715Orientation.signs 5 0x715475a3738287427142)) = box29715_12_gram37_run0 := by decide +kernel

private theorem box29715_12_gram37_run : box29715_12_gram36_left.bind (run row29715Orientation.signs 5 0x715475a3738287427142) = box29715_12_gram37_run0 :=
  box29715_12_gram37_run0_eq

def box29715_12_gram37 : Tree 12 := .close 5 0x715475a3738287427142
private theorem box29715_12_gram37_checked : box29715_12_gram37.checkToFrom row29715Orientation.signs (fun _ => false) box29715_12_gram36_left = true :=
  Tree.checkToFrom_close_eq box29715_12_gram37_run (by decide +kernel)

private def box29715_12_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_12_gram36_right.bind (run row29715Orientation.signs 29 0x86b1b89186216198b18691866185857481742174715475a3738286727642b8917541852153218396768481746352874286426342714285325241))).map Grid.toRows)
private def box29715_12_gram38_run0 : Option (Grid 12) := box29715_12_gram38_run0Rows.map Grid.ofRows
private theorem box29715_12_gram38_run0_eq : (box29715_12_gram36_right.bind (run row29715Orientation.signs 29 0x86b1b89186216198b18691866185857481742174715475a3738286727642b8917541852153218396768481746352874286426342714285325241)) = box29715_12_gram38_run0 := by decide +kernel

private theorem box29715_12_gram38_run : box29715_12_gram36_right.bind (run row29715Orientation.signs 29 0x86b1b89186216198b18691866185857481742174715475a3738286727642b8917541852153218396768481746352874286426342714285325241) = box29715_12_gram38_run0 :=
  box29715_12_gram38_run0_eq

def box29715_12_gram38 : Tree 12 := .close 29 0x86b1b89186216198b18691866185857481742174715475a3738286727642b8917541852153218396768481746352874286426342714285325241
private theorem box29715_12_gram38_checked : box29715_12_gram38.checkToFrom row29715Orientation.signs (fun _ => false) box29715_12_gram36_right = true :=
  Tree.checkToFrom_close_eq box29715_12_gram38_run (by decide +kernel)

def box29715_12_gram36 : Tree 12 := .split 33 0x63baa642a470a274a043a470a043a470a640a453a043708243728021a47073a58174a2537382708271428042b321832153214021b265718281425241403143213210 2 4 (-98074417162391) box29715_12_gram37 box29715_12_gram38
private theorem box29715_12_gram36_checked : box29715_12_gram36.checkToFrom row29715Orientation.signs (fun _ => false) box29715_12_gram35_left = true :=
  Tree.checkToFrom_split_eq box29715_12_gram36_run box29715_12_gram36_left_eq box29715_12_gram36_right_eq box29715_12_gram37_checked box29715_12_gram38_checked

private def box29715_12_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_12_gram35_right.bind (run row29715Orientation.signs 11 0x715475a37132532173a5738271425241832153213210))).map Grid.toRows)
private def box29715_12_gram39_run0 : Option (Grid 12) := box29715_12_gram39_run0Rows.map Grid.ofRows
private theorem box29715_12_gram39_run0_eq : (box29715_12_gram35_right.bind (run row29715Orientation.signs 11 0x715475a37132532173a5738271425241832153213210)) = box29715_12_gram39_run0 := by decide +kernel

private theorem box29715_12_gram39_run : box29715_12_gram35_right.bind (run row29715Orientation.signs 11 0x715475a37132532173a5738271425241832153213210) = box29715_12_gram39_run0 :=
  box29715_12_gram39_run0_eq

def box29715_12_gram39 : Tree 12 := .close 11 0x715475a37132532173a5738271425241832153213210
private theorem box29715_12_gram39_checked : box29715_12_gram39.checkToFrom row29715Orientation.signs (fun _ => false) box29715_12_gram35_right = true :=
  Tree.checkToFrom_close_eq box29715_12_gram39_run (by decide +kernel)

def box29715_12_gram35 : Tree 12 := .split 2 0x87425241 1 2 (75629228445363) box29715_12_gram36 box29715_12_gram39
private theorem box29715_12_gram35_checked : box29715_12_gram35.checkToFrom row29715Orientation.signs (fun _ => false) box29715_12_gram34_left = true :=
  Tree.checkToFrom_split_eq box29715_12_gram35_run box29715_12_gram35_left_eq box29715_12_gram35_right_eq box29715_12_gram36_checked box29715_12_gram39_checked

private def box29715_12_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_12_gram34_right.bind (run row29715Orientation.signs 15 0x52b6b26552b6b265a64052b6b265a47052b6b26570828742804260425241))).map Grid.toRows)
private def box29715_12_gram40_run0 : Option (Grid 12) := box29715_12_gram40_run0Rows.map Grid.ofRows
private theorem box29715_12_gram40_run0_eq : (box29715_12_gram34_right.bind (run row29715Orientation.signs 15 0x52b6b26552b6b265a64052b6b265a47052b6b26570828742804260425241)) = box29715_12_gram40_run0 := by decide +kernel

private theorem box29715_12_gram40_run : box29715_12_gram34_right.bind (run row29715Orientation.signs 15 0x52b6b26552b6b265a64052b6b265a47052b6b26570828742804260425241) = box29715_12_gram40_run0 :=
  box29715_12_gram40_run0_eq

private def box29715_12_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_12_gram40_run0 0 0 1 2 (75629228445363) false).map Grid.toRows)
private def box29715_12_gram40_left : Option (Grid 12) := box29715_12_gram40_leftRows.map Grid.ofRows
private theorem box29715_12_gram40_left_eq : splitChild? row29715Orientation.signs box29715_12_gram40_run0 0 0 1 2 (75629228445363) false = box29715_12_gram40_left := by decide +kernel

private def box29715_12_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_12_gram40_run0 0 0 1 2 (75629228445363) true).map Grid.toRows)
private def box29715_12_gram40_right : Option (Grid 12) := box29715_12_gram40_rightRows.map Grid.ofRows
private theorem box29715_12_gram40_right_eq : splitChild? row29715Orientation.signs box29715_12_gram40_run0 0 0 1 2 (75629228445363) true = box29715_12_gram40_right := by decide +kernel

private def box29715_12_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_12_gram40_left.bind (run row29715Orientation.signs 32 0x843242514321321083b921b9b365b265b165526361329281b821532163ba52b6b2658174a653a6b271b26352b15261527142b321532163ba52b6b265a253718263425241b321532143213210))).map Grid.toRows)
private def box29715_12_gram41_run0 : Option (Grid 12) := box29715_12_gram41_run0Rows.map Grid.ofRows
private theorem box29715_12_gram41_run0_eq : (box29715_12_gram40_left.bind (run row29715Orientation.signs 32 0x843242514321321083b921b9b365b265b165526361329281b821532163ba52b6b2658174a653a6b271b26352b15261527142b321532163ba52b6b265a253718263425241b321532143213210)) = box29715_12_gram41_run0 := by decide +kernel

private def box29715_12_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_12_gram41_run0.bind (run row29715Orientation.signs 6 0x843242514321321083b921b9))).map Grid.toRows)
private def box29715_12_gram41_run32 : Option (Grid 12) := box29715_12_gram41_run32Rows.map Grid.ofRows
private theorem box29715_12_gram41_run32_eq : (box29715_12_gram41_run0.bind (run row29715Orientation.signs 6 0x843242514321321083b921b9)) = box29715_12_gram41_run32 := by decide +kernel

private theorem box29715_12_gram41_run : box29715_12_gram40_left.bind (run row29715Orientation.signs 38 0x843242514321321083b921b9b365b265b165526361329281b821532163ba52b6b2658174a653a6b271b26352b15261527142b321532163ba52b6b265a253718263425241b321532143213210) = box29715_12_gram41_run32 :=
  run_from_eq row29715Orientation.signs 32 6 0x843242514321321083b921b9b365b265b165526361329281b821532163ba52b6b2658174a653a6b271b26352b15261527142b321532163ba52b6b265a253718263425241b321532143213210 box29715_12_gram41_run0_eq (box29715_12_gram41_run32_eq)

def box29715_12_gram41 : Tree 12 := .close 38 0x843242514321321083b921b9b365b265b165526361329281b821532163ba52b6b2658174a653a6b271b26352b15261527142b321532163ba52b6b265a253718263425241b321532143213210
private theorem box29715_12_gram41_checked : box29715_12_gram41.checkToFrom row29715Orientation.signs (fun _ => false) box29715_12_gram40_left = true :=
  Tree.checkToFrom_close_eq box29715_12_gram41_run (by decide +kernel)

private def box29715_12_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_12_gram40_right.bind (run row29715Orientation.signs 32 0x86939683867283727642873276326451632163ba83b973a56185b8657584857475a3a6728672b3527642763285326132b321532163ba73a5b265768452638632b3215321a64063ba52b6b265a253a053a642b32153215021a470a270a64052b6b265a25373827082634280426042524183215321432140213210))).map Grid.toRows)
private def box29715_12_gram42_run0 : Option (Grid 12) := box29715_12_gram42_run0Rows.map Grid.ofRows
private theorem box29715_12_gram42_run0_eq : (box29715_12_gram40_right.bind (run row29715Orientation.signs 32 0x86939683867283727642873276326451632163ba83b973a56185b8657584857475a3a6728672b3527642763285326132b321532163ba73a5b265768452638632b3215321a64063ba52b6b265a253a053a642b32153215021a470a270a64052b6b265a25373827082634280426042524183215321432140213210)) = box29715_12_gram42_run0 := by decide +kernel

private def box29715_12_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_12_gram42_run0.bind (run row29715Orientation.signs 29 0x86939683867283727642873276326451632163ba83b973a56185b8657584857475a3a6728672b3527642763285326132b321532163ba73a5b265))).map Grid.toRows)
private def box29715_12_gram42_run32 : Option (Grid 12) := box29715_12_gram42_run32Rows.map Grid.ofRows
private theorem box29715_12_gram42_run32_eq : (box29715_12_gram42_run0.bind (run row29715Orientation.signs 29 0x86939683867283727642873276326451632163ba83b973a56185b8657584857475a3a6728672b3527642763285326132b321532163ba73a5b265)) = box29715_12_gram42_run32 := by decide +kernel

private theorem box29715_12_gram42_run : box29715_12_gram40_right.bind (run row29715Orientation.signs 61 0x86939683867283727642873276326451632163ba83b973a56185b8657584857475a3a6728672b3527642763285326132b321532163ba73a5b265768452638632b3215321a64063ba52b6b265a253a053a642b32153215021a470a270a64052b6b265a25373827082634280426042524183215321432140213210) = box29715_12_gram42_run32 :=
  run_from_eq row29715Orientation.signs 32 29 0x86939683867283727642873276326451632163ba83b973a56185b8657584857475a3a6728672b3527642763285326132b321532163ba73a5b265768452638632b3215321a64063ba52b6b265a253a053a642b32153215021a470a270a64052b6b265a25373827082634280426042524183215321432140213210 box29715_12_gram42_run0_eq (box29715_12_gram42_run32_eq)

def box29715_12_gram42 : Tree 12 := .close 61 0x86939683867283727642873276326451632163ba83b973a56185b8657584857475a3a6728672b3527642763285326132b321532163ba73a5b265768452638632b3215321a64063ba52b6b265a253a053a642b32153215021a470a270a64052b6b265a25373827082634280426042524183215321432140213210
private theorem box29715_12_gram42_checked : box29715_12_gram42.checkToFrom row29715Orientation.signs (fun _ => false) box29715_12_gram40_right = true :=
  Tree.checkToFrom_close_eq box29715_12_gram42_run (by decide +kernel)

def box29715_12_gram40 : Tree 12 := .split 15 0x52b6b26552b6b265a64052b6b265a47052b6b26570828742804260425241 1 2 (75629228445363) box29715_12_gram41 box29715_12_gram42
private theorem box29715_12_gram40_checked : box29715_12_gram40.checkToFrom row29715Orientation.signs (fun _ => false) box29715_12_gram34_right = true :=
  Tree.checkToFrom_split_eq box29715_12_gram40_run box29715_12_gram40_left_eq box29715_12_gram40_right_eq box29715_12_gram41_checked box29715_12_gram42_checked

def box29715_12_gram34 : Tree 12 := .split 3 0x803263203210 2 4 (-88018399296668) box29715_12_gram35 box29715_12_gram40
private theorem box29715_12_gram34_checked : box29715_12_gram34.checkToFrom row29715Orientation.signs (fun _ => false) box29715_12_gram26_right = true :=
  Tree.checkToFrom_split_eq box29715_12_gram34_run box29715_12_gram34_left_eq box29715_12_gram34_right_eq box29715_12_gram35_checked box29715_12_gram40_checked

def box29715_12_gram26 : Tree 12 := .split 0 0x0 1 2 (59646916331018) box29715_12_gram27 box29715_12_gram34
private theorem box29715_12_gram26_checked : box29715_12_gram26.checkToFrom row29715Orientation.signs (fun _ => false) box29715_12_gram25_left = true :=
  Tree.checkToFrom_split_eq box29715_12_gram26_run box29715_12_gram26_left_eq box29715_12_gram26_right_eq box29715_12_gram27_checked box29715_12_gram34_checked

private def box29715_12_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_12_gram25_right.bind (run row29715Orientation.signs 2 0x42878742))).map Grid.toRows)
private def box29715_12_gram43_run0 : Option (Grid 12) := box29715_12_gram43_run0Rows.map Grid.ofRows
private theorem box29715_12_gram43_run0_eq : (box29715_12_gram25_right.bind (run row29715Orientation.signs 2 0x42878742)) = box29715_12_gram43_run0 := by decide +kernel

private theorem box29715_12_gram43_run : box29715_12_gram25_right.bind (run row29715Orientation.signs 2 0x42878742) = box29715_12_gram43_run0 :=
  box29715_12_gram43_run0_eq

def box29715_12_gram43 : Tree 12 := .close 2 0x42878742
private theorem box29715_12_gram43_checked : box29715_12_gram43.checkToFrom row29715Orientation.signs (fun _ => false) box29715_12_gram25_right = true :=
  Tree.checkToFrom_close_eq box29715_12_gram43_run (by decide +kernel)

def box29715_12_gram25 : Tree 12 := .split 0 0x0 2 4 (-67906363565221) box29715_12_gram26 box29715_12_gram43
private theorem box29715_12_gram25_checked : box29715_12_gram25.checkToFrom row29715Orientation.signs (fun _ => false) box29715_12_gram24_left = true :=
  Tree.checkToFrom_split_eq box29715_12_gram25_run box29715_12_gram25_left_eq box29715_12_gram25_right_eq box29715_12_gram26_checked box29715_12_gram43_checked

private def box29715_12_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_12_gram24_right.bind (run row29715Orientation.signs 17 0x52b6b2939281b321b293738291329281923183213210213032102130321021303210))).map Grid.toRows)
private def box29715_12_gram44_run0 : Option (Grid 12) := box29715_12_gram44_run0Rows.map Grid.ofRows
private theorem box29715_12_gram44_run0_eq : (box29715_12_gram24_right.bind (run row29715Orientation.signs 17 0x52b6b2939281b321b293738291329281923183213210213032102130321021303210)) = box29715_12_gram44_run0 := by decide +kernel

private theorem box29715_12_gram44_run : box29715_12_gram24_right.bind (run row29715Orientation.signs 17 0x52b6b2939281b321b293738291329281923183213210213032102130321021303210) = box29715_12_gram44_run0 :=
  box29715_12_gram44_run0_eq

private def box29715_12_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_12_gram44_run0 0 0 2 4 (-68278274050723) false).map Grid.toRows)
private def box29715_12_gram44_left : Option (Grid 12) := box29715_12_gram44_leftRows.map Grid.ofRows
private theorem box29715_12_gram44_left_eq : splitChild? row29715Orientation.signs box29715_12_gram44_run0 0 0 2 4 (-68278274050723) false = box29715_12_gram44_left := by decide +kernel

private def box29715_12_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_12_gram44_run0 0 0 2 4 (-68278274050723) true).map Grid.toRows)
private def box29715_12_gram44_right : Option (Grid 12) := box29715_12_gram44_rightRows.map Grid.ofRows
private theorem box29715_12_gram44_right_eq : splitChild? row29715Orientation.signs box29715_12_gram44_run0 0 0 2 4 (-68278274050723) true = box29715_12_gram44_right := by decide +kernel

private def box29715_12_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_12_gram44_left.bind (run row29715Orientation.signs 8 0x5174715475a37132532173a552415321))).map Grid.toRows)
private def box29715_12_gram45_run0 : Option (Grid 12) := box29715_12_gram45_run0Rows.map Grid.ofRows
private theorem box29715_12_gram45_run0_eq : (box29715_12_gram44_left.bind (run row29715Orientation.signs 8 0x5174715475a37132532173a552415321)) = box29715_12_gram45_run0 := by decide +kernel

private theorem box29715_12_gram45_run : box29715_12_gram44_left.bind (run row29715Orientation.signs 8 0x5174715475a37132532173a552415321) = box29715_12_gram45_run0 :=
  box29715_12_gram45_run0_eq

def box29715_12_gram45 : Tree 12 := .close 8 0x5174715475a37132532173a552415321
private theorem box29715_12_gram45_checked : box29715_12_gram45.checkToFrom row29715Orientation.signs (fun _ => false) box29715_12_gram44_left = true :=
  Tree.checkToFrom_close_eq box29715_12_gram45_run (by decide +kernel)

private def box29715_12_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_12_gram44_right.bind (run row29715Orientation.signs 2 0x42878742))).map Grid.toRows)
private def box29715_12_gram46_run0 : Option (Grid 12) := box29715_12_gram46_run0Rows.map Grid.ofRows
private theorem box29715_12_gram46_run0_eq : (box29715_12_gram44_right.bind (run row29715Orientation.signs 2 0x42878742)) = box29715_12_gram46_run0 := by decide +kernel

private theorem box29715_12_gram46_run : box29715_12_gram44_right.bind (run row29715Orientation.signs 2 0x42878742) = box29715_12_gram46_run0 :=
  box29715_12_gram46_run0_eq

def box29715_12_gram46 : Tree 12 := .close 2 0x42878742
private theorem box29715_12_gram46_checked : box29715_12_gram46.checkToFrom row29715Orientation.signs (fun _ => false) box29715_12_gram44_right = true :=
  Tree.checkToFrom_close_eq box29715_12_gram46_run (by decide +kernel)

def box29715_12_gram44 : Tree 12 := .split 17 0x52b6b2939281b321b293738291329281923183213210213032102130321021303210 2 4 (-68278274050723) box29715_12_gram45 box29715_12_gram46
private theorem box29715_12_gram44_checked : box29715_12_gram44.checkToFrom row29715Orientation.signs (fun _ => false) box29715_12_gram24_right = true :=
  Tree.checkToFrom_split_eq box29715_12_gram44_run box29715_12_gram44_left_eq box29715_12_gram44_right_eq box29715_12_gram45_checked box29715_12_gram46_checked

def box29715_12_gram24 : Tree 12 := .split 1 0x8742 1 2 (91611540559708) box29715_12_gram25 box29715_12_gram44
theorem box29715_12_gram24_checked : box29715_12_gram24.checkToFrom row29715Orientation.signs (fun _ => false) box29715_12_gram0_right = true :=
  Tree.checkToFrom_split_eq box29715_12_gram24_run box29715_12_gram24_left_eq box29715_12_gram24_right_eq box29715_12_gram25_checked box29715_12_gram44_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
