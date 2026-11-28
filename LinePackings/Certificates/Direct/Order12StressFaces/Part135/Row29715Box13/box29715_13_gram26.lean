module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29715Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29715Box13.Bounds

/-! # Gram checks for row 29715 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box29715_13_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_13_gram0_right.bind (run row29715Orientation.signs 1 0x8742))).map Grid.toRows)
private def box29715_13_gram26_run0 : Option (Grid 12) := box29715_13_gram26_run0Rows.map Grid.ofRows
private theorem box29715_13_gram26_run0_eq : (box29715_13_gram0_right.bind (run row29715Orientation.signs 1 0x8742)) = box29715_13_gram26_run0 := by decide +kernel

private theorem box29715_13_gram26_run : box29715_13_gram0_right.bind (run row29715Orientation.signs 1 0x8742) = box29715_13_gram26_run0 :=
  box29715_13_gram26_run0_eq

private def box29715_13_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_13_gram26_run0 0 0 1 2 (92434832834617) false).map Grid.toRows)
private def box29715_13_gram26_left : Option (Grid 12) := box29715_13_gram26_leftRows.map Grid.ofRows
private theorem box29715_13_gram26_left_eq : splitChild? row29715Orientation.signs box29715_13_gram26_run0 0 0 1 2 (92434832834617) false = box29715_13_gram26_left := by decide +kernel

private def box29715_13_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_13_gram26_run0 0 0 1 2 (92434832834617) true).map Grid.toRows)
private def box29715_13_gram26_right : Option (Grid 12) := box29715_13_gram26_rightRows.map Grid.ofRows
private theorem box29715_13_gram26_right_eq : splitChild? row29715Orientation.signs box29715_13_gram26_run0 0 0 1 2 (92434832834617) true = box29715_13_gram26_right := by decide +kernel

private theorem box29715_13_gram27_run : box29715_13_gram26_left.bind (run row29715Orientation.signs 0 0x0) = box29715_13_gram26_left :=
  run_from_zero row29715Orientation.signs 0 box29715_13_gram26_left

private def box29715_13_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_13_gram26_left 0 0 2 4 (-68356801924058) false).map Grid.toRows)
private def box29715_13_gram27_left : Option (Grid 12) := box29715_13_gram27_leftRows.map Grid.ofRows
private theorem box29715_13_gram27_left_eq : splitChild? row29715Orientation.signs box29715_13_gram26_left 0 0 2 4 (-68356801924058) false = box29715_13_gram27_left := by decide +kernel

private def box29715_13_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_13_gram26_left 0 0 2 4 (-68356801924058) true).map Grid.toRows)
private def box29715_13_gram27_right : Option (Grid 12) := box29715_13_gram27_rightRows.map Grid.ofRows
private theorem box29715_13_gram27_right_eq : splitChild? row29715Orientation.signs box29715_13_gram26_left 0 0 2 4 (-68356801924058) true = box29715_13_gram27_right := by decide +kernel

private theorem box29715_13_gram28_run : box29715_13_gram27_left.bind (run row29715Orientation.signs 0 0x0) = box29715_13_gram27_left :=
  run_from_zero row29715Orientation.signs 0 box29715_13_gram27_left

private def box29715_13_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_13_gram27_left 0 0 1 2 (60606597546663) false).map Grid.toRows)
private def box29715_13_gram28_left : Option (Grid 12) := box29715_13_gram28_leftRows.map Grid.ofRows
private theorem box29715_13_gram28_left_eq : splitChild? row29715Orientation.signs box29715_13_gram27_left 0 0 1 2 (60606597546663) false = box29715_13_gram28_left := by decide +kernel

private def box29715_13_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_13_gram27_left 0 0 1 2 (60606597546663) true).map Grid.toRows)
private def box29715_13_gram28_right : Option (Grid 12) := box29715_13_gram28_rightRows.map Grid.ofRows
private theorem box29715_13_gram28_right_eq : splitChild? row29715Orientation.signs box29715_13_gram27_left 0 0 1 2 (60606597546663) true = box29715_13_gram28_right := by decide +kernel

private def box29715_13_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_13_gram28_left.bind (run row29715Orientation.signs 5 0x52b6b265718252413210))).map Grid.toRows)
private def box29715_13_gram29_run0 : Option (Grid 12) := box29715_13_gram29_run0Rows.map Grid.ofRows
private theorem box29715_13_gram29_run0_eq : (box29715_13_gram28_left.bind (run row29715Orientation.signs 5 0x52b6b265718252413210)) = box29715_13_gram29_run0 := by decide +kernel

private theorem box29715_13_gram29_run : box29715_13_gram28_left.bind (run row29715Orientation.signs 5 0x52b6b265718252413210) = box29715_13_gram29_run0 :=
  box29715_13_gram29_run0_eq

private def box29715_13_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_13_gram29_run0 0 0 2 4 (-88146021756732) false).map Grid.toRows)
private def box29715_13_gram29_left : Option (Grid 12) := box29715_13_gram29_leftRows.map Grid.ofRows
private theorem box29715_13_gram29_left_eq : splitChild? row29715Orientation.signs box29715_13_gram29_run0 0 0 2 4 (-88146021756732) false = box29715_13_gram29_left := by decide +kernel

private def box29715_13_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_13_gram29_run0 0 0 2 4 (-88146021756732) true).map Grid.toRows)
private def box29715_13_gram29_right : Option (Grid 12) := box29715_13_gram29_rightRows.map Grid.ofRows
private theorem box29715_13_gram29_right_eq : splitChild? row29715Orientation.signs box29715_13_gram29_run0 0 0 2 4 (-88146021756732) true = box29715_13_gram29_right := by decide +kernel

private def box29715_13_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_13_gram29_left.bind (run row29715Orientation.signs 1 0x8742))).map Grid.toRows)
private def box29715_13_gram30_run0 : Option (Grid 12) := box29715_13_gram30_run0Rows.map Grid.ofRows
private theorem box29715_13_gram30_run0_eq : (box29715_13_gram29_left.bind (run row29715Orientation.signs 1 0x8742)) = box29715_13_gram30_run0 := by decide +kernel

private theorem box29715_13_gram30_run : box29715_13_gram29_left.bind (run row29715Orientation.signs 1 0x8742) = box29715_13_gram30_run0 :=
  box29715_13_gram30_run0_eq

private def box29715_13_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_13_gram30_run0 0 0 1 2 (44692479902686) false).map Grid.toRows)
private def box29715_13_gram30_left : Option (Grid 12) := box29715_13_gram30_leftRows.map Grid.ofRows
private theorem box29715_13_gram30_left_eq : splitChild? row29715Orientation.signs box29715_13_gram30_run0 0 0 1 2 (44692479902686) false = box29715_13_gram30_left := by decide +kernel

private def box29715_13_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_13_gram30_run0 0 0 1 2 (44692479902686) true).map Grid.toRows)
private def box29715_13_gram30_right : Option (Grid 12) := box29715_13_gram30_rightRows.map Grid.ofRows
private theorem box29715_13_gram30_right_eq : splitChild? row29715Orientation.signs box29715_13_gram30_run0 0 0 1 2 (44692479902686) true = box29715_13_gram30_right := by decide +kernel

private def box29715_13_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_13_gram30_left.bind (run row29715Orientation.signs 32 0xb562b291928152b6b165817471b261926152913292b1b2919281913292b19281328183b9b265817471b2b821b32152b6b265817471b252b6b265714252413210))).map Grid.toRows)
private def box29715_13_gram31_run0 : Option (Grid 12) := box29715_13_gram31_run0Rows.map Grid.ofRows
private theorem box29715_13_gram31_run0_eq : (box29715_13_gram30_left.bind (run row29715Orientation.signs 32 0xb562b291928152b6b165817471b261926152913292b1b2919281913292b19281328183b9b265817471b2b821b32152b6b265817471b252b6b265714252413210)) = box29715_13_gram31_run0 := by decide +kernel

private theorem box29715_13_gram31_run : box29715_13_gram30_left.bind (run row29715Orientation.signs 32 0xb562b291928152b6b165817471b261926152913292b1b2919281913292b19281328183b9b265817471b2b821b32152b6b265817471b252b6b265714252413210) = box29715_13_gram31_run0 :=
  box29715_13_gram31_run0_eq

def box29715_13_gram31 : Tree 12 := .close 32 0xb562b291928152b6b165817471b261926152913292b1b2919281913292b19281328183b9b265817471b2b821b32152b6b265817471b252b6b265714252413210
private theorem box29715_13_gram31_checked : box29715_13_gram31.checkToFrom row29715Orientation.signs (fun _ => false) box29715_13_gram30_left = true :=
  Tree.checkToFrom_close_eq box29715_13_gram31_run (by decide +kernel)

private def box29715_13_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_13_gram30_right.bind (run row29715Orientation.signs 3 0xb26552413210))).map Grid.toRows)
private def box29715_13_gram32_run0 : Option (Grid 12) := box29715_13_gram32_run0Rows.map Grid.ofRows
private theorem box29715_13_gram32_run0_eq : (box29715_13_gram30_right.bind (run row29715Orientation.signs 3 0xb26552413210)) = box29715_13_gram32_run0 := by decide +kernel

private theorem box29715_13_gram32_run : box29715_13_gram30_right.bind (run row29715Orientation.signs 3 0xb26552413210) = box29715_13_gram32_run0 :=
  box29715_13_gram32_run0_eq

private def box29715_13_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_13_gram32_run0 0 0 2 4 (-98040631673069) false).map Grid.toRows)
private def box29715_13_gram32_left : Option (Grid 12) := box29715_13_gram32_leftRows.map Grid.ofRows
private theorem box29715_13_gram32_left_eq : splitChild? row29715Orientation.signs box29715_13_gram32_run0 0 0 2 4 (-98040631673069) false = box29715_13_gram32_left := by decide +kernel

private def box29715_13_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_13_gram32_run0 0 0 2 4 (-98040631673069) true).map Grid.toRows)
private def box29715_13_gram32_right : Option (Grid 12) := box29715_13_gram32_rightRows.map Grid.ofRows
private theorem box29715_13_gram32_right_eq : splitChild? row29715Orientation.signs box29715_13_gram32_run0 0 0 2 4 (-98040631673069) true = box29715_13_gram32_right := by decide +kernel

private def box29715_13_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_13_gram32_left.bind (run row29715Orientation.signs 17 0xb251b19852b681747182b152913292b1b2919281b821b2658174b152874271425241))).map Grid.toRows)
private def box29715_13_gram33_run0 : Option (Grid 12) := box29715_13_gram33_run0Rows.map Grid.ofRows
private theorem box29715_13_gram33_run0_eq : (box29715_13_gram32_left.bind (run row29715Orientation.signs 17 0xb251b19852b681747182b152913292b1b2919281b821b2658174b152874271425241)) = box29715_13_gram33_run0 := by decide +kernel

private theorem box29715_13_gram33_run : box29715_13_gram32_left.bind (run row29715Orientation.signs 17 0xb251b19852b681747182b152913292b1b2919281b821b2658174b152874271425241) = box29715_13_gram33_run0 :=
  box29715_13_gram33_run0_eq

def box29715_13_gram33 : Tree 12 := .close 17 0xb251b19852b681747182b152913292b1b2919281b821b2658174b152874271425241
private theorem box29715_13_gram33_checked : box29715_13_gram33.checkToFrom row29715Orientation.signs (fun _ => false) box29715_13_gram32_left = true :=
  Tree.checkToFrom_close_eq box29715_13_gram33_run (by decide +kernel)

private def box29715_13_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_13_gram32_right.bind (run row29715Orientation.signs 15 0x216552b3b293b3926192913292b19281b3215321b2658174874271425241))).map Grid.toRows)
private def box29715_13_gram34_run0 : Option (Grid 12) := box29715_13_gram34_run0Rows.map Grid.ofRows
private theorem box29715_13_gram34_run0_eq : (box29715_13_gram32_right.bind (run row29715Orientation.signs 15 0x216552b3b293b3926192913292b19281b3215321b2658174874271425241)) = box29715_13_gram34_run0 := by decide +kernel

private theorem box29715_13_gram34_run : box29715_13_gram32_right.bind (run row29715Orientation.signs 15 0x216552b3b293b3926192913292b19281b3215321b2658174874271425241) = box29715_13_gram34_run0 :=
  box29715_13_gram34_run0_eq

def box29715_13_gram34 : Tree 12 := .close 15 0x216552b3b293b3926192913292b19281b3215321b2658174874271425241
private theorem box29715_13_gram34_checked : box29715_13_gram34.checkToFrom row29715Orientation.signs (fun _ => false) box29715_13_gram32_right = true :=
  Tree.checkToFrom_close_eq box29715_13_gram34_run (by decide +kernel)

def box29715_13_gram32 : Tree 12 := .split 3 0xb26552413210 2 4 (-98040631673069) box29715_13_gram33 box29715_13_gram34
private theorem box29715_13_gram32_checked : box29715_13_gram32.checkToFrom row29715Orientation.signs (fun _ => false) box29715_13_gram30_right = true :=
  Tree.checkToFrom_split_eq box29715_13_gram32_run box29715_13_gram32_left_eq box29715_13_gram32_right_eq box29715_13_gram33_checked box29715_13_gram34_checked

def box29715_13_gram30 : Tree 12 := .split 1 0x8742 1 2 (44692479902686) box29715_13_gram31 box29715_13_gram32
private theorem box29715_13_gram30_checked : box29715_13_gram30.checkToFrom row29715Orientation.signs (fun _ => false) box29715_13_gram29_left = true :=
  Tree.checkToFrom_split_eq box29715_13_gram30_run box29715_13_gram30_left_eq box29715_13_gram30_right_eq box29715_13_gram31_checked box29715_13_gram32_checked

private def box29715_13_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_13_gram29_right.bind (run row29715Orientation.signs 32 0x8396948664b591648672b4727642614296816381328163ba8396948664b5b265817471b28672b472764296816381b421b32163ba52b6839661429681a6406340324063ba83b9a4b664b5b265817471b28672b472764261426042b821b4219421b3214321a640a4b652b664b5b265b472604292814371b42152b664b5b26576848174a6b271b2b47252b664b5b26561527142b42152b6a275b265718287425241))).map Grid.toRows)
private def box29715_13_gram35_run0 : Option (Grid 12) := box29715_13_gram35_run0Rows.map Grid.ofRows
private theorem box29715_13_gram35_run0_eq : (box29715_13_gram29_right.bind (run row29715Orientation.signs 32 0x8396948664b591648672b4727642614296816381328163ba8396948664b5b265817471b28672b472764296816381b421b32163ba52b6839661429681a6406340324063ba83b9a4b664b5b265817471b28672b472764261426042b821b4219421b3214321a640a4b652b664b5b265b472604292814371b42152b664b5b26576848174a6b271b2b47252b664b5b26561527142b42152b6a275b265718287425241)) = box29715_13_gram35_run0 := by decide +kernel

private def box29715_13_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_13_gram35_run0.bind (run row29715Orientation.signs 32 0x8396948664b591648672b4727642614296816381328163ba8396948664b5b265817471b28672b472764296816381b421b32163ba52b6839661429681a6406340324063ba83b9a4b664b5b265817471b28672b472764261426042b821b4219421))).map Grid.toRows)
private def box29715_13_gram35_run32 : Option (Grid 12) := box29715_13_gram35_run32Rows.map Grid.ofRows
private theorem box29715_13_gram35_run32_eq : (box29715_13_gram35_run0.bind (run row29715Orientation.signs 32 0x8396948664b591648672b4727642614296816381328163ba8396948664b5b265817471b28672b472764296816381b421b32163ba52b6839661429681a6406340324063ba83b9a4b664b5b265817471b28672b472764261426042b821b4219421)) = box29715_13_gram35_run32 := by decide +kernel

private def box29715_13_gram35_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_13_gram35_run32.bind (run row29715Orientation.signs 16 0x8396948664b591648672b4727642614296816381328163ba8396948664b5b265))).map Grid.toRows)
private def box29715_13_gram35_run64 : Option (Grid 12) := box29715_13_gram35_run64Rows.map Grid.ofRows
private theorem box29715_13_gram35_run64_eq : (box29715_13_gram35_run32.bind (run row29715Orientation.signs 16 0x8396948664b591648672b4727642614296816381328163ba8396948664b5b265)) = box29715_13_gram35_run64 := by decide +kernel

private theorem box29715_13_gram35_run : box29715_13_gram29_right.bind (run row29715Orientation.signs 80 0x8396948664b591648672b4727642614296816381328163ba8396948664b5b265817471b28672b472764296816381b421b32163ba52b6839661429681a6406340324063ba83b9a4b664b5b265817471b28672b472764261426042b821b4219421b3214321a640a4b652b664b5b265b472604292814371b42152b664b5b26576848174a6b271b2b47252b664b5b26561527142b42152b6a275b265718287425241) = box29715_13_gram35_run64 :=
  run_from_eq row29715Orientation.signs 32 48 0x8396948664b591648672b4727642614296816381328163ba8396948664b5b265817471b28672b472764296816381b421b32163ba52b6839661429681a6406340324063ba83b9a4b664b5b265817471b28672b472764261426042b821b4219421b3214321a640a4b652b664b5b265b472604292814371b42152b664b5b26576848174a6b271b2b47252b664b5b26561527142b42152b6a275b265718287425241 box29715_13_gram35_run0_eq (run_from_eq row29715Orientation.signs 32 16 0x8396948664b591648672b4727642614296816381328163ba8396948664b5b265817471b28672b472764296816381b421b32163ba52b6839661429681a6406340324063ba83b9a4b664b5b265817471b28672b472764261426042b821b4219421 box29715_13_gram35_run32_eq (box29715_13_gram35_run64_eq))

private def box29715_13_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_13_gram35_run64 0 0 1 2 (44692479902686) false).map Grid.toRows)
private def box29715_13_gram35_left : Option (Grid 12) := box29715_13_gram35_leftRows.map Grid.ofRows
private theorem box29715_13_gram35_left_eq : splitChild? row29715Orientation.signs box29715_13_gram35_run64 0 0 1 2 (44692479902686) false = box29715_13_gram35_left := by decide +kernel

private def box29715_13_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_13_gram35_run64 0 0 1 2 (44692479902686) true).map Grid.toRows)
private def box29715_13_gram35_right : Option (Grid 12) := box29715_13_gram35_rightRows.map Grid.ofRows
private theorem box29715_13_gram35_right_eq : splitChild? row29715Orientation.signs box29715_13_gram35_run64 0 0 1 2 (44692479902686) true = box29715_13_gram35_right := by decide +kernel

private def box29715_13_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_13_gram35_left.bind (run row29715Orientation.signs 7 0x9243943292813281926143213210))).map Grid.toRows)
private def box29715_13_gram36_run0 : Option (Grid 12) := box29715_13_gram36_run0Rows.map Grid.ofRows
private theorem box29715_13_gram36_run0_eq : (box29715_13_gram35_left.bind (run row29715Orientation.signs 7 0x9243943292813281926143213210)) = box29715_13_gram36_run0 := by decide +kernel

private theorem box29715_13_gram36_run : box29715_13_gram35_left.bind (run row29715Orientation.signs 7 0x9243943292813281926143213210) = box29715_13_gram36_run0 :=
  box29715_13_gram36_run0_eq

def box29715_13_gram36 : Tree 12 := .close 7 0x9243943292813281926143213210
private theorem box29715_13_gram36_checked : box29715_13_gram36.checkToFrom row29715Orientation.signs (fun _ => false) box29715_13_gram35_left = true :=
  Tree.checkToFrom_close_eq box29715_13_gram36_run (by decide +kernel)

private def box29715_13_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_13_gram35_right.bind (run row29715Orientation.signs 27 0x514353b243b2b392b482b891b2919281328192614251b821532183b9619852b69186b265817471b2b15271425241b821b32143213210))).map Grid.toRows)
private def box29715_13_gram37_run0 : Option (Grid 12) := box29715_13_gram37_run0Rows.map Grid.ofRows
private theorem box29715_13_gram37_run0_eq : (box29715_13_gram35_right.bind (run row29715Orientation.signs 27 0x514353b243b2b392b482b891b2919281328192614251b821532183b9619852b69186b265817471b2b15271425241b821b32143213210)) = box29715_13_gram37_run0 := by decide +kernel

private theorem box29715_13_gram37_run : box29715_13_gram35_right.bind (run row29715Orientation.signs 27 0x514353b243b2b392b482b891b2919281328192614251b821532183b9619852b69186b265817471b2b15271425241b821b32143213210) = box29715_13_gram37_run0 :=
  box29715_13_gram37_run0_eq

def box29715_13_gram37 : Tree 12 := .close 27 0x514353b243b2b392b482b891b2919281328192614251b821532183b9619852b69186b265817471b2b15271425241b821b32143213210
private theorem box29715_13_gram37_checked : box29715_13_gram37.checkToFrom row29715Orientation.signs (fun _ => false) box29715_13_gram35_right = true :=
  Tree.checkToFrom_close_eq box29715_13_gram37_run (by decide +kernel)

def box29715_13_gram35 : Tree 12 := .split 80 0x8396948664b591648672b4727642614296816381328163ba8396948664b5b265817471b28672b472764296816381b421b32163ba52b6839661429681a6406340324063ba83b9a4b664b5b265817471b28672b472764261426042b821b4219421b3214321a640a4b652b664b5b265b472604292814371b42152b664b5b26576848174a6b271b2b47252b664b5b26561527142b42152b6a275b265718287425241 1 2 (44692479902686) box29715_13_gram36 box29715_13_gram37
private theorem box29715_13_gram35_checked : box29715_13_gram35.checkToFrom row29715Orientation.signs (fun _ => false) box29715_13_gram29_right = true :=
  Tree.checkToFrom_split_eq box29715_13_gram35_run box29715_13_gram35_left_eq box29715_13_gram35_right_eq box29715_13_gram36_checked box29715_13_gram37_checked

def box29715_13_gram29 : Tree 12 := .split 5 0x52b6b265718252413210 2 4 (-88146021756732) box29715_13_gram30 box29715_13_gram35
private theorem box29715_13_gram29_checked : box29715_13_gram29.checkToFrom row29715Orientation.signs (fun _ => false) box29715_13_gram28_left = true :=
  Tree.checkToFrom_split_eq box29715_13_gram29_run box29715_13_gram29_left_eq box29715_13_gram29_right_eq box29715_13_gram30_checked box29715_13_gram35_checked

private def box29715_13_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_13_gram28_right.bind (run row29715Orientation.signs 3 0x803263203210))).map Grid.toRows)
private def box29715_13_gram38_run0 : Option (Grid 12) := box29715_13_gram38_run0Rows.map Grid.ofRows
private theorem box29715_13_gram38_run0_eq : (box29715_13_gram28_right.bind (run row29715Orientation.signs 3 0x803263203210)) = box29715_13_gram38_run0 := by decide +kernel

private theorem box29715_13_gram38_run : box29715_13_gram28_right.bind (run row29715Orientation.signs 3 0x803263203210) = box29715_13_gram38_run0 :=
  box29715_13_gram38_run0_eq

private def box29715_13_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_13_gram38_run0 0 0 2 4 (-88146021756732) false).map Grid.toRows)
private def box29715_13_gram38_left : Option (Grid 12) := box29715_13_gram38_leftRows.map Grid.ofRows
private theorem box29715_13_gram38_left_eq : splitChild? row29715Orientation.signs box29715_13_gram38_run0 0 0 2 4 (-88146021756732) false = box29715_13_gram38_left := by decide +kernel

private def box29715_13_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_13_gram38_run0 0 0 2 4 (-88146021756732) true).map Grid.toRows)
private def box29715_13_gram38_right : Option (Grid 12) := box29715_13_gram38_rightRows.map Grid.ofRows
private theorem box29715_13_gram38_right_eq : splitChild? row29715Orientation.signs box29715_13_gram38_run0 0 0 2 4 (-88146021756732) true = box29715_13_gram38_right := by decide +kernel

private def box29715_13_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_13_gram38_left.bind (run row29715Orientation.signs 2 0x87425241))).map Grid.toRows)
private def box29715_13_gram39_run0 : Option (Grid 12) := box29715_13_gram39_run0Rows.map Grid.ofRows
private theorem box29715_13_gram39_run0_eq : (box29715_13_gram38_left.bind (run row29715Orientation.signs 2 0x87425241)) = box29715_13_gram39_run0 := by decide +kernel

private theorem box29715_13_gram39_run : box29715_13_gram38_left.bind (run row29715Orientation.signs 2 0x87425241) = box29715_13_gram39_run0 :=
  box29715_13_gram39_run0_eq

private def box29715_13_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_13_gram39_run0 0 0 1 2 (76520715190640) false).map Grid.toRows)
private def box29715_13_gram39_left : Option (Grid 12) := box29715_13_gram39_leftRows.map Grid.ofRows
private theorem box29715_13_gram39_left_eq : splitChild? row29715Orientation.signs box29715_13_gram39_run0 0 0 1 2 (76520715190640) false = box29715_13_gram39_left := by decide +kernel

private def box29715_13_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_13_gram39_run0 0 0 1 2 (76520715190640) true).map Grid.toRows)
private def box29715_13_gram39_right : Option (Grid 12) := box29715_13_gram39_rightRows.map Grid.ofRows
private theorem box29715_13_gram39_right_eq : splitChild? row29715Orientation.signs box29715_13_gram39_run0 0 0 1 2 (76520715190640) true = box29715_13_gram39_right := by decide +kernel

private def box29715_13_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_13_gram39_left.bind (run row29715Orientation.signs 5 0x53217182524183213210))).map Grid.toRows)
private def box29715_13_gram40_run0 : Option (Grid 12) := box29715_13_gram40_run0Rows.map Grid.ofRows
private theorem box29715_13_gram40_run0_eq : (box29715_13_gram39_left.bind (run row29715Orientation.signs 5 0x53217182524183213210)) = box29715_13_gram40_run0 := by decide +kernel

private theorem box29715_13_gram40_run : box29715_13_gram39_left.bind (run row29715Orientation.signs 5 0x53217182524183213210) = box29715_13_gram40_run0 :=
  box29715_13_gram40_run0_eq

private def box29715_13_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_13_gram40_run0 0 0 2 4 (-98040631673069) false).map Grid.toRows)
private def box29715_13_gram40_left : Option (Grid 12) := box29715_13_gram40_leftRows.map Grid.ofRows
private theorem box29715_13_gram40_left_eq : splitChild? row29715Orientation.signs box29715_13_gram40_run0 0 0 2 4 (-98040631673069) false = box29715_13_gram40_left := by decide +kernel

private def box29715_13_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_13_gram40_run0 0 0 2 4 (-98040631673069) true).map Grid.toRows)
private def box29715_13_gram40_right : Option (Grid 12) := box29715_13_gram40_rightRows.map Grid.ofRows
private theorem box29715_13_gram40_right_eq : splitChild? row29715Orientation.signs box29715_13_gram40_run0 0 0 2 4 (-98040631673069) true = box29715_13_gram40_right := by decide +kernel

private def box29715_13_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_13_gram40_left.bind (run row29715Orientation.signs 6 0x2174715475a3738287427142))).map Grid.toRows)
private def box29715_13_gram41_run0 : Option (Grid 12) := box29715_13_gram41_run0Rows.map Grid.ofRows
private theorem box29715_13_gram41_run0_eq : (box29715_13_gram40_left.bind (run row29715Orientation.signs 6 0x2174715475a3738287427142)) = box29715_13_gram41_run0 := by decide +kernel

private theorem box29715_13_gram41_run : box29715_13_gram40_left.bind (run row29715Orientation.signs 6 0x2174715475a3738287427142) = box29715_13_gram41_run0 :=
  box29715_13_gram41_run0_eq

def box29715_13_gram41 : Tree 12 := .close 6 0x2174715475a3738287427142
private theorem box29715_13_gram41_checked : box29715_13_gram41.checkToFrom row29715Orientation.signs (fun _ => false) box29715_13_gram40_left = true :=
  Tree.checkToFrom_close_eq box29715_13_gram41_run (by decide +kernel)

private def box29715_13_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_13_gram40_right.bind (run row29715Orientation.signs 32 0x21b6b1866185857481742174715475a3b293b39273828672b3527632853292b1b8919281754153218396b2658174715475a35263738263ba83b973a5a6728672635276427541b821b3215321b2657684a2748174a25387426342714252414321))).map Grid.toRows)
private def box29715_13_gram42_run0 : Option (Grid 12) := box29715_13_gram42_run0Rows.map Grid.ofRows
private theorem box29715_13_gram42_run0_eq : (box29715_13_gram40_right.bind (run row29715Orientation.signs 32 0x21b6b1866185857481742174715475a3b293b39273828672b3527632853292b1b8919281754153218396b2658174715475a35263738263ba83b973a5a6728672635276427541b821b3215321b2657684a2748174a25387426342714252414321)) = box29715_13_gram42_run0 := by decide +kernel

private def box29715_13_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_13_gram42_run0.bind (run row29715Orientation.signs 16 0x21b6b1866185857481742174715475a3b293b39273828672b3527632853292b1))).map Grid.toRows)
private def box29715_13_gram42_run32 : Option (Grid 12) := box29715_13_gram42_run32Rows.map Grid.ofRows
private theorem box29715_13_gram42_run32_eq : (box29715_13_gram42_run0.bind (run row29715Orientation.signs 16 0x21b6b1866185857481742174715475a3b293b39273828672b3527632853292b1)) = box29715_13_gram42_run32 := by decide +kernel

private theorem box29715_13_gram42_run : box29715_13_gram40_right.bind (run row29715Orientation.signs 48 0x21b6b1866185857481742174715475a3b293b39273828672b3527632853292b1b8919281754153218396b2658174715475a35263738263ba83b973a5a6728672635276427541b821b3215321b2657684a2748174a25387426342714252414321) = box29715_13_gram42_run32 :=
  run_from_eq row29715Orientation.signs 32 16 0x21b6b1866185857481742174715475a3b293b39273828672b3527632853292b1b8919281754153218396b2658174715475a35263738263ba83b973a5a6728672635276427541b821b3215321b2657684a2748174a25387426342714252414321 box29715_13_gram42_run0_eq (box29715_13_gram42_run32_eq)

def box29715_13_gram42 : Tree 12 := .close 48 0x21b6b1866185857481742174715475a3b293b39273828672b3527632853292b1b8919281754153218396b2658174715475a35263738263ba83b973a5a6728672635276427541b821b3215321b2657684a2748174a25387426342714252414321
private theorem box29715_13_gram42_checked : box29715_13_gram42.checkToFrom row29715Orientation.signs (fun _ => false) box29715_13_gram40_right = true :=
  Tree.checkToFrom_close_eq box29715_13_gram42_run (by decide +kernel)

def box29715_13_gram40 : Tree 12 := .split 5 0x53217182524183213210 2 4 (-98040631673069) box29715_13_gram41 box29715_13_gram42
private theorem box29715_13_gram40_checked : box29715_13_gram40.checkToFrom row29715Orientation.signs (fun _ => false) box29715_13_gram39_left = true :=
  Tree.checkToFrom_split_eq box29715_13_gram40_run box29715_13_gram40_left_eq box29715_13_gram40_right_eq box29715_13_gram41_checked box29715_13_gram42_checked

private def box29715_13_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_13_gram39_right.bind (run row29715Orientation.signs 22 0x53105374507475435043708243728042403173a575a343725321502173a57382438252418321532143213210))).map Grid.toRows)
private def box29715_13_gram43_run0 : Option (Grid 12) := box29715_13_gram43_run0Rows.map Grid.ofRows
private theorem box29715_13_gram43_run0_eq : (box29715_13_gram39_right.bind (run row29715Orientation.signs 22 0x53105374507475435043708243728042403173a575a343725321502173a57382438252418321532143213210)) = box29715_13_gram43_run0 := by decide +kernel

private theorem box29715_13_gram43_run : box29715_13_gram39_right.bind (run row29715Orientation.signs 22 0x53105374507475435043708243728042403173a575a343725321502173a57382438252418321532143213210) = box29715_13_gram43_run0 :=
  box29715_13_gram43_run0_eq

def box29715_13_gram43 : Tree 12 := .close 22 0x53105374507475435043708243728042403173a575a343725321502173a57382438252418321532143213210
private theorem box29715_13_gram43_checked : box29715_13_gram43.checkToFrom row29715Orientation.signs (fun _ => false) box29715_13_gram39_right = true :=
  Tree.checkToFrom_close_eq box29715_13_gram43_run (by decide +kernel)

def box29715_13_gram39 : Tree 12 := .split 2 0x87425241 1 2 (76520715190640) box29715_13_gram40 box29715_13_gram43
private theorem box29715_13_gram39_checked : box29715_13_gram39.checkToFrom row29715Orientation.signs (fun _ => false) box29715_13_gram38_left = true :=
  Tree.checkToFrom_split_eq box29715_13_gram39_run box29715_13_gram39_left_eq box29715_13_gram39_right_eq box29715_13_gram40_checked box29715_13_gram43_checked

private def box29715_13_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_13_gram38_right.bind (run row29715Orientation.signs 15 0x52b6b26552b6b265a64052b6b265a47052b6b26570828742804260425241))).map Grid.toRows)
private def box29715_13_gram44_run0 : Option (Grid 12) := box29715_13_gram44_run0Rows.map Grid.ofRows
private theorem box29715_13_gram44_run0_eq : (box29715_13_gram38_right.bind (run row29715Orientation.signs 15 0x52b6b26552b6b265a64052b6b265a47052b6b26570828742804260425241)) = box29715_13_gram44_run0 := by decide +kernel

private theorem box29715_13_gram44_run : box29715_13_gram38_right.bind (run row29715Orientation.signs 15 0x52b6b26552b6b265a64052b6b265a47052b6b26570828742804260425241) = box29715_13_gram44_run0 :=
  box29715_13_gram44_run0_eq

private def box29715_13_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_13_gram44_run0 0 0 1 2 (76520715190640) false).map Grid.toRows)
private def box29715_13_gram44_left : Option (Grid 12) := box29715_13_gram44_leftRows.map Grid.ofRows
private theorem box29715_13_gram44_left_eq : splitChild? row29715Orientation.signs box29715_13_gram44_run0 0 0 1 2 (76520715190640) false = box29715_13_gram44_left := by decide +kernel

private def box29715_13_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_13_gram44_run0 0 0 1 2 (76520715190640) true).map Grid.toRows)
private def box29715_13_gram44_right : Option (Grid 12) := box29715_13_gram44_rightRows.map Grid.ofRows
private theorem box29715_13_gram44_right_eq : splitChild? row29715Orientation.signs box29715_13_gram44_run0 0 0 1 2 (76520715190640) true = box29715_13_gram44_right := by decide +kernel

private def box29715_13_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_13_gram44_left.bind (run row29715Orientation.signs 32 0x85b38563b853854343b2b392b4828672b3526352764283427632853292b1b89192814251b821532163ba83b964b573a5b365b265b1658174526371b2b392a6726352b15261527642613292b192817541b821b4215321b470764063ba52b664b5a2b5b365b2658174a653a25371b26352b152b421b3215321b021b47063ba52b6b265a643635271424051b3215321b0215021a47063ba52b6b265b065718270826342804260425241b3214321502140213210))).map Grid.toRows)
private def box29715_13_gram45_run0 : Option (Grid 12) := box29715_13_gram45_run0Rows.map Grid.ofRows
private theorem box29715_13_gram45_run0_eq : (box29715_13_gram44_left.bind (run row29715Orientation.signs 32 0x85b38563b853854343b2b392b4828672b3526352764283427632853292b1b89192814251b821532163ba83b964b573a5b365b265b1658174526371b2b392a6726352b15261527642613292b192817541b821b4215321b470764063ba52b664b5a2b5b365b2658174a653a25371b26352b152b421b3215321b021b47063ba52b6b265a643635271424051b3215321b0215021a47063ba52b6b265b065718270826342804260425241b3214321502140213210)) = box29715_13_gram45_run0 := by decide +kernel

private def box29715_13_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_13_gram45_run0.bind (run row29715Orientation.signs 32 0x85b38563b853854343b2b392b4828672b3526352764283427632853292b1b89192814251b821532163ba83b964b573a5b365b265b1658174526371b2b392a6726352b15261527642613292b192817541b821b4215321b470764063ba52b664b5a2b5b365b2658174a653a25371b26352b152))).map Grid.toRows)
private def box29715_13_gram45_run32 : Option (Grid 12) := box29715_13_gram45_run32Rows.map Grid.ofRows
private theorem box29715_13_gram45_run32_eq : (box29715_13_gram45_run0.bind (run row29715Orientation.signs 32 0x85b38563b853854343b2b392b4828672b3526352764283427632853292b1b89192814251b821532163ba83b964b573a5b365b265b1658174526371b2b392a6726352b15261527642613292b192817541b821b4215321b470764063ba52b664b5a2b5b365b2658174a653a25371b26352b152)) = box29715_13_gram45_run32 := by decide +kernel

private def box29715_13_gram45_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_13_gram45_run32.bind (run row29715Orientation.signs 25 0x85b38563b853854343b2b392b4828672b3526352764283427632853292b1b89192814251b821532163ba83b964b573a5b365))).map Grid.toRows)
private def box29715_13_gram45_run64 : Option (Grid 12) := box29715_13_gram45_run64Rows.map Grid.ofRows
private theorem box29715_13_gram45_run64_eq : (box29715_13_gram45_run32.bind (run row29715Orientation.signs 25 0x85b38563b853854343b2b392b4828672b3526352764283427632853292b1b89192814251b821532163ba83b964b573a5b365)) = box29715_13_gram45_run64 := by decide +kernel

private theorem box29715_13_gram45_run : box29715_13_gram44_left.bind (run row29715Orientation.signs 89 0x85b38563b853854343b2b392b4828672b3526352764283427632853292b1b89192814251b821532163ba83b964b573a5b365b265b1658174526371b2b392a6726352b15261527642613292b192817541b821b4215321b470764063ba52b664b5a2b5b365b2658174a653a25371b26352b152b421b3215321b021b47063ba52b6b265a643635271424051b3215321b0215021a47063ba52b6b265b065718270826342804260425241b3214321502140213210) = box29715_13_gram45_run64 :=
  run_from_eq row29715Orientation.signs 32 57 0x85b38563b853854343b2b392b4828672b3526352764283427632853292b1b89192814251b821532163ba83b964b573a5b365b265b1658174526371b2b392a6726352b15261527642613292b192817541b821b4215321b470764063ba52b664b5a2b5b365b2658174a653a25371b26352b152b421b3215321b021b47063ba52b6b265a643635271424051b3215321b0215021a47063ba52b6b265b065718270826342804260425241b3214321502140213210 box29715_13_gram45_run0_eq (run_from_eq row29715Orientation.signs 32 25 0x85b38563b853854343b2b392b4828672b3526352764283427632853292b1b89192814251b821532163ba83b964b573a5b365b265b1658174526371b2b392a6726352b15261527642613292b192817541b821b4215321b470764063ba52b664b5a2b5b365b2658174a653a25371b26352b152 box29715_13_gram45_run32_eq (box29715_13_gram45_run64_eq))

def box29715_13_gram45 : Tree 12 := .close 89 0x85b38563b853854343b2b392b4828672b3526352764283427632853292b1b89192814251b821532163ba83b964b573a5b365b265b1658174526371b2b392a6726352b15261527642613292b192817541b821b4215321b470764063ba52b664b5a2b5b365b2658174a653a25371b26352b152b421b3215321b021b47063ba52b6b265a643635271424051b3215321b0215021a47063ba52b6b265b065718270826342804260425241b3214321502140213210
private theorem box29715_13_gram45_checked : box29715_13_gram45.checkToFrom row29715Orientation.signs (fun _ => false) box29715_13_gram44_left = true :=
  Tree.checkToFrom_close_eq box29715_13_gram45_run (by decide +kernel)

private def box29715_13_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_13_gram44_right.bind (run row29715Orientation.signs 32 0x715475a371b27132532173a5b265758452638532532163ba5263a672b3527642532163ba7684a2745263a653a453a253b35263528632b321532163bab2655263a653b3526352b321532163bab2655263a65363bab3215321a64052b6b265a47052b6b2657382708263428042604252418321432140213210))).map Grid.toRows)
private def box29715_13_gram46_run0 : Option (Grid 12) := box29715_13_gram46_run0Rows.map Grid.ofRows
private theorem box29715_13_gram46_run0_eq : (box29715_13_gram44_right.bind (run row29715Orientation.signs 32 0x715475a371b27132532173a5b265758452638532532163ba5263a672b3527642532163ba7684a2745263a653a453a253b35263528632b321532163bab2655263a653b3526352b321532163bab2655263a65363bab3215321a64052b6b265a47052b6b2657382708263428042604252418321432140213210)) = box29715_13_gram46_run0 := by decide +kernel

private def box29715_13_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_13_gram46_run0.bind (run row29715Orientation.signs 28 0x715475a371b27132532173a5b265758452638532532163ba5263a672b3527642532163ba7684a2745263a653a453a253b35263528632b321))).map Grid.toRows)
private def box29715_13_gram46_run32 : Option (Grid 12) := box29715_13_gram46_run32Rows.map Grid.ofRows
private theorem box29715_13_gram46_run32_eq : (box29715_13_gram46_run0.bind (run row29715Orientation.signs 28 0x715475a371b27132532173a5b265758452638532532163ba5263a672b3527642532163ba7684a2745263a653a453a253b35263528632b321)) = box29715_13_gram46_run32 := by decide +kernel

private theorem box29715_13_gram46_run : box29715_13_gram44_right.bind (run row29715Orientation.signs 60 0x715475a371b27132532173a5b265758452638532532163ba5263a672b3527642532163ba7684a2745263a653a453a253b35263528632b321532163bab2655263a653b3526352b321532163bab2655263a65363bab3215321a64052b6b265a47052b6b2657382708263428042604252418321432140213210) = box29715_13_gram46_run32 :=
  run_from_eq row29715Orientation.signs 32 28 0x715475a371b27132532173a5b265758452638532532163ba5263a672b3527642532163ba7684a2745263a653a453a253b35263528632b321532163bab2655263a653b3526352b321532163bab2655263a65363bab3215321a64052b6b265a47052b6b2657382708263428042604252418321432140213210 box29715_13_gram46_run0_eq (box29715_13_gram46_run32_eq)

def box29715_13_gram46 : Tree 12 := .close 60 0x715475a371b27132532173a5b265758452638532532163ba5263a672b3527642532163ba7684a2745263a653a453a253b35263528632b321532163bab2655263a653b3526352b321532163bab2655263a65363bab3215321a64052b6b265a47052b6b2657382708263428042604252418321432140213210
private theorem box29715_13_gram46_checked : box29715_13_gram46.checkToFrom row29715Orientation.signs (fun _ => false) box29715_13_gram44_right = true :=
  Tree.checkToFrom_close_eq box29715_13_gram46_run (by decide +kernel)

def box29715_13_gram44 : Tree 12 := .split 15 0x52b6b26552b6b265a64052b6b265a47052b6b26570828742804260425241 1 2 (76520715190640) box29715_13_gram45 box29715_13_gram46
private theorem box29715_13_gram44_checked : box29715_13_gram44.checkToFrom row29715Orientation.signs (fun _ => false) box29715_13_gram38_right = true :=
  Tree.checkToFrom_split_eq box29715_13_gram44_run box29715_13_gram44_left_eq box29715_13_gram44_right_eq box29715_13_gram45_checked box29715_13_gram46_checked

def box29715_13_gram38 : Tree 12 := .split 3 0x803263203210 2 4 (-88146021756732) box29715_13_gram39 box29715_13_gram44
private theorem box29715_13_gram38_checked : box29715_13_gram38.checkToFrom row29715Orientation.signs (fun _ => false) box29715_13_gram28_right = true :=
  Tree.checkToFrom_split_eq box29715_13_gram38_run box29715_13_gram38_left_eq box29715_13_gram38_right_eq box29715_13_gram39_checked box29715_13_gram44_checked

def box29715_13_gram28 : Tree 12 := .split 0 0x0 1 2 (60606597546663) box29715_13_gram29 box29715_13_gram38
private theorem box29715_13_gram28_checked : box29715_13_gram28.checkToFrom row29715Orientation.signs (fun _ => false) box29715_13_gram27_left = true :=
  Tree.checkToFrom_split_eq box29715_13_gram28_run box29715_13_gram28_left_eq box29715_13_gram28_right_eq box29715_13_gram29_checked box29715_13_gram38_checked

private def box29715_13_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_13_gram27_right.bind (run row29715Orientation.signs 2 0x42878742))).map Grid.toRows)
private def box29715_13_gram47_run0 : Option (Grid 12) := box29715_13_gram47_run0Rows.map Grid.ofRows
private theorem box29715_13_gram47_run0_eq : (box29715_13_gram27_right.bind (run row29715Orientation.signs 2 0x42878742)) = box29715_13_gram47_run0 := by decide +kernel

private theorem box29715_13_gram47_run : box29715_13_gram27_right.bind (run row29715Orientation.signs 2 0x42878742) = box29715_13_gram47_run0 :=
  box29715_13_gram47_run0_eq

def box29715_13_gram47 : Tree 12 := .close 2 0x42878742
private theorem box29715_13_gram47_checked : box29715_13_gram47.checkToFrom row29715Orientation.signs (fun _ => false) box29715_13_gram27_right = true :=
  Tree.checkToFrom_close_eq box29715_13_gram47_run (by decide +kernel)

def box29715_13_gram27 : Tree 12 := .split 0 0x0 2 4 (-68356801924058) box29715_13_gram28 box29715_13_gram47
private theorem box29715_13_gram27_checked : box29715_13_gram27.checkToFrom row29715Orientation.signs (fun _ => false) box29715_13_gram26_left = true :=
  Tree.checkToFrom_split_eq box29715_13_gram27_run box29715_13_gram27_left_eq box29715_13_gram27_right_eq box29715_13_gram28_checked box29715_13_gram47_checked

private def box29715_13_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_13_gram26_right.bind (run row29715Orientation.signs 13 0x7382813283212130321021303210213032102130321021303210))).map Grid.toRows)
private def box29715_13_gram48_run0 : Option (Grid 12) := box29715_13_gram48_run0Rows.map Grid.ofRows
private theorem box29715_13_gram48_run0_eq : (box29715_13_gram26_right.bind (run row29715Orientation.signs 13 0x7382813283212130321021303210213032102130321021303210)) = box29715_13_gram48_run0 := by decide +kernel

private theorem box29715_13_gram48_run : box29715_13_gram26_right.bind (run row29715Orientation.signs 13 0x7382813283212130321021303210213032102130321021303210) = box29715_13_gram48_run0 :=
  box29715_13_gram48_run0_eq

private def box29715_13_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_13_gram48_run0 0 0 2 4 (-68966762947936) false).map Grid.toRows)
private def box29715_13_gram48_left : Option (Grid 12) := box29715_13_gram48_leftRows.map Grid.ofRows
private theorem box29715_13_gram48_left_eq : splitChild? row29715Orientation.signs box29715_13_gram48_run0 0 0 2 4 (-68966762947936) false = box29715_13_gram48_left := by decide +kernel

private def box29715_13_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_13_gram48_run0 0 0 2 4 (-68966762947936) true).map Grid.toRows)
private def box29715_13_gram48_right : Option (Grid 12) := box29715_13_gram48_rightRows.map Grid.ofRows
private theorem box29715_13_gram48_right_eq : splitChild? row29715Orientation.signs box29715_13_gram48_run0 0 0 2 4 (-68966762947936) true = box29715_13_gram48_right := by decide +kernel

private def box29715_13_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_13_gram48_left.bind (run row29715Orientation.signs 11 0x517475a373827132872173a5715475a3718253215241))).map Grid.toRows)
private def box29715_13_gram49_run0 : Option (Grid 12) := box29715_13_gram49_run0Rows.map Grid.ofRows
private theorem box29715_13_gram49_run0_eq : (box29715_13_gram48_left.bind (run row29715Orientation.signs 11 0x517475a373827132872173a5715475a3718253215241)) = box29715_13_gram49_run0 := by decide +kernel

private theorem box29715_13_gram49_run : box29715_13_gram48_left.bind (run row29715Orientation.signs 11 0x517475a373827132872173a5715475a3718253215241) = box29715_13_gram49_run0 :=
  box29715_13_gram49_run0_eq

def box29715_13_gram49 : Tree 12 := .close 11 0x517475a373827132872173a5715475a3718253215241
private theorem box29715_13_gram49_checked : box29715_13_gram49.checkToFrom row29715Orientation.signs (fun _ => false) box29715_13_gram48_left = true :=
  Tree.checkToFrom_close_eq box29715_13_gram49_run (by decide +kernel)

private def box29715_13_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_13_gram48_right.bind (run row29715Orientation.signs 2 0x42878742))).map Grid.toRows)
private def box29715_13_gram50_run0 : Option (Grid 12) := box29715_13_gram50_run0Rows.map Grid.ofRows
private theorem box29715_13_gram50_run0_eq : (box29715_13_gram48_right.bind (run row29715Orientation.signs 2 0x42878742)) = box29715_13_gram50_run0 := by decide +kernel

private theorem box29715_13_gram50_run : box29715_13_gram48_right.bind (run row29715Orientation.signs 2 0x42878742) = box29715_13_gram50_run0 :=
  box29715_13_gram50_run0_eq

def box29715_13_gram50 : Tree 12 := .close 2 0x42878742
private theorem box29715_13_gram50_checked : box29715_13_gram50.checkToFrom row29715Orientation.signs (fun _ => false) box29715_13_gram48_right = true :=
  Tree.checkToFrom_close_eq box29715_13_gram50_run (by decide +kernel)

def box29715_13_gram48 : Tree 12 := .split 13 0x7382813283212130321021303210213032102130321021303210 2 4 (-68966762947936) box29715_13_gram49 box29715_13_gram50
private theorem box29715_13_gram48_checked : box29715_13_gram48.checkToFrom row29715Orientation.signs (fun _ => false) box29715_13_gram26_right = true :=
  Tree.checkToFrom_split_eq box29715_13_gram48_run box29715_13_gram48_left_eq box29715_13_gram48_right_eq box29715_13_gram49_checked box29715_13_gram50_checked

def box29715_13_gram26 : Tree 12 := .split 1 0x8742 1 2 (92434832834617) box29715_13_gram27 box29715_13_gram48
theorem box29715_13_gram26_checked : box29715_13_gram26.checkToFrom row29715Orientation.signs (fun _ => false) box29715_13_gram0_right = true :=
  Tree.checkToFrom_split_eq box29715_13_gram26_run box29715_13_gram26_left_eq box29715_13_gram26_right_eq box29715_13_gram27_checked box29715_13_gram48_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
