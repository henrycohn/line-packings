module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box10.Bounds

/-! # Gram checks for row 27658 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27658_10_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_10_gram54_right.bind (run row27658Orientation.signs 2 0x76535471))).map Grid.toRows)
private def box27658_10_gram70_run0 : Option (Grid 12) := box27658_10_gram70_run0Rows.map Grid.ofRows
private theorem box27658_10_gram70_run0_eq : (box27658_10_gram54_right.bind (run row27658Orientation.signs 2 0x76535471)) = box27658_10_gram70_run0 := by decide +kernel

private theorem box27658_10_gram70_run : box27658_10_gram54_right.bind (run row27658Orientation.signs 2 0x76535471) = box27658_10_gram70_run0 :=
  box27658_10_gram70_run0_eq

private def box27658_10_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_10_gram70_run0 0 0 0 7 (80104302276107) false).map Grid.toRows)
private def box27658_10_gram70_left : Option (Grid 12) := box27658_10_gram70_leftRows.map Grid.ofRows
private theorem box27658_10_gram70_left_eq : splitChild? row27658Orientation.signs box27658_10_gram70_run0 0 0 0 7 (80104302276107) false = box27658_10_gram70_left := by decide +kernel

private def box27658_10_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_10_gram70_run0 0 0 0 7 (80104302276107) true).map Grid.toRows)
private def box27658_10_gram70_right : Option (Grid 12) := box27658_10_gram70_rightRows.map Grid.ofRows
private theorem box27658_10_gram70_right_eq : splitChild? row27658Orientation.signs box27658_10_gram70_run0 0 0 0 7 (80104302276107) true = box27658_10_gram70_right := by decide +kernel

private def box27658_10_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_10_gram70_left.bind (run row27658Orientation.signs 21 0x8470b170405195405310321050715021b2908270217042302130b0845074b08380734371407132707310))).map Grid.toRows)
private def box27658_10_gram71_run0 : Option (Grid 12) := box27658_10_gram71_run0Rows.map Grid.ofRows
private theorem box27658_10_gram71_run0_eq : (box27658_10_gram70_left.bind (run row27658Orientation.signs 21 0x8470b170405195405310321050715021b2908270217042302130b0845074b08380734371407132707310)) = box27658_10_gram71_run0 := by decide +kernel

private theorem box27658_10_gram71_run : box27658_10_gram70_left.bind (run row27658Orientation.signs 21 0x8470b170405195405310321050715021b2908270217042302130b0845074b08380734371407132707310) = box27658_10_gram71_run0 :=
  box27658_10_gram71_run0_eq

private def box27658_10_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_10_gram71_run0 0 0 1 7 (-97985283427433) false).map Grid.toRows)
private def box27658_10_gram71_left : Option (Grid 12) := box27658_10_gram71_leftRows.map Grid.ofRows
private theorem box27658_10_gram71_left_eq : splitChild? row27658Orientation.signs box27658_10_gram71_run0 0 0 1 7 (-97985283427433) false = box27658_10_gram71_left := by decide +kernel

private def box27658_10_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_10_gram71_run0 0 0 1 7 (-97985283427433) true).map Grid.toRows)
private def box27658_10_gram71_right : Option (Grid 12) := box27658_10_gram71_rightRows.map Grid.ofRows
private theorem box27658_10_gram71_right_eq : splitChild? row27658Orientation.signs box27658_10_gram71_run0 0 0 1 7 (-97985283427433) true = box27658_10_gram71_right := by decide +kernel

private def box27658_10_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_10_gram71_left.bind (run row27658Orientation.signs 32 0xb182b15282b1b281827152712130b5a6b296b6a53295926565938193925395626352b6219870615098409740b540954065ba6097b2969175b284b184b08491748193925390539152b62198708470427098409740b5409540b2966094b284b184b0848193925390539152763261324051b621987084708270b170917098409740954053103210b296b284b084807392536132b281547182715271427180715071502121707310))).map Grid.toRows)
private def box27658_10_gram72_run0 : Option (Grid 12) := box27658_10_gram72_run0Rows.map Grid.ofRows
private theorem box27658_10_gram72_run0_eq : (box27658_10_gram71_left.bind (run row27658Orientation.signs 32 0xb182b15282b1b281827152712130b5a6b296b6a53295926565938193925395626352b6219870615098409740b540954065ba6097b2969175b284b184b08491748193925390539152b62198708470427098409740b5409540b2966094b284b184b0848193925390539152763261324051b621987084708270b170917098409740954053103210b296b284b084807392536132b281547182715271427180715071502121707310)) = box27658_10_gram72_run0 := by decide +kernel

private def box27658_10_gram72_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_10_gram72_run0.bind (run row27658Orientation.signs 32 0xb182b15282b1b281827152712130b5a6b296b6a53295926565938193925395626352b6219870615098409740b540954065ba6097b2969175b284b184b08491748193925390539152b62198708470427098409740b5409540b2966094b284b184b08481939253))).map Grid.toRows)
private def box27658_10_gram72_run32 : Option (Grid 12) := box27658_10_gram72_run32Rows.map Grid.ofRows
private theorem box27658_10_gram72_run32_eq : (box27658_10_gram72_run0.bind (run row27658Orientation.signs 32 0xb182b15282b1b281827152712130b5a6b296b6a53295926565938193925395626352b6219870615098409740b540954065ba6097b2969175b284b184b08491748193925390539152b62198708470427098409740b5409540b2966094b284b184b08481939253)) = box27658_10_gram72_run32 := by decide +kernel

private def box27658_10_gram72_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_10_gram72_run32.bind (run row27658Orientation.signs 19 0xb182b15282b1b281827152712130b5a6b296b6a53295926565938193925395626352b6219870))).map Grid.toRows)
private def box27658_10_gram72_run64 : Option (Grid 12) := box27658_10_gram72_run64Rows.map Grid.ofRows
private theorem box27658_10_gram72_run64_eq : (box27658_10_gram72_run32.bind (run row27658Orientation.signs 19 0xb182b15282b1b281827152712130b5a6b296b6a53295926565938193925395626352b6219870)) = box27658_10_gram72_run64 := by decide +kernel

private theorem box27658_10_gram72_run : box27658_10_gram71_left.bind (run row27658Orientation.signs 83 0xb182b15282b1b281827152712130b5a6b296b6a53295926565938193925395626352b6219870615098409740b540954065ba6097b2969175b284b184b08491748193925390539152b62198708470427098409740b5409540b2966094b284b184b0848193925390539152763261324051b621987084708270b170917098409740954053103210b296b284b084807392536132b281547182715271427180715071502121707310) = box27658_10_gram72_run64 :=
  run_from_eq row27658Orientation.signs 32 51 0xb182b15282b1b281827152712130b5a6b296b6a53295926565938193925395626352b6219870615098409740b540954065ba6097b2969175b284b184b08491748193925390539152b62198708470427098409740b5409540b2966094b284b184b0848193925390539152763261324051b621987084708270b170917098409740954053103210b296b284b084807392536132b281547182715271427180715071502121707310 box27658_10_gram72_run0_eq (run_from_eq row27658Orientation.signs 32 19 0xb182b15282b1b281827152712130b5a6b296b6a53295926565938193925395626352b6219870615098409740b540954065ba6097b2969175b284b184b08491748193925390539152b62198708470427098409740b5409540b2966094b284b184b08481939253 box27658_10_gram72_run32_eq (box27658_10_gram72_run64_eq))

def box27658_10_gram72 : Tree 12 := .close 83 0xb182b15282b1b281827152712130b5a6b296b6a53295926565938193925395626352b6219870615098409740b540954065ba6097b2969175b284b184b08491748193925390539152b62198708470427098409740b5409540b2966094b284b184b0848193925390539152763261324051b621987084708270b170917098409740954053103210b296b284b084807392536132b281547182715271427180715071502121707310
private theorem box27658_10_gram72_checked : box27658_10_gram72.checkToFrom row27658Orientation.signs (fun _ => false) box27658_10_gram71_left = true :=
  Tree.checkToFrom_close_eq box27658_10_gram72_run (by decide +kernel)

private def box27658_10_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_10_gram71_right.bind (run row27658Orientation.signs 32 0x21b8b296b6a5926565938163925395626352b152615282715271b6218621b521954021305310321065ba86b9b296b284b1848193925390539152b621502198708470917098409740b54095402130b284b184b084807392539053405184708270b1709540732053103210b296b084807392536132b281547182715271427150714071327021707310))).map Grid.toRows)
private def box27658_10_gram73_run0 : Option (Grid 12) := box27658_10_gram73_run0Rows.map Grid.ofRows
private theorem box27658_10_gram73_run0_eq : (box27658_10_gram71_right.bind (run row27658Orientation.signs 32 0x21b8b296b6a5926565938163925395626352b152615282715271b6218621b521954021305310321065ba86b9b296b284b1848193925390539152b621502198708470917098409740b54095402130b284b184b084807392539053405184708270b1709540732053103210b296b084807392536132b281547182715271427150714071327021707310)) = box27658_10_gram73_run0 := by decide +kernel

private def box27658_10_gram73_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_10_gram73_run0.bind (run row27658Orientation.signs 32 0x21b8b296b6a5926565938163925395626352b152615282715271b6218621b521954021305310321065ba86b9b296b284b1848193925390539152b621502198708470917098409740))).map Grid.toRows)
private def box27658_10_gram73_run32 : Option (Grid 12) := box27658_10_gram73_run32Rows.map Grid.ofRows
private theorem box27658_10_gram73_run32_eq : (box27658_10_gram73_run0.bind (run row27658Orientation.signs 32 0x21b8b296b6a5926565938163925395626352b152615282715271b6218621b521954021305310321065ba86b9b296b284b1848193925390539152b621502198708470917098409740)) = box27658_10_gram73_run32 := by decide +kernel

private def box27658_10_gram73_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_10_gram73_run32.bind (run row27658Orientation.signs 4 0x21b8b296b6a59265))).map Grid.toRows)
private def box27658_10_gram73_run64 : Option (Grid 12) := box27658_10_gram73_run64Rows.map Grid.ofRows
private theorem box27658_10_gram73_run64_eq : (box27658_10_gram73_run32.bind (run row27658Orientation.signs 4 0x21b8b296b6a59265)) = box27658_10_gram73_run64 := by decide +kernel

private theorem box27658_10_gram73_run : box27658_10_gram71_right.bind (run row27658Orientation.signs 68 0x21b8b296b6a5926565938163925395626352b152615282715271b6218621b521954021305310321065ba86b9b296b284b1848193925390539152b621502198708470917098409740b54095402130b284b184b084807392539053405184708270b1709540732053103210b296b084807392536132b281547182715271427150714071327021707310) = box27658_10_gram73_run64 :=
  run_from_eq row27658Orientation.signs 32 36 0x21b8b296b6a5926565938163925395626352b152615282715271b6218621b521954021305310321065ba86b9b296b284b1848193925390539152b621502198708470917098409740b54095402130b284b184b084807392539053405184708270b1709540732053103210b296b084807392536132b281547182715271427150714071327021707310 box27658_10_gram73_run0_eq (run_from_eq row27658Orientation.signs 32 4 0x21b8b296b6a5926565938163925395626352b152615282715271b6218621b521954021305310321065ba86b9b296b284b1848193925390539152b621502198708470917098409740 box27658_10_gram73_run32_eq (box27658_10_gram73_run64_eq))

def box27658_10_gram73 : Tree 12 := .close 68 0x21b8b296b6a5926565938163925395626352b152615282715271b6218621b521954021305310321065ba86b9b296b284b1848193925390539152b621502198708470917098409740b54095402130b284b184b084807392539053405184708270b1709540732053103210b296b084807392536132b281547182715271427150714071327021707310
private theorem box27658_10_gram73_checked : box27658_10_gram73.checkToFrom row27658Orientation.signs (fun _ => false) box27658_10_gram71_right = true :=
  Tree.checkToFrom_close_eq box27658_10_gram73_run (by decide +kernel)

def box27658_10_gram71 : Tree 12 := .split 21 0x8470b170405195405310321050715021b2908270217042302130b0845074b08380734371407132707310 1 7 (-97985283427433) box27658_10_gram72 box27658_10_gram73
private theorem box27658_10_gram71_checked : box27658_10_gram71.checkToFrom row27658Orientation.signs (fun _ => false) box27658_10_gram70_left = true :=
  Tree.checkToFrom_split_eq box27658_10_gram71_run box27658_10_gram71_left_eq box27658_10_gram71_right_eq box27658_10_gram72_checked box27658_10_gram73_checked

private def box27658_10_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_10_gram70_right.bind (run row27658Orientation.signs 9 0x2130b3845074425343714071437032707310))).map Grid.toRows)
private def box27658_10_gram74_run0 : Option (Grid 12) := box27658_10_gram74_run0Rows.map Grid.ofRows
private theorem box27658_10_gram74_run0_eq : (box27658_10_gram70_right.bind (run row27658Orientation.signs 9 0x2130b3845074425343714071437032707310)) = box27658_10_gram74_run0 := by decide +kernel

private theorem box27658_10_gram74_run : box27658_10_gram70_right.bind (run row27658Orientation.signs 9 0x2130b3845074425343714071437032707310) = box27658_10_gram74_run0 :=
  box27658_10_gram74_run0_eq

private def box27658_10_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_10_gram74_run0 0 0 1 7 (-97985283427433) false).map Grid.toRows)
private def box27658_10_gram74_left : Option (Grid 12) := box27658_10_gram74_leftRows.map Grid.ofRows
private theorem box27658_10_gram74_left_eq : splitChild? row27658Orientation.signs box27658_10_gram74_run0 0 0 1 7 (-97985283427433) false = box27658_10_gram74_left := by decide +kernel

private def box27658_10_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_10_gram74_run0 0 0 1 7 (-97985283427433) true).map Grid.toRows)
private def box27658_10_gram74_right : Option (Grid 12) := box27658_10_gram74_rightRows.map Grid.ofRows
private theorem box27658_10_gram74_right_eq : splitChild? row27658Orientation.signs box27658_10_gram74_run0 0 0 1 7 (-97985283427433) true = box27658_10_gram74_right := by decide +kernel

private def box27658_10_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_10_gram74_left.bind (run row27658Orientation.signs 26 0xb184b1939053b290927095409175917490539540b384b084905340515341435097409540b0838073847154714371807150714071))).map Grid.toRows)
private def box27658_10_gram75_run0 : Option (Grid 12) := box27658_10_gram75_run0Rows.map Grid.ofRows
private theorem box27658_10_gram75_run0_eq : (box27658_10_gram74_left.bind (run row27658Orientation.signs 26 0xb184b1939053b290927095409175917490539540b384b084905340515341435097409540b0838073847154714371807150714071)) = box27658_10_gram75_run0 := by decide +kernel

private theorem box27658_10_gram75_run : box27658_10_gram74_left.bind (run row27658Orientation.signs 26 0xb184b1939053b290927095409175917490539540b384b084905340515341435097409540b0838073847154714371807150714071) = box27658_10_gram75_run0 :=
  box27658_10_gram75_run0_eq

private def box27658_10_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_10_gram75_run0 0 0 0 7 (85674160617293) false).map Grid.toRows)
private def box27658_10_gram75_left : Option (Grid 12) := box27658_10_gram75_leftRows.map Grid.ofRows
private theorem box27658_10_gram75_left_eq : splitChild? row27658Orientation.signs box27658_10_gram75_run0 0 0 0 7 (85674160617293) false = box27658_10_gram75_left := by decide +kernel

private def box27658_10_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_10_gram75_run0 0 0 0 7 (85674160617293) true).map Grid.toRows)
private def box27658_10_gram75_right : Option (Grid 12) := box27658_10_gram75_rightRows.map Grid.ofRows
private theorem box27658_10_gram75_right_eq : splitChild? row27658Orientation.signs box27658_10_gram75_run0 0 0 0 7 (85674160617293) true = box27658_10_gram75_right := by decide +kernel

private def box27658_10_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_10_gram75_left.bind (run row27658Orientation.signs 32 0xb2a5a265b593659395626352b2815341b3214370954065bab296b184819392539053b28140515341b62198708470827091709740b5409540b296b284b08482738073925390536132b281437182715271427150714071534143703270217095407310))).map Grid.toRows)
private def box27658_10_gram76_run0 : Option (Grid 12) := box27658_10_gram76_run0Rows.map Grid.ofRows
private theorem box27658_10_gram76_run0_eq : (box27658_10_gram75_left.bind (run row27658Orientation.signs 32 0xb2a5a265b593659395626352b2815341b3214370954065bab296b184819392539053b28140515341b62198708470827091709740b5409540b296b284b08482738073925390536132b281437182715271427150714071534143703270217095407310)) = box27658_10_gram76_run0 := by decide +kernel

private def box27658_10_gram76_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_10_gram76_run0.bind (run row27658Orientation.signs 17 0xb2a5a265b593659395626352b2815341b3214370954065bab296b184819392539053))).map Grid.toRows)
private def box27658_10_gram76_run32 : Option (Grid 12) := box27658_10_gram76_run32Rows.map Grid.ofRows
private theorem box27658_10_gram76_run32_eq : (box27658_10_gram76_run0.bind (run row27658Orientation.signs 17 0xb2a5a265b593659395626352b2815341b3214370954065bab296b184819392539053)) = box27658_10_gram76_run32 := by decide +kernel

private theorem box27658_10_gram76_run : box27658_10_gram75_left.bind (run row27658Orientation.signs 49 0xb2a5a265b593659395626352b2815341b3214370954065bab296b184819392539053b28140515341b62198708470827091709740b5409540b296b284b08482738073925390536132b281437182715271427150714071534143703270217095407310) = box27658_10_gram76_run32 :=
  run_from_eq row27658Orientation.signs 32 17 0xb2a5a265b593659395626352b2815341b3214370954065bab296b184819392539053b28140515341b62198708470827091709740b5409540b296b284b08482738073925390536132b281437182715271427150714071534143703270217095407310 box27658_10_gram76_run0_eq (box27658_10_gram76_run32_eq)

def box27658_10_gram76 : Tree 12 := .close 49 0xb2a5a265b593659395626352b2815341b3214370954065bab296b184819392539053b28140515341b62198708470827091709740b5409540b296b284b08482738073925390536132b281437182715271427150714071534143703270217095407310
private theorem box27658_10_gram76_checked : box27658_10_gram76.checkToFrom row27658Orientation.signs (fun _ => false) box27658_10_gram75_left = true :=
  Tree.checkToFrom_close_eq box27658_10_gram76_run (by decide +kernel)

private def box27658_10_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_10_gram75_right.bind (run row27658Orientation.signs 32 0x32959265956395626352954065ba9053b621b296b284b184b59392535341b621847082709540b296b384b2848073925390536132b281437182715271427180715071407153414370327021707310))).map Grid.toRows)
private def box27658_10_gram77_run0 : Option (Grid 12) := box27658_10_gram77_run0Rows.map Grid.ofRows
private theorem box27658_10_gram77_run0_eq : (box27658_10_gram75_right.bind (run row27658Orientation.signs 32 0x32959265956395626352954065ba9053b621b296b284b184b59392535341b621847082709540b296b384b2848073925390536132b281437182715271427180715071407153414370327021707310)) = box27658_10_gram77_run0 := by decide +kernel

private def box27658_10_gram77_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_10_gram77_run0.bind (run row27658Orientation.signs 7 0x32959265956395626352954065ba))).map Grid.toRows)
private def box27658_10_gram77_run32 : Option (Grid 12) := box27658_10_gram77_run32Rows.map Grid.ofRows
private theorem box27658_10_gram77_run32_eq : (box27658_10_gram77_run0.bind (run row27658Orientation.signs 7 0x32959265956395626352954065ba)) = box27658_10_gram77_run32 := by decide +kernel

private theorem box27658_10_gram77_run : box27658_10_gram75_right.bind (run row27658Orientation.signs 39 0x32959265956395626352954065ba9053b621b296b284b184b59392535341b621847082709540b296b384b2848073925390536132b281437182715271427180715071407153414370327021707310) = box27658_10_gram77_run32 :=
  run_from_eq row27658Orientation.signs 32 7 0x32959265956395626352954065ba9053b621b296b284b184b59392535341b621847082709540b296b384b2848073925390536132b281437182715271427180715071407153414370327021707310 box27658_10_gram77_run0_eq (box27658_10_gram77_run32_eq)

def box27658_10_gram77 : Tree 12 := .close 39 0x32959265956395626352954065ba9053b621b296b284b184b59392535341b621847082709540b296b384b2848073925390536132b281437182715271427180715071407153414370327021707310
private theorem box27658_10_gram77_checked : box27658_10_gram77.checkToFrom row27658Orientation.signs (fun _ => false) box27658_10_gram75_right = true :=
  Tree.checkToFrom_close_eq box27658_10_gram77_run (by decide +kernel)

def box27658_10_gram75 : Tree 12 := .split 26 0xb184b1939053b290927095409175917490539540b384b084905340515341435097409540b0838073847154714371807150714071 0 7 (85674160617293) box27658_10_gram76 box27658_10_gram77
private theorem box27658_10_gram75_checked : box27658_10_gram75.checkToFrom row27658Orientation.signs (fun _ => false) box27658_10_gram74_left = true :=
  Tree.checkToFrom_split_eq box27658_10_gram75_run box27658_10_gram75_left_eq box27658_10_gram75_right_eq box27658_10_gram76_checked box27658_10_gram77_checked

private def box27658_10_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_10_gram74_right.bind (run row27658Orientation.signs 23 0xb384b0849053b28140515341b290b17043509540b084b08380738072847154714371827152715071407121707310))).map Grid.toRows)
private def box27658_10_gram78_run0 : Option (Grid 12) := box27658_10_gram78_run0Rows.map Grid.ofRows
private theorem box27658_10_gram78_run0_eq : (box27658_10_gram74_right.bind (run row27658Orientation.signs 23 0xb384b0849053b28140515341b290b17043509540b084b08380738072847154714371827152715071407121707310)) = box27658_10_gram78_run0 := by decide +kernel

private theorem box27658_10_gram78_run : box27658_10_gram74_right.bind (run row27658Orientation.signs 23 0xb384b0849053b28140515341b290b17043509540b084b08380738072847154714371827152715071407121707310) = box27658_10_gram78_run0 :=
  box27658_10_gram78_run0_eq

private def box27658_10_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_10_gram78_run0 0 0 0 7 (85674160617293) false).map Grid.toRows)
private def box27658_10_gram78_left : Option (Grid 12) := box27658_10_gram78_leftRows.map Grid.ofRows
private theorem box27658_10_gram78_left_eq : splitChild? row27658Orientation.signs box27658_10_gram78_run0 0 0 0 7 (85674160617293) false = box27658_10_gram78_left := by decide +kernel

private def box27658_10_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_10_gram78_run0 0 0 0 7 (85674160617293) true).map Grid.toRows)
private def box27658_10_gram78_right : Option (Grid 12) := box27658_10_gram78_rightRows.map Grid.ofRows
private theorem box27658_10_gram78_right_eq : splitChild? row27658Orientation.signs box27658_10_gram78_run0 0 0 0 7 (85674160617293) true = box27658_10_gram78_right := by decide +kernel

private def box27658_10_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_10_gram78_left.bind (run row27658Orientation.signs 32 0xa165659361939563a1b291b2b18291626352b1526152b281954065bab296a296b18481939253905391524051b6215321987084708270a95098409740b5409540b284b184b084819398738273807392539053a052613252714271507140715321987084703270b17091702170974095407310))).map Grid.toRows)
private def box27658_10_gram79_run0 : Option (Grid 12) := box27658_10_gram79_run0Rows.map Grid.ofRows
private theorem box27658_10_gram79_run0_eq : (box27658_10_gram78_left.bind (run row27658Orientation.signs 32 0xa165659361939563a1b291b2b18291626352b1526152b281954065bab296a296b18481939253905391524051b6215321987084708270a95098409740b5409540b284b184b084819398738273807392539053a052613252714271507140715321987084703270b17091702170974095407310)) = box27658_10_gram79_run0 := by decide +kernel

private def box27658_10_gram79_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_10_gram79_run0.bind (run row27658Orientation.signs 25 0xa165659361939563a1b291b2b18291626352b1526152b281954065bab296a296b18481939253905391524051b62153219870))).map Grid.toRows)
private def box27658_10_gram79_run32 : Option (Grid 12) := box27658_10_gram79_run32Rows.map Grid.ofRows
private theorem box27658_10_gram79_run32_eq : (box27658_10_gram79_run0.bind (run row27658Orientation.signs 25 0xa165659361939563a1b291b2b18291626352b1526152b281954065bab296a296b18481939253905391524051b62153219870)) = box27658_10_gram79_run32 := by decide +kernel

private theorem box27658_10_gram79_run : box27658_10_gram78_left.bind (run row27658Orientation.signs 57 0xa165659361939563a1b291b2b18291626352b1526152b281954065bab296a296b18481939253905391524051b6215321987084708270a95098409740b5409540b284b184b084819398738273807392539053a052613252714271507140715321987084703270b17091702170974095407310) = box27658_10_gram79_run32 :=
  run_from_eq row27658Orientation.signs 32 25 0xa165659361939563a1b291b2b18291626352b1526152b281954065bab296a296b18481939253905391524051b6215321987084708270a95098409740b5409540b284b184b084819398738273807392539053a052613252714271507140715321987084703270b17091702170974095407310 box27658_10_gram79_run0_eq (box27658_10_gram79_run32_eq)

def box27658_10_gram79 : Tree 12 := .close 57 0xa165659361939563a1b291b2b18291626352b1526152b281954065bab296a296b18481939253905391524051b6215321987084708270a95098409740b5409540b284b184b084819398738273807392539053a052613252714271507140715321987084703270b17091702170974095407310
private theorem box27658_10_gram79_checked : box27658_10_gram79.checkToFrom row27658Orientation.signs (fun _ => false) box27658_10_gram78_left = true :=
  Tree.checkToFrom_close_eq box27658_10_gram79_run (by decide +kernel)

private def box27658_10_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_10_gram78_right.bind (run row27658Orientation.signs 32 0x95636352954065ba90535341b621b5409540b296b284b184b08481939873b6738273917380739253763261324371527142718071507140715321987084703270b1702170b74097407310))).map Grid.toRows)
private def box27658_10_gram80_run0 : Option (Grid 12) := box27658_10_gram80_run0Rows.map Grid.ofRows
private theorem box27658_10_gram80_run0_eq : (box27658_10_gram78_right.bind (run row27658Orientation.signs 32 0x95636352954065ba90535341b621b5409540b296b284b184b08481939873b6738273917380739253763261324371527142718071507140715321987084703270b1702170b74097407310)) = box27658_10_gram80_run0 := by decide +kernel

private def box27658_10_gram80_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_10_gram80_run0.bind (run row27658Orientation.signs 5 0x95636352954065ba9053))).map Grid.toRows)
private def box27658_10_gram80_run32 : Option (Grid 12) := box27658_10_gram80_run32Rows.map Grid.ofRows
private theorem box27658_10_gram80_run32_eq : (box27658_10_gram80_run0.bind (run row27658Orientation.signs 5 0x95636352954065ba9053)) = box27658_10_gram80_run32 := by decide +kernel

private theorem box27658_10_gram80_run : box27658_10_gram78_right.bind (run row27658Orientation.signs 37 0x95636352954065ba90535341b621b5409540b296b284b184b08481939873b6738273917380739253763261324371527142718071507140715321987084703270b1702170b74097407310) = box27658_10_gram80_run32 :=
  run_from_eq row27658Orientation.signs 32 5 0x95636352954065ba90535341b621b5409540b296b284b184b08481939873b6738273917380739253763261324371527142718071507140715321987084703270b1702170b74097407310 box27658_10_gram80_run0_eq (box27658_10_gram80_run32_eq)

def box27658_10_gram80 : Tree 12 := .close 37 0x95636352954065ba90535341b621b5409540b296b284b184b08481939873b6738273917380739253763261324371527142718071507140715321987084703270b1702170b74097407310
private theorem box27658_10_gram80_checked : box27658_10_gram80.checkToFrom row27658Orientation.signs (fun _ => false) box27658_10_gram78_right = true :=
  Tree.checkToFrom_close_eq box27658_10_gram80_run (by decide +kernel)

def box27658_10_gram78 : Tree 12 := .split 23 0xb384b0849053b28140515341b290b17043509540b084b08380738072847154714371827152715071407121707310 0 7 (85674160617293) box27658_10_gram79 box27658_10_gram80
private theorem box27658_10_gram78_checked : box27658_10_gram78.checkToFrom row27658Orientation.signs (fun _ => false) box27658_10_gram74_right = true :=
  Tree.checkToFrom_split_eq box27658_10_gram78_run box27658_10_gram78_left_eq box27658_10_gram78_right_eq box27658_10_gram79_checked box27658_10_gram80_checked

def box27658_10_gram74 : Tree 12 := .split 9 0x2130b3845074425343714071437032707310 1 7 (-97985283427433) box27658_10_gram75 box27658_10_gram78
private theorem box27658_10_gram74_checked : box27658_10_gram74.checkToFrom row27658Orientation.signs (fun _ => false) box27658_10_gram70_right = true :=
  Tree.checkToFrom_split_eq box27658_10_gram74_run box27658_10_gram74_left_eq box27658_10_gram74_right_eq box27658_10_gram75_checked box27658_10_gram78_checked

def box27658_10_gram70 : Tree 12 := .split 2 0x76535471 0 7 (80104302276107) box27658_10_gram71 box27658_10_gram74
theorem box27658_10_gram70_checked : box27658_10_gram70.checkToFrom row27658Orientation.signs (fun _ => false) box27658_10_gram54_right = true :=
  Tree.checkToFrom_split_eq box27658_10_gram70_run box27658_10_gram70_left_eq box27658_10_gram70_right_eq box27658_10_gram71_checked box27658_10_gram74_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
