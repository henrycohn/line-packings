module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11104Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11104Box14.Bounds

/-! # Gram checks for row 11104 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box11104_14_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_14_gram33_right.bind (run row11104Orientation.signs 2 0x72639362))).map Grid.toRows)
private def box11104_14_gram45_run0 : Option (Grid 12) := box11104_14_gram45_run0Rows.map Grid.ofRows
private theorem box11104_14_gram45_run0_eq : (box11104_14_gram33_right.bind (run row11104Orientation.signs 2 0x72639362)) = box11104_14_gram45_run0 := by decide +kernel

private theorem box11104_14_gram45_run : box11104_14_gram33_right.bind (run row11104Orientation.signs 2 0x72639362) = box11104_14_gram45_run0 :=
  box11104_14_gram45_run0_eq

private def box11104_14_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_14_gram45_run0 0 0 3 4 (86370567182594) false).map Grid.toRows)
private def box11104_14_gram45_left : Option (Grid 12) := box11104_14_gram45_leftRows.map Grid.ofRows
private theorem box11104_14_gram45_left_eq : splitChild? row11104Orientation.signs box11104_14_gram45_run0 0 0 3 4 (86370567182594) false = box11104_14_gram45_left := by decide +kernel

private def box11104_14_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_14_gram45_run0 0 0 3 4 (86370567182594) true).map Grid.toRows)
private def box11104_14_gram45_right : Option (Grid 12) := box11104_14_gram45_rightRows.map Grid.ofRows
private theorem box11104_14_gram45_right_eq : splitChild? row11104Orientation.signs box11104_14_gram45_run0 0 0 3 4 (86370567182594) true = box11104_14_gram45_right := by decide +kernel

private def box11104_14_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_14_gram45_left.bind (run row11104Orientation.signs 15 0x7532756132407430b3979364516370639243614360437562653240313240))).map Grid.toRows)
private def box11104_14_gram46_run0 : Option (Grid 12) := box11104_14_gram46_run0Rows.map Grid.ofRows
private theorem box11104_14_gram46_run0_eq : (box11104_14_gram45_left.bind (run row11104Orientation.signs 15 0x7532756132407430b3979364516370639243614360437562653240313240)) = box11104_14_gram46_run0 := by decide +kernel

private theorem box11104_14_gram46_run : box11104_14_gram45_left.bind (run row11104Orientation.signs 15 0x7532756132407430b3979364516370639243614360437562653240313240) = box11104_14_gram46_run0 :=
  box11104_14_gram46_run0_eq

private def box11104_14_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_14_gram46_run0 0 0 3 6 (59672527448499) false).map Grid.toRows)
private def box11104_14_gram46_left : Option (Grid 12) := box11104_14_gram46_leftRows.map Grid.ofRows
private theorem box11104_14_gram46_left_eq : splitChild? row11104Orientation.signs box11104_14_gram46_run0 0 0 3 6 (59672527448499) false = box11104_14_gram46_left := by decide +kernel

private def box11104_14_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_14_gram46_run0 0 0 3 6 (59672527448499) true).map Grid.toRows)
private def box11104_14_gram46_right : Option (Grid 12) := box11104_14_gram46_rightRows.map Grid.ofRows
private theorem box11104_14_gram46_right_eq : splitChild? row11104Orientation.signs box11104_14_gram46_run0 0 0 3 6 (59672527448499) true = box11104_14_gram46_right := by decide +kernel

private def box11104_14_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_14_gram46_left.bind (run row11104Orientation.signs 18 0x84908043849080438490a7b9b3979764b273b07374637263426390439062743093647063))).map Grid.toRows)
private def box11104_14_gram47_run0 : Option (Grid 12) := box11104_14_gram47_run0Rows.map Grid.ofRows
private theorem box11104_14_gram47_run0_eq : (box11104_14_gram46_left.bind (run row11104Orientation.signs 18 0x84908043849080438490a7b9b3979764b273b07374637263426390439062743093647063)) = box11104_14_gram47_run0 := by decide +kernel

private theorem box11104_14_gram47_run : box11104_14_gram46_left.bind (run row11104Orientation.signs 18 0x84908043849080438490a7b9b3979764b273b07374637263426390439062743093647063) = box11104_14_gram47_run0 :=
  box11104_14_gram47_run0_eq

private def box11104_14_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_14_gram47_run0 0 0 3 4 (76771866361946) false).map Grid.toRows)
private def box11104_14_gram47_left : Option (Grid 12) := box11104_14_gram47_leftRows.map Grid.ofRows
private theorem box11104_14_gram47_left_eq : splitChild? row11104Orientation.signs box11104_14_gram47_run0 0 0 3 4 (76771866361946) false = box11104_14_gram47_left := by decide +kernel

private def box11104_14_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_14_gram47_run0 0 0 3 4 (76771866361946) true).map Grid.toRows)
private def box11104_14_gram47_right : Option (Grid 12) := box11104_14_gram47_rightRows.map Grid.ofRows
private theorem box11104_14_gram47_right_eq : splitChild? row11104Orientation.signs box11104_14_gram47_run0 0 0 3 4 (76771866361946) true = box11104_14_gram47_right := by decide +kernel

private def box11104_14_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_14_gram47_left.bind (run row11104Orientation.signs 32 0xa764a65454a35463a65365323240a7b95376a36575a4a674a964a36454634263a6536532a341a340324054baa7b9b497a197a097a6749764b5737563746342639143653240313240))).map Grid.toRows)
private def box11104_14_gram48_run0 : Option (Grid 12) := box11104_14_gram48_run0Rows.map Grid.ofRows
private theorem box11104_14_gram48_run0_eq : (box11104_14_gram47_left.bind (run row11104Orientation.signs 32 0xa764a65454a35463a65365323240a7b95376a36575a4a674a964a36454634263a6536532a341a340324054baa7b9b497a197a097a6749764b5737563746342639143653240313240)) = box11104_14_gram48_run0 := by decide +kernel

private def box11104_14_gram48_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_14_gram48_run0.bind (run row11104Orientation.signs 4 0xa764a65454a35463))).map Grid.toRows)
private def box11104_14_gram48_run32 : Option (Grid 12) := box11104_14_gram48_run32Rows.map Grid.ofRows
private theorem box11104_14_gram48_run32_eq : (box11104_14_gram48_run0.bind (run row11104Orientation.signs 4 0xa764a65454a35463)) = box11104_14_gram48_run32 := by decide +kernel

private theorem box11104_14_gram48_run : box11104_14_gram47_left.bind (run row11104Orientation.signs 36 0xa764a65454a35463a65365323240a7b95376a36575a4a674a964a36454634263a6536532a341a340324054baa7b9b497a197a097a6749764b5737563746342639143653240313240) = box11104_14_gram48_run32 :=
  run_from_eq row11104Orientation.signs 32 4 0xa764a65454a35463a65365323240a7b95376a36575a4a674a964a36454634263a6536532a341a340324054baa7b9b497a197a097a6749764b5737563746342639143653240313240 box11104_14_gram48_run0_eq (box11104_14_gram48_run32_eq)

def box11104_14_gram48 : Tree 12 := .close 36 0xa764a65454a35463a65365323240a7b95376a36575a4a674a964a36454634263a6536532a341a340324054baa7b9b497a197a097a6749764b5737563746342639143653240313240
private theorem box11104_14_gram48_checked : box11104_14_gram48.checkToFrom row11104Orientation.signs (fun _ => false) box11104_14_gram47_left = true :=
  Tree.checkToFrom_close_eq box11104_14_gram48_run (by decide +kernel)

private def box11104_14_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_14_gram47_right.bind (run row11104Orientation.signs 32 0x745275ba54baa7b9b5a7b4a7a964a764b573a653a3426532b980b480324075baa7b9b097a674a964a764756372634263a653a25390438043b0426532a3418490b480a3403240a7b9a197b097a097b285a67497649364b57375637463426370638243914390438043604340313240))).map Grid.toRows)
private def box11104_14_gram49_run0 : Option (Grid 12) := box11104_14_gram49_run0Rows.map Grid.ofRows
private theorem box11104_14_gram49_run0_eq : (box11104_14_gram47_right.bind (run row11104Orientation.signs 32 0x745275ba54baa7b9b5a7b4a7a964a764b573a653a3426532b980b480324075baa7b9b097a674a964a764756372634263a653a25390438043b0426532a3418490b480a3403240a7b9a197b097a097b285a67497649364b57375637463426370638243914390438043604340313240)) = box11104_14_gram49_run0 := by decide +kernel

private def box11104_14_gram49_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_14_gram49_run0.bind (run row11104Orientation.signs 23 0x745275ba54baa7b9b5a7b4a7a964a764b573a653a3426532b980b480324075baa7b9b097a674a964a76475637263))).map Grid.toRows)
private def box11104_14_gram49_run32 : Option (Grid 12) := box11104_14_gram49_run32Rows.map Grid.ofRows
private theorem box11104_14_gram49_run32_eq : (box11104_14_gram49_run0.bind (run row11104Orientation.signs 23 0x745275ba54baa7b9b5a7b4a7a964a764b573a653a3426532b980b480324075baa7b9b097a674a964a76475637263)) = box11104_14_gram49_run32 := by decide +kernel

private theorem box11104_14_gram49_run : box11104_14_gram47_right.bind (run row11104Orientation.signs 55 0x745275ba54baa7b9b5a7b4a7a964a764b573a653a3426532b980b480324075baa7b9b097a674a964a764756372634263a653a25390438043b0426532a3418490b480a3403240a7b9a197b097a097b285a67497649364b57375637463426370638243914390438043604340313240) = box11104_14_gram49_run32 :=
  run_from_eq row11104Orientation.signs 32 23 0x745275ba54baa7b9b5a7b4a7a964a764b573a653a3426532b980b480324075baa7b9b097a674a964a764756372634263a653a25390438043b0426532a3418490b480a3403240a7b9a197b097a097b285a67497649364b57375637463426370638243914390438043604340313240 box11104_14_gram49_run0_eq (box11104_14_gram49_run32_eq)

def box11104_14_gram49 : Tree 12 := .close 55 0x745275ba54baa7b9b5a7b4a7a964a764b573a653a3426532b980b480324075baa7b9b097a674a964a764756372634263a653a25390438043b0426532a3418490b480a3403240a7b9a197b097a097b285a67497649364b57375637463426370638243914390438043604340313240
private theorem box11104_14_gram49_checked : box11104_14_gram49.checkToFrom row11104Orientation.signs (fun _ => false) box11104_14_gram47_right = true :=
  Tree.checkToFrom_close_eq box11104_14_gram49_run (by decide +kernel)

def box11104_14_gram47 : Tree 12 := .split 18 0x84908043849080438490a7b9b3979764b273b07374637263426390439062743093647063 3 4 (76771866361946) box11104_14_gram48 box11104_14_gram49
private theorem box11104_14_gram47_checked : box11104_14_gram47.checkToFrom row11104Orientation.signs (fun _ => false) box11104_14_gram46_left = true :=
  Tree.checkToFrom_split_eq box11104_14_gram47_run box11104_14_gram47_left_eq box11104_14_gram47_right_eq box11104_14_gram48_checked box11104_14_gram49_checked

private def box11104_14_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_14_gram46_right.bind (run row11104Orientation.signs 17 0x8490a197914390626031a7b9976493649264b2737463546372634263716361436043))).map Grid.toRows)
private def box11104_14_gram50_run0 : Option (Grid 12) := box11104_14_gram50_run0Rows.map Grid.ofRows
private theorem box11104_14_gram50_run0_eq : (box11104_14_gram46_right.bind (run row11104Orientation.signs 17 0x8490a197914390626031a7b9976493649264b2737463546372634263716361436043)) = box11104_14_gram50_run0 := by decide +kernel

private theorem box11104_14_gram50_run : box11104_14_gram46_right.bind (run row11104Orientation.signs 17 0x8490a197914390626031a7b9976493649264b2737463546372634263716361436043) = box11104_14_gram50_run0 :=
  box11104_14_gram50_run0_eq

private def box11104_14_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_14_gram50_run0 0 0 3 4 (76771866361946) false).map Grid.toRows)
private def box11104_14_gram50_left : Option (Grid 12) := box11104_14_gram50_leftRows.map Grid.ofRows
private theorem box11104_14_gram50_left_eq : splitChild? row11104Orientation.signs box11104_14_gram50_run0 0 0 3 4 (76771866361946) false = box11104_14_gram50_left := by decide +kernel

private def box11104_14_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_14_gram50_run0 0 0 3 4 (76771866361946) true).map Grid.toRows)
private def box11104_14_gram50_right : Option (Grid 12) := box11104_14_gram50_rightRows.map Grid.ofRows
private theorem box11104_14_gram50_right_eq : splitChild? row11104Orientation.signs box11104_14_gram50_run0 0 0 3 4 (76771866361946) true = box11104_14_gram50_right := by decide +kernel

private def box11104_14_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_14_gram50_left.bind (run row11104Orientation.signs 32 0x75a4a76454a3a7b2a372a342a7b9b297b285a274a964b57375637263a653a253824365325432a3418490a3403240a7b9b397a197a09775a4a674a274a7649764936492647463726342637063a65391439043804365325432a34140313240))).map Grid.toRows)
private def box11104_14_gram51_run0 : Option (Grid 12) := box11104_14_gram51_run0Rows.map Grid.ofRows
private theorem box11104_14_gram51_run0_eq : (box11104_14_gram50_left.bind (run row11104Orientation.signs 32 0x75a4a76454a3a7b2a372a342a7b9b297b285a274a964b57375637263a653a253824365325432a3418490a3403240a7b9b397a197a09775a4a674a274a7649764936492647463726342637063a65391439043804365325432a34140313240)) = box11104_14_gram51_run0 := by decide +kernel

private def box11104_14_gram51_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_14_gram51_run0.bind (run row11104Orientation.signs 15 0x75a4a76454a3a7b2a372a342a7b9b297b285a274a964b57375637263a653))).map Grid.toRows)
private def box11104_14_gram51_run32 : Option (Grid 12) := box11104_14_gram51_run32Rows.map Grid.ofRows
private theorem box11104_14_gram51_run32_eq : (box11104_14_gram51_run0.bind (run row11104Orientation.signs 15 0x75a4a76454a3a7b2a372a342a7b9b297b285a274a964b57375637263a653)) = box11104_14_gram51_run32 := by decide +kernel

private theorem box11104_14_gram51_run : box11104_14_gram50_left.bind (run row11104Orientation.signs 47 0x75a4a76454a3a7b2a372a342a7b9b297b285a274a964b57375637263a653a253824365325432a3418490a3403240a7b9b397a197a09775a4a674a274a7649764936492647463726342637063a65391439043804365325432a34140313240) = box11104_14_gram51_run32 :=
  run_from_eq row11104Orientation.signs 32 15 0x75a4a76454a3a7b2a372a342a7b9b297b285a274a964b57375637263a653a253824365325432a3418490a3403240a7b9b397a197a09775a4a674a274a7649764936492647463726342637063a65391439043804365325432a34140313240 box11104_14_gram51_run0_eq (box11104_14_gram51_run32_eq)

def box11104_14_gram51 : Tree 12 := .close 47 0x75a4a76454a3a7b2a372a342a7b9b297b285a274a964b57375637263a653a253824365325432a3418490a3403240a7b9b397a197a09775a4a674a274a7649764936492647463726342637063a65391439043804365325432a34140313240
private theorem box11104_14_gram51_checked : box11104_14_gram51.checkToFrom row11104Orientation.signs (fun _ => false) box11104_14_gram50_left = true :=
  Tree.checkToFrom_close_eq box11104_14_gram51_run (by decide +kernel)

private def box11104_14_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_14_gram50_right.bind (run row11104Orientation.signs 32 0x74b2b4a2b472b480b297b285a2749264b573756372634263a25382438043a3418490b5403240a7b9b497b397a197b097a27497649364b07374634263716370636143904380436043504365324031))).map Grid.toRows)
private def box11104_14_gram52_run0 : Option (Grid 12) := box11104_14_gram52_run0Rows.map Grid.ofRows
private theorem box11104_14_gram52_run0_eq : (box11104_14_gram50_right.bind (run row11104Orientation.signs 32 0x74b2b4a2b472b480b297b285a2749264b573756372634263a25382438043a3418490b5403240a7b9b497b397a197b097a27497649364b07374634263716370636143904380436043504365324031)) = box11104_14_gram52_run0 := by decide +kernel

private def box11104_14_gram52_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_14_gram52_run0.bind (run row11104Orientation.signs 7 0x74b2b4a2b472b480b297b285a274))).map Grid.toRows)
private def box11104_14_gram52_run32 : Option (Grid 12) := box11104_14_gram52_run32Rows.map Grid.ofRows
private theorem box11104_14_gram52_run32_eq : (box11104_14_gram52_run0.bind (run row11104Orientation.signs 7 0x74b2b4a2b472b480b297b285a274)) = box11104_14_gram52_run32 := by decide +kernel

private theorem box11104_14_gram52_run : box11104_14_gram50_right.bind (run row11104Orientation.signs 39 0x74b2b4a2b472b480b297b285a2749264b573756372634263a25382438043a3418490b5403240a7b9b497b397a197b097a27497649364b07374634263716370636143904380436043504365324031) = box11104_14_gram52_run32 :=
  run_from_eq row11104Orientation.signs 32 7 0x74b2b4a2b472b480b297b285a2749264b573756372634263a25382438043a3418490b5403240a7b9b497b397a197b097a27497649364b07374634263716370636143904380436043504365324031 box11104_14_gram52_run0_eq (box11104_14_gram52_run32_eq)

def box11104_14_gram52 : Tree 12 := .close 39 0x74b2b4a2b472b480b297b285a2749264b573756372634263a25382438043a3418490b5403240a7b9b497b397a197b097a27497649364b07374634263716370636143904380436043504365324031
private theorem box11104_14_gram52_checked : box11104_14_gram52.checkToFrom row11104Orientation.signs (fun _ => false) box11104_14_gram50_right = true :=
  Tree.checkToFrom_close_eq box11104_14_gram52_run (by decide +kernel)

def box11104_14_gram50 : Tree 12 := .split 17 0x8490a197914390626031a7b9976493649264b2737463546372634263716361436043 3 4 (76771866361946) box11104_14_gram51 box11104_14_gram52
private theorem box11104_14_gram50_checked : box11104_14_gram50.checkToFrom row11104Orientation.signs (fun _ => false) box11104_14_gram46_right = true :=
  Tree.checkToFrom_split_eq box11104_14_gram50_run box11104_14_gram50_left_eq box11104_14_gram50_right_eq box11104_14_gram51_checked box11104_14_gram52_checked

def box11104_14_gram46 : Tree 12 := .split 15 0x7532756132407430b3979364516370639243614360437562653240313240 3 6 (59672527448499) box11104_14_gram47 box11104_14_gram50
private theorem box11104_14_gram46_checked : box11104_14_gram46.checkToFrom row11104Orientation.signs (fun _ => false) box11104_14_gram45_left = true :=
  Tree.checkToFrom_split_eq box11104_14_gram46_run box11104_14_gram46_left_eq box11104_14_gram46_right_eq box11104_14_gram47_checked box11104_14_gram50_checked

private def box11104_14_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_14_gram45_right.bind (run row11104Orientation.signs 23 0x3240b39742638043849080438490904390627532324093649264a254546342639243604375626532603240313240))).map Grid.toRows)
private def box11104_14_gram53_run0 : Option (Grid 12) := box11104_14_gram53_run0Rows.map Grid.ofRows
private theorem box11104_14_gram53_run0_eq : (box11104_14_gram45_right.bind (run row11104Orientation.signs 23 0x3240b39742638043849080438490904390627532324093649264a254546342639243604375626532603240313240)) = box11104_14_gram53_run0 := by decide +kernel

private theorem box11104_14_gram53_run : box11104_14_gram45_right.bind (run row11104Orientation.signs 23 0x3240b39742638043849080438490904390627532324093649264a254546342639243604375626532603240313240) = box11104_14_gram53_run0 :=
  box11104_14_gram53_run0_eq

private def box11104_14_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_14_gram53_run0 0 0 3 6 (59672527448499) false).map Grid.toRows)
private def box11104_14_gram53_left : Option (Grid 12) := box11104_14_gram53_leftRows.map Grid.ofRows
private theorem box11104_14_gram53_left_eq : splitChild? row11104Orientation.signs box11104_14_gram53_run0 0 0 3 6 (59672527448499) false = box11104_14_gram53_left := by decide +kernel

private def box11104_14_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_14_gram53_run0 0 0 3 6 (59672527448499) true).map Grid.toRows)
private def box11104_14_gram53_right : Option (Grid 12) := box11104_14_gram53_rightRows.map Grid.ofRows
private theorem box11104_14_gram53_right_eq : splitChild? row11104Orientation.signs box11104_14_gram53_run0 0 0 3 6 (59672527448499) true = box11104_14_gram53_right := by decide +kernel

private def box11104_14_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_14_gram53_left.bind (run row11104Orientation.signs 32 0xa2539062a3418490b397b297a197a6743240a7b997649264b2737463426391439062743260313240b5a9b397a097956493649264546372634263614360436532))).map Grid.toRows)
private def box11104_14_gram54_run0 : Option (Grid 12) := box11104_14_gram54_run0Rows.map Grid.ofRows
private theorem box11104_14_gram54_run0_eq : (box11104_14_gram53_left.bind (run row11104Orientation.signs 32 0xa2539062a3418490b397b297a197a6743240a7b997649264b2737463426391439062743260313240b5a9b397a097956493649264546372634263614360436532)) = box11104_14_gram54_run0 := by decide +kernel

private theorem box11104_14_gram54_run : box11104_14_gram53_left.bind (run row11104Orientation.signs 32 0xa2539062a3418490b397b297a197a6743240a7b997649264b2737463426391439062743260313240b5a9b397a097956493649264546372634263614360436532) = box11104_14_gram54_run0 :=
  box11104_14_gram54_run0_eq

private def box11104_14_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_14_gram54_run0 0 0 3 4 (95969268003241) false).map Grid.toRows)
private def box11104_14_gram54_left : Option (Grid 12) := box11104_14_gram54_leftRows.map Grid.ofRows
private theorem box11104_14_gram54_left_eq : splitChild? row11104Orientation.signs box11104_14_gram54_run0 0 0 3 4 (95969268003241) false = box11104_14_gram54_left := by decide +kernel

private def box11104_14_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_14_gram54_run0 0 0 3 4 (95969268003241) true).map Grid.toRows)
private def box11104_14_gram54_right : Option (Grid 12) := box11104_14_gram54_rightRows.map Grid.ofRows
private theorem box11104_14_gram54_right_eq : splitChild? row11104Orientation.signs box11104_14_gram54_run0 0 0 3 4 (95969268003241) true = box11104_14_gram54_right := by decide +kernel

private def box11104_14_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_14_gram54_left.bind (run row11104Orientation.signs 32 0xb2a5a285b5a4b274a274726342638243a7b274b2b4a2b4728490a8403240542054baa7b950b8b297b097a097b285b0a4a274a9649264b573756372634263a653a253824390438043b3a29062a0426532a34160318490b480a340324075baa7b9b0a9b297a197b097a097b285a674a274a964a764976493649264b57375637463726342637063a653a25382436143904380436043b042a0426532a34140313240))).map Grid.toRows)
private def box11104_14_gram55_run0 : Option (Grid 12) := box11104_14_gram55_run0Rows.map Grid.ofRows
private theorem box11104_14_gram55_run0_eq : (box11104_14_gram54_left.bind (run row11104Orientation.signs 32 0xb2a5a285b5a4b274a274726342638243a7b274b2b4a2b4728490a8403240542054baa7b950b8b297b097a097b285b0a4a274a9649264b573756372634263a653a253824390438043b3a29062a0426532a34160318490b480a340324075baa7b9b0a9b297a197b097a097b285a674a274a964a764976493649264b57375637463726342637063a653a25382436143904380436043b042a0426532a34140313240)) = box11104_14_gram55_run0 := by decide +kernel

private def box11104_14_gram55_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_14_gram55_run0.bind (run row11104Orientation.signs 32 0xb2a5a285b5a4b274a274726342638243a7b274b2b4a2b4728490a8403240542054baa7b950b8b297b097a097b285b0a4a274a9649264b573756372634263a653a253824390438043b3a29062a0426532a34160318490b480a340324075baa7b9))).map Grid.toRows)
private def box11104_14_gram55_run32 : Option (Grid 12) := box11104_14_gram55_run32Rows.map Grid.ofRows
private theorem box11104_14_gram55_run32_eq : (box11104_14_gram55_run0.bind (run row11104Orientation.signs 32 0xb2a5a285b5a4b274a274726342638243a7b274b2b4a2b4728490a8403240542054baa7b950b8b297b097a097b285b0a4a274a9649264b573756372634263a653a253824390438043b3a29062a0426532a34160318490b480a340324075baa7b9)) = box11104_14_gram55_run32 := by decide +kernel

private def box11104_14_gram55_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_14_gram55_run32.bind (run row11104Orientation.signs 16 0xb2a5a285b5a4b274a274726342638243a7b274b2b4a2b4728490a84032405420))).map Grid.toRows)
private def box11104_14_gram55_run64 : Option (Grid 12) := box11104_14_gram55_run64Rows.map Grid.ofRows
private theorem box11104_14_gram55_run64_eq : (box11104_14_gram55_run32.bind (run row11104Orientation.signs 16 0xb2a5a285b5a4b274a274726342638243a7b274b2b4a2b4728490a84032405420)) = box11104_14_gram55_run64 := by decide +kernel

private theorem box11104_14_gram55_run : box11104_14_gram54_left.bind (run row11104Orientation.signs 80 0xb2a5a285b5a4b274a274726342638243a7b274b2b4a2b4728490a8403240542054baa7b950b8b297b097a097b285b0a4a274a9649264b573756372634263a653a253824390438043b3a29062a0426532a34160318490b480a340324075baa7b9b0a9b297a197b097a097b285a674a274a964a764976493649264b57375637463726342637063a653a25382436143904380436043b042a0426532a34140313240) = box11104_14_gram55_run64 :=
  run_from_eq row11104Orientation.signs 32 48 0xb2a5a285b5a4b274a274726342638243a7b274b2b4a2b4728490a8403240542054baa7b950b8b297b097a097b285b0a4a274a9649264b573756372634263a653a253824390438043b3a29062a0426532a34160318490b480a340324075baa7b9b0a9b297a197b097a097b285a674a274a964a764976493649264b57375637463726342637063a653a25382436143904380436043b042a0426532a34140313240 box11104_14_gram55_run0_eq (run_from_eq row11104Orientation.signs 32 16 0xb2a5a285b5a4b274a274726342638243a7b274b2b4a2b4728490a8403240542054baa7b950b8b297b097a097b285b0a4a274a9649264b573756372634263a653a253824390438043b3a29062a0426532a34160318490b480a340324075baa7b9 box11104_14_gram55_run32_eq (box11104_14_gram55_run64_eq))

def box11104_14_gram55 : Tree 12 := .close 80 0xb2a5a285b5a4b274a274726342638243a7b274b2b4a2b4728490a8403240542054baa7b950b8b297b097a097b285b0a4a274a9649264b573756372634263a653a253824390438043b3a29062a0426532a34160318490b480a340324075baa7b9b0a9b297a197b097a097b285a674a274a964a764976493649264b57375637463726342637063a653a25382436143904380436043b042a0426532a34140313240
private theorem box11104_14_gram55_checked : box11104_14_gram55.checkToFrom row11104Orientation.signs (fun _ => false) box11104_14_gram54_left = true :=
  Tree.checkToFrom_close_eq box11104_14_gram55_run (by decide +kernel)

private def box11104_14_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_14_gram54_right.bind (run row11104Orientation.signs 32 0xb2a3a3b2b3723240b376b685b285b274a274b673b573756372634263a25386438243b4a2b3a26532a3418490b480a340324075baa7b9b0a9b297a197b097a097b285a96497649264b573756384637463726342637063a253a64382438043b042a042a732a3414031a3403240))).map Grid.toRows)
private def box11104_14_gram56_run0 : Option (Grid 12) := box11104_14_gram56_run0Rows.map Grid.ofRows
private theorem box11104_14_gram56_run0_eq : (box11104_14_gram54_right.bind (run row11104Orientation.signs 32 0xb2a3a3b2b3723240b376b685b285b274a274b673b573756372634263a25386438243b4a2b3a26532a3418490b480a340324075baa7b9b0a9b297a197b097a097b285a96497649264b573756384637463726342637063a253a64382438043b042a042a732a3414031a3403240)) = box11104_14_gram56_run0 := by decide +kernel

private def box11104_14_gram56_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_14_gram56_run0.bind (run row11104Orientation.signs 22 0xb2a3a3b2b3723240b376b685b285b274a274b673b573756372634263a25386438243b4a2b3a26532a3418490))).map Grid.toRows)
private def box11104_14_gram56_run32 : Option (Grid 12) := box11104_14_gram56_run32Rows.map Grid.ofRows
private theorem box11104_14_gram56_run32_eq : (box11104_14_gram56_run0.bind (run row11104Orientation.signs 22 0xb2a3a3b2b3723240b376b685b285b274a274b673b573756372634263a25386438243b4a2b3a26532a3418490)) = box11104_14_gram56_run32 := by decide +kernel

private theorem box11104_14_gram56_run : box11104_14_gram54_right.bind (run row11104Orientation.signs 54 0xb2a3a3b2b3723240b376b685b285b274a274b673b573756372634263a25386438243b4a2b3a26532a3418490b480a340324075baa7b9b0a9b297a197b097a097b285a96497649264b573756384637463726342637063a253a64382438043b042a042a732a3414031a3403240) = box11104_14_gram56_run32 :=
  run_from_eq row11104Orientation.signs 32 22 0xb2a3a3b2b3723240b376b685b285b274a274b673b573756372634263a25386438243b4a2b3a26532a3418490b480a340324075baa7b9b0a9b297a197b097a097b285a96497649264b573756384637463726342637063a253a64382438043b042a042a732a3414031a3403240 box11104_14_gram56_run0_eq (box11104_14_gram56_run32_eq)

def box11104_14_gram56 : Tree 12 := .close 54 0xb2a3a3b2b3723240b376b685b285b274a274b673b573756372634263a25386438243b4a2b3a26532a3418490b480a340324075baa7b9b0a9b297a197b097a097b285a96497649264b573756384637463726342637063a253a64382438043b042a042a732a3414031a3403240
private theorem box11104_14_gram56_checked : box11104_14_gram56.checkToFrom row11104Orientation.signs (fun _ => false) box11104_14_gram54_right = true :=
  Tree.checkToFrom_close_eq box11104_14_gram56_run (by decide +kernel)

def box11104_14_gram54 : Tree 12 := .split 32 0xa2539062a3418490b397b297a197a6743240a7b997649264b2737463426391439062743260313240b5a9b397a097956493649264546372634263614360436532 3 4 (95969268003241) box11104_14_gram55 box11104_14_gram56
private theorem box11104_14_gram54_checked : box11104_14_gram54.checkToFrom row11104Orientation.signs (fun _ => false) box11104_14_gram53_left = true :=
  Tree.checkToFrom_split_eq box11104_14_gram54_run box11104_14_gram54_left_eq box11104_14_gram54_right_eq box11104_14_gram55_checked box11104_14_gram56_checked

private def box11104_14_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_14_gram53_right.bind (run row11104Orientation.signs 32 0xb2a3a243a3b2b372b376b685b285b673b573756386438243b3a28490a340824075b8b297a097b2857263426370638753a25382438043906260426532a3418490b5403240a7b9a197b09797649264b273b07375637463726342637063914390438043746293629062604250426532b48032409364926487638463546372634263))).map Grid.toRows)
private def box11104_14_gram57_run0 : Option (Grid 12) := box11104_14_gram57_run0Rows.map Grid.ofRows
private theorem box11104_14_gram57_run0_eq : (box11104_14_gram53_right.bind (run row11104Orientation.signs 32 0xb2a3a243a3b2b372b376b685b285b673b573756386438243b3a28490a340824075b8b297a097b2857263426370638753a25382438043906260426532a3418490b5403240a7b9a197b09797649264b273b07375637463726342637063914390438043746293629062604250426532b48032409364926487638463546372634263)) = box11104_14_gram57_run0 := by decide +kernel

private def box11104_14_gram57_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_14_gram57_run0.bind (run row11104Orientation.signs 32 0xb2a3a243a3b2b372b376b685b285b673b573756386438243b3a28490a340824075b8b297a097b2857263426370638753a25382438043906260426532a3418490))).map Grid.toRows)
private def box11104_14_gram57_run32 : Option (Grid 12) := box11104_14_gram57_run32Rows.map Grid.ofRows
private theorem box11104_14_gram57_run32_eq : (box11104_14_gram57_run0.bind (run row11104Orientation.signs 32 0xb2a3a243a3b2b372b376b685b285b673b573756386438243b3a28490a340824075b8b297a097b2857263426370638753a25382438043906260426532a3418490)) = box11104_14_gram57_run32 := by decide +kernel

private theorem box11104_14_gram57_run : box11104_14_gram53_right.bind (run row11104Orientation.signs 64 0xb2a3a243a3b2b372b376b685b285b673b573756386438243b3a28490a340824075b8b297a097b2857263426370638753a25382438043906260426532a3418490b5403240a7b9a197b09797649264b273b07375637463726342637063914390438043746293629062604250426532b48032409364926487638463546372634263) = box11104_14_gram57_run32 :=
  run_from_eq row11104Orientation.signs 32 32 0xb2a3a243a3b2b372b376b685b285b673b573756386438243b3a28490a340824075b8b297a097b2857263426370638753a25382438043906260426532a3418490b5403240a7b9a197b09797649264b273b07375637463726342637063914390438043746293629062604250426532b48032409364926487638463546372634263 box11104_14_gram57_run0_eq (box11104_14_gram57_run32_eq)

def box11104_14_gram57 : Tree 12 := .close 64 0xb2a3a243a3b2b372b376b685b285b673b573756386438243b3a28490a340824075b8b297a097b2857263426370638753a25382438043906260426532a3418490b5403240a7b9a197b09797649264b273b07375637463726342637063914390438043746293629062604250426532b48032409364926487638463546372634263
private theorem box11104_14_gram57_checked : box11104_14_gram57.checkToFrom row11104Orientation.signs (fun _ => false) box11104_14_gram53_right = true :=
  Tree.checkToFrom_close_eq box11104_14_gram57_run (by decide +kernel)

def box11104_14_gram53 : Tree 12 := .split 23 0x3240b39742638043849080438490904390627532324093649264a254546342639243604375626532603240313240 3 6 (59672527448499) box11104_14_gram54 box11104_14_gram57
private theorem box11104_14_gram53_checked : box11104_14_gram53.checkToFrom row11104Orientation.signs (fun _ => false) box11104_14_gram45_right = true :=
  Tree.checkToFrom_split_eq box11104_14_gram53_run box11104_14_gram53_left_eq box11104_14_gram53_right_eq box11104_14_gram54_checked box11104_14_gram57_checked

def box11104_14_gram45 : Tree 12 := .split 2 0x72639362 3 4 (86370567182594) box11104_14_gram46 box11104_14_gram53
theorem box11104_14_gram45_checked : box11104_14_gram45.checkToFrom row11104Orientation.signs (fun _ => false) box11104_14_gram33_right = true :=
  Tree.checkToFrom_split_eq box11104_14_gram45_run box11104_14_gram45_left_eq box11104_14_gram45_right_eq box11104_14_gram46_checked box11104_14_gram53_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
