module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11104Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11104Box13.Bounds

/-! # Gram checks for row 11104 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box11104_13_gram28_run : box11104_13_gram27_left.bind (run row11104Orientation.signs 0 0x0) = box11104_13_gram27_left :=
  run_from_zero row11104Orientation.signs 0 box11104_13_gram27_left

private def box11104_13_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_13_gram27_left 0 0 3 4 (85743634662212) false).map Grid.toRows)
private def box11104_13_gram28_left : Option (Grid 12) := box11104_13_gram28_leftRows.map Grid.ofRows
private theorem box11104_13_gram28_left_eq : splitChild? row11104Orientation.signs box11104_13_gram27_left 0 0 3 4 (85743634662212) false = box11104_13_gram28_left := by decide +kernel

private def box11104_13_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_13_gram27_left 0 0 3 4 (85743634662212) true).map Grid.toRows)
private def box11104_13_gram28_right : Option (Grid 12) := box11104_13_gram28_rightRows.map Grid.ofRows
private theorem box11104_13_gram28_right_eq : splitChild? row11104Orientation.signs box11104_13_gram27_left 0 0 3 4 (85743634662212) true = box11104_13_gram28_right := by decide +kernel

private def box11104_13_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_13_gram28_left.bind (run row11104Orientation.signs 21 0x849032408043849080438490a0b9a097b0734263914390437430b397936470636043a041904140313240))).map Grid.toRows)
private def box11104_13_gram29_run0 : Option (Grid 12) := box11104_13_gram29_run0Rows.map Grid.ofRows
private theorem box11104_13_gram29_run0_eq : (box11104_13_gram28_left.bind (run row11104Orientation.signs 21 0x849032408043849080438490a0b9a097b0734263914390437430b397936470636043a041904140313240)) = box11104_13_gram29_run0 := by decide +kernel

private theorem box11104_13_gram29_run : box11104_13_gram28_left.bind (run row11104Orientation.signs 21 0x849032408043849080438490a0b9a097b0734263914390437430b397936470636043a041904140313240) = box11104_13_gram29_run0 :=
  box11104_13_gram29_run0_eq

private def box11104_13_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_13_gram29_run0 0 0 3 6 (38153081275441) false).map Grid.toRows)
private def box11104_13_gram29_left : Option (Grid 12) := box11104_13_gram29_leftRows.map Grid.ofRows
private theorem box11104_13_gram29_left_eq : splitChild? row11104Orientation.signs box11104_13_gram29_run0 0 0 3 6 (38153081275441) false = box11104_13_gram29_left := by decide +kernel

private def box11104_13_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_13_gram29_run0 0 0 3 6 (38153081275441) true).map Grid.toRows)
private def box11104_13_gram29_right : Option (Grid 12) := box11104_13_gram29_rightRows.map Grid.ofRows
private theorem box11104_13_gram29_right_eq : splitChild? row11104Orientation.signs box11104_13_gram29_run0 0 0 3 6 (38153081275441) true = box11104_13_gram29_right := by decide +kernel

private def box11104_13_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_13_gram29_left.bind (run row11104Orientation.signs 32 0x21baa1b7b1a7b1a6b276b176a285b6a4b2a4a864a764a164b483726342632163a653a25386438243b6718490a340a7b9a0b9b397b197b097a6749764a364a653653274619341903132407420a36493649164b683b18381736173876374637263426371637063a6538643614360436532a341a340a140))).map Grid.toRows)
private def box11104_13_gram30_run0 : Option (Grid 12) := box11104_13_gram30_run0Rows.map Grid.ofRows
private theorem box11104_13_gram30_run0_eq : (box11104_13_gram29_left.bind (run row11104Orientation.signs 32 0x21baa1b7b1a7b1a6b276b176a285b6a4b2a4a864a764a164b483726342632163a653a25386438243b6718490a340a7b9a0b9b397b197b097a6749764a364a653653274619341903132407420a36493649164b683b18381736173876374637263426371637063a6538643614360436532a341a340a140)) = box11104_13_gram30_run0 := by decide +kernel

private def box11104_13_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_13_gram30_run0.bind (run row11104Orientation.signs 27 0x21baa1b7b1a7b1a6b276b176a285b6a4b2a4a864a764a164b483726342632163a653a25386438243b6718490a340a7b9a0b9b397b197))).map Grid.toRows)
private def box11104_13_gram30_run32 : Option (Grid 12) := box11104_13_gram30_run32Rows.map Grid.ofRows
private theorem box11104_13_gram30_run32_eq : (box11104_13_gram30_run0.bind (run row11104Orientation.signs 27 0x21baa1b7b1a7b1a6b276b176a285b6a4b2a4a864a764a164b483726342632163a653a25386438243b6718490a340a7b9a0b9b397b197)) = box11104_13_gram30_run32 := by decide +kernel

private theorem box11104_13_gram30_run : box11104_13_gram29_left.bind (run row11104Orientation.signs 59 0x21baa1b7b1a7b1a6b276b176a285b6a4b2a4a864a764a164b483726342632163a653a25386438243b6718490a340a7b9a0b9b397b197b097a6749764a364a653653274619341903132407420a36493649164b683b18381736173876374637263426371637063a6538643614360436532a341a340a140) = box11104_13_gram30_run32 :=
  run_from_eq row11104Orientation.signs 32 27 0x21baa1b7b1a7b1a6b276b176a285b6a4b2a4a864a764a164b483726342632163a653a25386438243b6718490a340a7b9a0b9b397b197b097a6749764a364a653653274619341903132407420a36493649164b683b18381736173876374637263426371637063a6538643614360436532a341a340a140 box11104_13_gram30_run0_eq (box11104_13_gram30_run32_eq)

def box11104_13_gram30 : Tree 12 := .close 59 0x21baa1b7b1a7b1a6b276b176a285b6a4b2a4a864a764a164b483726342632163a653a25386438243b6718490a340a7b9a0b9b397b197b097a6749764a364a653653274619341903132407420a36493649164b683b18381736173876374637263426371637063a6538643614360436532a341a340a140
private theorem box11104_13_gram30_checked : box11104_13_gram30.checkToFrom row11104Orientation.signs (fun _ => false) box11104_13_gram29_left = true :=
  Tree.checkToFrom_close_eq box11104_13_gram30_run (by decide +kernel)

private def box11104_13_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_13_gram29_right.bind (run row11104Orientation.signs 32 0x74bab47674a5b6a475a4a7645463a653a3426532b48054baa7b9b0a9a3b7a964a764b573a653a253a342a042a340324075a4a2545463426354baa097a674b573b0737563753265327561a341b4803240a7b9b3979764b07375637463726342635163706360436532))).map Grid.toRows)
private def box11104_13_gram31_run0 : Option (Grid 12) := box11104_13_gram31_run0Rows.map Grid.ofRows
private theorem box11104_13_gram31_run0_eq : (box11104_13_gram29_right.bind (run row11104Orientation.signs 32 0x74bab47674a5b6a475a4a7645463a653a3426532b48054baa7b9b0a9a3b7a964a764b573a653a253a342a042a340324075a4a2545463426354baa097a674b573b0737563753265327561a341b4803240a7b9b3979764b07375637463726342635163706360436532)) = box11104_13_gram31_run0 := by decide +kernel

private def box11104_13_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_13_gram31_run0.bind (run row11104Orientation.signs 20 0x74bab47674a5b6a475a4a7645463a653a3426532b48054baa7b9b0a9a3b7a964a764b573a653a253))).map Grid.toRows)
private def box11104_13_gram31_run32 : Option (Grid 12) := box11104_13_gram31_run32Rows.map Grid.ofRows
private theorem box11104_13_gram31_run32_eq : (box11104_13_gram31_run0.bind (run row11104Orientation.signs 20 0x74bab47674a5b6a475a4a7645463a653a3426532b48054baa7b9b0a9a3b7a964a764b573a653a253)) = box11104_13_gram31_run32 := by decide +kernel

private theorem box11104_13_gram31_run : box11104_13_gram29_right.bind (run row11104Orientation.signs 52 0x74bab47674a5b6a475a4a7645463a653a3426532b48054baa7b9b0a9a3b7a964a764b573a653a253a342a042a340324075a4a2545463426354baa097a674b573b0737563753265327561a341b4803240a7b9b3979764b07375637463726342635163706360436532) = box11104_13_gram31_run32 :=
  run_from_eq row11104Orientation.signs 32 20 0x74bab47674a5b6a475a4a7645463a653a3426532b48054baa7b9b0a9a3b7a964a764b573a653a253a342a042a340324075a4a2545463426354baa097a674b573b0737563753265327561a341b4803240a7b9b3979764b07375637463726342635163706360436532 box11104_13_gram31_run0_eq (box11104_13_gram31_run32_eq)

def box11104_13_gram31 : Tree 12 := .close 52 0x74bab47674a5b6a475a4a7645463a653a3426532b48054baa7b9b0a9a3b7a964a764b573a653a253a342a042a340324075a4a2545463426354baa097a674b573b0737563753265327561a341b4803240a7b9b3979764b07375637463726342635163706360436532
private theorem box11104_13_gram31_checked : box11104_13_gram31.checkToFrom row11104Orientation.signs (fun _ => false) box11104_13_gram29_right = true :=
  Tree.checkToFrom_close_eq box11104_13_gram31_run (by decide +kernel)

def box11104_13_gram29 : Tree 12 := .split 21 0x849032408043849080438490a0b9a097b0734263914390437430b397936470636043a041904140313240 3 6 (38153081275441) box11104_13_gram30 box11104_13_gram31
private theorem box11104_13_gram29_checked : box11104_13_gram29.checkToFrom row11104Orientation.signs (fun _ => false) box11104_13_gram28_left = true :=
  Tree.checkToFrom_split_eq box11104_13_gram29_run box11104_13_gram29_left_eq box11104_13_gram29_right_eq box11104_13_gram30_checked box11104_13_gram31_checked

private def box11104_13_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_13_gram28_right.bind (run row11104Orientation.signs 11 0x80438490b073a24390433240b3979364a34190414031))).map Grid.toRows)
private def box11104_13_gram32_run0 : Option (Grid 12) := box11104_13_gram32_run0Rows.map Grid.ofRows
private theorem box11104_13_gram32_run0_eq : (box11104_13_gram28_right.bind (run row11104Orientation.signs 11 0x80438490b073a24390433240b3979364a34190414031)) = box11104_13_gram32_run0 := by decide +kernel

private theorem box11104_13_gram32_run : box11104_13_gram28_right.bind (run row11104Orientation.signs 11 0x80438490b073a24390433240b3979364a34190414031) = box11104_13_gram32_run0 :=
  box11104_13_gram32_run0_eq

private def box11104_13_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_13_gram32_run0 0 0 3 6 (38153081275441) false).map Grid.toRows)
private def box11104_13_gram32_left : Option (Grid 12) := box11104_13_gram32_leftRows.map Grid.ofRows
private theorem box11104_13_gram32_left_eq : splitChild? row11104Orientation.signs box11104_13_gram32_run0 0 0 3 6 (38153081275441) false = box11104_13_gram32_left := by decide +kernel

private def box11104_13_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_13_gram32_run0 0 0 3 6 (38153081275441) true).map Grid.toRows)
private def box11104_13_gram32_right : Option (Grid 12) := box11104_13_gram32_rightRows.map Grid.ofRows
private theorem box11104_13_gram32_right_eq : splitChild? row11104Orientation.signs box11104_13_gram32_run0 0 0 3 6 (38153081275441) true = box11104_13_gram32_right := by decide +kernel

private def box11104_13_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_13_gram32_left.bind (run row11104Orientation.signs 2 0x63416173))).map Grid.toRows)
private def box11104_13_gram33_run0 : Option (Grid 12) := box11104_13_gram33_run0Rows.map Grid.ofRows
private theorem box11104_13_gram33_run0_eq : (box11104_13_gram32_left.bind (run row11104Orientation.signs 2 0x63416173)) = box11104_13_gram33_run0 := by decide +kernel

private theorem box11104_13_gram33_run : box11104_13_gram32_left.bind (run row11104Orientation.signs 2 0x63416173) = box11104_13_gram33_run0 :=
  box11104_13_gram33_run0_eq

def box11104_13_gram33 : Tree 12 := .close 2 0x63416173
private theorem box11104_13_gram33_checked : box11104_13_gram33.checkToFrom row11104Orientation.signs (fun _ => false) box11104_13_gram32_left = true :=
  Tree.checkToFrom_close_eq box11104_13_gram33_run (by decide +kernel)

private def box11104_13_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_13_gram32_right.bind (run row11104Orientation.signs 22 0x8490a0979264a197426391439062753260327561324074309364926475637263426351637063924360436532))).map Grid.toRows)
private def box11104_13_gram34_run0 : Option (Grid 12) := box11104_13_gram34_run0Rows.map Grid.ofRows
private theorem box11104_13_gram34_run0_eq : (box11104_13_gram32_right.bind (run row11104Orientation.signs 22 0x8490a0979264a197426391439062753260327561324074309364926475637263426351637063924360436532)) = box11104_13_gram34_run0 := by decide +kernel

private theorem box11104_13_gram34_run : box11104_13_gram32_right.bind (run row11104Orientation.signs 22 0x8490a0979264a197426391439062753260327561324074309364926475637263426351637063924360436532) = box11104_13_gram34_run0 :=
  box11104_13_gram34_run0_eq

private def box11104_13_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_13_gram34_run0 0 0 3 4 (95420525088859) false).map Grid.toRows)
private def box11104_13_gram34_left : Option (Grid 12) := box11104_13_gram34_leftRows.map Grid.ofRows
private theorem box11104_13_gram34_left_eq : splitChild? row11104Orientation.signs box11104_13_gram34_run0 0 0 3 4 (95420525088859) false = box11104_13_gram34_left := by decide +kernel

private def box11104_13_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_13_gram34_run0 0 0 3 4 (95420525088859) true).map Grid.toRows)
private def box11104_13_gram34_right : Option (Grid 12) := box11104_13_gram34_rightRows.map Grid.ofRows
private theorem box11104_13_gram34_right_eq : splitChild? row11104Orientation.signs box11104_13_gram34_run0 0 0 3 4 (95420525088859) true = box11104_13_gram34_right := by decide +kernel

private def box11104_13_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_13_gram34_left.bind (run row11104Orientation.signs 32 0x74b574a5b4757465b5a475a4b574a76475635463a653b4a2a3426532b480324075ba54baa7b9b0a9b297b097a964a7649264b573756372634263a653a2539043a342a04265328490b480324075baa7b9b397b097b285a674a76497649364b573b2737563746342637063a653a253824390438043604390626532a3414031a3403240))).map Grid.toRows)
private def box11104_13_gram35_run0 : Option (Grid 12) := box11104_13_gram35_run0Rows.map Grid.ofRows
private theorem box11104_13_gram35_run0_eq : (box11104_13_gram34_left.bind (run row11104Orientation.signs 32 0x74b574a5b4757465b5a475a4b574a76475635463a653b4a2a3426532b480324075ba54baa7b9b0a9b297b097a964a7649264b573756372634263a653a2539043a342a04265328490b480324075baa7b9b397b097b285a674a76497649364b573b2737563746342637063a653a253824390438043604390626532a3414031a3403240)) = box11104_13_gram35_run0 := by decide +kernel

private def box11104_13_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_13_gram35_run0.bind (run row11104Orientation.signs 32 0x74b574a5b4757465b5a475a4b574a76475635463a653b4a2a3426532b480324075ba54baa7b9b0a9b297b097a964a7649264b573756372634263a653a2539043a342))).map Grid.toRows)
private def box11104_13_gram35_run32 : Option (Grid 12) := box11104_13_gram35_run32Rows.map Grid.ofRows
private theorem box11104_13_gram35_run32_eq : (box11104_13_gram35_run0.bind (run row11104Orientation.signs 32 0x74b574a5b4757465b5a475a4b574a76475635463a653b4a2a3426532b480324075ba54baa7b9b0a9b297b097a964a7649264b573756372634263a653a2539043a342)) = box11104_13_gram35_run32 := by decide +kernel

private def box11104_13_gram35_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_13_gram35_run32.bind (run row11104Orientation.signs 1 0x74b5))).map Grid.toRows)
private def box11104_13_gram35_run64 : Option (Grid 12) := box11104_13_gram35_run64Rows.map Grid.ofRows
private theorem box11104_13_gram35_run64_eq : (box11104_13_gram35_run32.bind (run row11104Orientation.signs 1 0x74b5)) = box11104_13_gram35_run64 := by decide +kernel

private theorem box11104_13_gram35_run : box11104_13_gram34_left.bind (run row11104Orientation.signs 65 0x74b574a5b4757465b5a475a4b574a76475635463a653b4a2a3426532b480324075ba54baa7b9b0a9b297b097a964a7649264b573756372634263a653a2539043a342a04265328490b480324075baa7b9b397b097b285a674a76497649364b573b2737563746342637063a653a253824390438043604390626532a3414031a3403240) = box11104_13_gram35_run64 :=
  run_from_eq row11104Orientation.signs 32 33 0x74b574a5b4757465b5a475a4b574a76475635463a653b4a2a3426532b480324075ba54baa7b9b0a9b297b097a964a7649264b573756372634263a653a2539043a342a04265328490b480324075baa7b9b397b097b285a674a76497649364b573b2737563746342637063a653a253824390438043604390626532a3414031a3403240 box11104_13_gram35_run0_eq (run_from_eq row11104Orientation.signs 32 1 0x74b574a5b4757465b5a475a4b574a76475635463a653b4a2a3426532b480324075ba54baa7b9b0a9b297b097a964a7649264b573756372634263a653a2539043a342 box11104_13_gram35_run32_eq (box11104_13_gram35_run64_eq))

def box11104_13_gram35 : Tree 12 := .close 65 0x74b574a5b4757465b5a475a4b574a76475635463a653b4a2a3426532b480324075ba54baa7b9b0a9b297b097a964a7649264b573756372634263a653a2539043a342a04265328490b480324075baa7b9b397b097b285a674a76497649364b573b2737563746342637063a653a253824390438043604390626532a3414031a3403240
private theorem box11104_13_gram35_checked : box11104_13_gram35.checkToFrom row11104Orientation.signs (fun _ => false) box11104_13_gram34_left = true :=
  Tree.checkToFrom_close_eq box11104_13_gram35_run (by decide +kernel)

private def box11104_13_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_13_gram34_right.bind (run row11104Orientation.signs 32 0x60b7b6a4b0a4b674a653b4a2a342a042b480b297b097b285b0a4a2538243904380439062a0426532a3418490b48072403240a197b09791749074976493649264b573b27375637463726342637063a2538043604390626032a3414031a3403240))).map Grid.toRows)
private def box11104_13_gram36_run0 : Option (Grid 12) := box11104_13_gram36_run0Rows.map Grid.ofRows
private theorem box11104_13_gram36_run0_eq : (box11104_13_gram34_right.bind (run row11104Orientation.signs 32 0x60b7b6a4b0a4b674a653b4a2a342a042b480b297b097b285b0a4a2538243904380439062a0426532a3418490b48072403240a197b09791749074976493649264b573b27375637463726342637063a2538043604390626032a3414031a3403240)) = box11104_13_gram36_run0 := by decide +kernel

private def box11104_13_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_13_gram36_run0.bind (run row11104Orientation.signs 16 0x60b7b6a4b0a4b674a653b4a2a342a042b480b297b097b285b0a4a25382439043))).map Grid.toRows)
private def box11104_13_gram36_run32 : Option (Grid 12) := box11104_13_gram36_run32Rows.map Grid.ofRows
private theorem box11104_13_gram36_run32_eq : (box11104_13_gram36_run0.bind (run row11104Orientation.signs 16 0x60b7b6a4b0a4b674a653b4a2a342a042b480b297b097b285b0a4a25382439043)) = box11104_13_gram36_run32 := by decide +kernel

private theorem box11104_13_gram36_run : box11104_13_gram34_right.bind (run row11104Orientation.signs 48 0x60b7b6a4b0a4b674a653b4a2a342a042b480b297b097b285b0a4a2538243904380439062a0426532a3418490b48072403240a197b09791749074976493649264b573b27375637463726342637063a2538043604390626032a3414031a3403240) = box11104_13_gram36_run32 :=
  run_from_eq row11104Orientation.signs 32 16 0x60b7b6a4b0a4b674a653b4a2a342a042b480b297b097b285b0a4a2538243904380439062a0426532a3418490b48072403240a197b09791749074976493649264b573b27375637463726342637063a2538043604390626032a3414031a3403240 box11104_13_gram36_run0_eq (box11104_13_gram36_run32_eq)

def box11104_13_gram36 : Tree 12 := .close 48 0x60b7b6a4b0a4b674a653b4a2a342a042b480b297b097b285b0a4a2538243904380439062a0426532a3418490b48072403240a197b09791749074976493649264b573b27375637463726342637063a2538043604390626032a3414031a3403240
private theorem box11104_13_gram36_checked : box11104_13_gram36.checkToFrom row11104Orientation.signs (fun _ => false) box11104_13_gram34_right = true :=
  Tree.checkToFrom_close_eq box11104_13_gram36_run (by decide +kernel)

def box11104_13_gram34 : Tree 12 := .split 22 0x8490a0979264a197426391439062753260327561324074309364926475637263426351637063924360436532 3 4 (95420525088859) box11104_13_gram35 box11104_13_gram36
private theorem box11104_13_gram34_checked : box11104_13_gram34.checkToFrom row11104Orientation.signs (fun _ => false) box11104_13_gram32_right = true :=
  Tree.checkToFrom_split_eq box11104_13_gram34_run box11104_13_gram34_left_eq box11104_13_gram34_right_eq box11104_13_gram35_checked box11104_13_gram36_checked

def box11104_13_gram32 : Tree 12 := .split 11 0x80438490b073a24390433240b3979364a34190414031 3 6 (38153081275441) box11104_13_gram33 box11104_13_gram34
private theorem box11104_13_gram32_checked : box11104_13_gram32.checkToFrom row11104Orientation.signs (fun _ => false) box11104_13_gram28_right = true :=
  Tree.checkToFrom_split_eq box11104_13_gram32_run box11104_13_gram32_left_eq box11104_13_gram32_right_eq box11104_13_gram33_checked box11104_13_gram34_checked

def box11104_13_gram28 : Tree 12 := .split 0 0x0 3 4 (85743634662212) box11104_13_gram29 box11104_13_gram32
theorem box11104_13_gram28_checked : box11104_13_gram28.checkToFrom row11104Orientation.signs (fun _ => false) box11104_13_gram27_left = true :=
  Tree.checkToFrom_split_eq box11104_13_gram28_run box11104_13_gram28_left_eq box11104_13_gram28_right_eq box11104_13_gram29_checked box11104_13_gram32_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
