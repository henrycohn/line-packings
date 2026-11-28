module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30597Box02.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30597Box02.Bounds

/-! # Gram checks for row 30597 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30597_2_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_2_gram0_right.bind (run row30597Orientation.signs 2 0xb1a581a5))).map Grid.toRows)
private def box30597_2_gram26_run0 : Option (Grid 12) := box30597_2_gram26_run0Rows.map Grid.ofRows
private theorem box30597_2_gram26_run0_eq : (box30597_2_gram0_right.bind (run row30597Orientation.signs 2 0xb1a581a5)) = box30597_2_gram26_run0 := by decide +kernel

private theorem box30597_2_gram26_run : box30597_2_gram0_right.bind (run row30597Orientation.signs 2 0xb1a581a5) = box30597_2_gram26_run0 :=
  box30597_2_gram26_run0_eq

private def box30597_2_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_2_gram26_run0 0 0 1 2 (113781962220522) false).map Grid.toRows)
private def box30597_2_gram26_left : Option (Grid 12) := box30597_2_gram26_leftRows.map Grid.ofRows
private theorem box30597_2_gram26_left_eq : splitChild? row30597Orientation.signs box30597_2_gram26_run0 0 0 1 2 (113781962220522) false = box30597_2_gram26_left := by decide +kernel

private def box30597_2_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_2_gram26_run0 0 0 1 2 (113781962220522) true).map Grid.toRows)
private def box30597_2_gram26_right : Option (Grid 12) := box30597_2_gram26_rightRows.map Grid.ofRows
private theorem box30597_2_gram26_right_eq : splitChild? row30597Orientation.signs box30597_2_gram26_run0 0 0 1 2 (113781962220522) true = box30597_2_gram26_right := by decide +kernel

private def box30597_2_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_2_gram26_left.bind (run row30597Orientation.signs 32 0x40b990b7b097b47590759754b761b061b560b16095b7b597b19795b6b5769174976497549654b093b1a25471b36163213270b170b76031609540321090b797647154b093b0627052605296715471b761b36140519541904163215021402163703160914064754275217590759574917497647154b1a27152615270526052547140519541b3215021402163706350532031203210647542752175967471547152705260525471502132704076647521757154715270525471502121757154b1a271525421217571545471217661757154645254717152))).map Grid.toRows)
private def box30597_2_gram27_run0 : Option (Grid 12) := box30597_2_gram27_run0Rows.map Grid.ofRows
private theorem box30597_2_gram27_run0_eq : (box30597_2_gram26_left.bind (run row30597Orientation.signs 32 0x40b990b7b097b47590759754b761b061b560b16095b7b597b19795b6b5769174976497549654b093b1a25471b36163213270b170b76031609540321090b797647154b093b0627052605296715471b761b36140519541904163215021402163703160914064754275217590759574917497647154b1a27152615270526052547140519541b3215021402163706350532031203210647542752175967471547152705260525471502132704076647521757154715270525471502121757154b1a271525421217571545471217661757154645254717152)) = box30597_2_gram27_run0 := by decide +kernel

private def box30597_2_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_2_gram27_run0.bind (run row30597Orientation.signs 32 0x40b990b7b097b47590759754b761b061b560b16095b7b597b19795b6b5769174976497549654b093b1a25471b36163213270b170b76031609540321090b797647154b093b0627052605296715471b761b36140519541904163215021402163703160914064754275217590759574917497647154b1a27152615270526052547140519541b32150214021637063505320312032106475))).map Grid.toRows)
private def box30597_2_gram27_run32 : Option (Grid 12) := box30597_2_gram27_run32Rows.map Grid.ofRows
private theorem box30597_2_gram27_run32_eq : (box30597_2_gram27_run0.bind (run row30597Orientation.signs 32 0x40b990b7b097b47590759754b761b061b560b16095b7b597b19795b6b5769174976497549654b093b1a25471b36163213270b170b76031609540321090b797647154b093b0627052605296715471b761b36140519541904163215021402163703160914064754275217590759574917497647154b1a27152615270526052547140519541b32150214021637063505320312032106475)) = box30597_2_gram27_run32 := by decide +kernel

private def box30597_2_gram27_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_2_gram27_run32.bind (run row30597Orientation.signs 32 0x40b990b7b097b47590759754b761b061b560b16095b7b597b19795b6b5769174976497549654b093b1a25471b36163213270b170b76031609540321090b797647154b093b0627052605296715471b761b36140519541))).map Grid.toRows)
private def box30597_2_gram27_run64 : Option (Grid 12) := box30597_2_gram27_run64Rows.map Grid.ofRows
private theorem box30597_2_gram27_run64_eq : (box30597_2_gram27_run32.bind (run row30597Orientation.signs 32 0x40b990b7b097b47590759754b761b061b560b16095b7b597b19795b6b5769174976497549654b093b1a25471b36163213270b170b76031609540321090b797647154b093b0627052605296715471b761b36140519541)) = box30597_2_gram27_run64 := by decide +kernel

private def box30597_2_gram27_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_2_gram27_run64.bind (run row30597Orientation.signs 11 0x40b990b7b097b47590759754b761b061b560b16095b7))).map Grid.toRows)
private def box30597_2_gram27_run96 : Option (Grid 12) := box30597_2_gram27_run96Rows.map Grid.ofRows
private theorem box30597_2_gram27_run96_eq : (box30597_2_gram27_run64.bind (run row30597Orientation.signs 11 0x40b990b7b097b47590759754b761b061b560b16095b7)) = box30597_2_gram27_run96 := by decide +kernel

private theorem box30597_2_gram27_run : box30597_2_gram26_left.bind (run row30597Orientation.signs 107 0x40b990b7b097b47590759754b761b061b560b16095b7b597b19795b6b5769174976497549654b093b1a25471b36163213270b170b76031609540321090b797647154b093b0627052605296715471b761b36140519541904163215021402163703160914064754275217590759574917497647154b1a27152615270526052547140519541b3215021402163706350532031203210647542752175967471547152705260525471502132704076647521757154715270525471502121757154b1a271525421217571545471217661757154645254717152) = box30597_2_gram27_run96 :=
  run_from_eq row30597Orientation.signs 32 75 0x40b990b7b097b47590759754b761b061b560b16095b7b597b19795b6b5769174976497549654b093b1a25471b36163213270b170b76031609540321090b797647154b093b0627052605296715471b761b36140519541904163215021402163703160914064754275217590759574917497647154b1a27152615270526052547140519541b3215021402163706350532031203210647542752175967471547152705260525471502132704076647521757154715270525471502121757154b1a271525421217571545471217661757154645254717152 box30597_2_gram27_run0_eq (run_from_eq row30597Orientation.signs 32 43 0x40b990b7b097b47590759754b761b061b560b16095b7b597b19795b6b5769174976497549654b093b1a25471b36163213270b170b76031609540321090b797647154b093b0627052605296715471b761b36140519541904163215021402163703160914064754275217590759574917497647154b1a27152615270526052547140519541b32150214021637063505320312032106475 box30597_2_gram27_run32_eq (run_from_eq row30597Orientation.signs 32 11 0x40b990b7b097b47590759754b761b061b560b16095b7b597b19795b6b5769174976497549654b093b1a25471b36163213270b170b76031609540321090b797647154b093b0627052605296715471b761b36140519541 box30597_2_gram27_run64_eq (box30597_2_gram27_run96_eq)))

def box30597_2_gram27 : Tree 12 := .close 107 0x40b990b7b097b47590759754b761b061b560b16095b7b597b19795b6b5769174976497549654b093b1a25471b36163213270b170b76031609540321090b797647154b093b0627052605296715471b761b36140519541904163215021402163703160914064754275217590759574917497647154b1a27152615270526052547140519541b3215021402163706350532031203210647542752175967471547152705260525471502132704076647521757154715270525471502121757154b1a271525421217571545471217661757154645254717152
private theorem box30597_2_gram27_checked : box30597_2_gram27.checkToFrom row30597Orientation.signs (fun _ => false) box30597_2_gram26_left = true :=
  Tree.checkToFrom_close_eq box30597_2_gram27_run (by decide +kernel)

private def box30597_2_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_2_gram26_right.bind (run row30597Orientation.signs 1 0x3210))).map Grid.toRows)
private def box30597_2_gram28_run0 : Option (Grid 12) := box30597_2_gram28_run0Rows.map Grid.ofRows
private theorem box30597_2_gram28_run0_eq : (box30597_2_gram26_right.bind (run row30597Orientation.signs 1 0x3210)) = box30597_2_gram28_run0 := by decide +kernel

private theorem box30597_2_gram28_run : box30597_2_gram26_right.bind (run row30597Orientation.signs 1 0x3210) = box30597_2_gram28_run0 :=
  box30597_2_gram28_run0_eq

private def box30597_2_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_2_gram28_run0 0 0 1 10 (164613921528861) false).map Grid.toRows)
private def box30597_2_gram28_left : Option (Grid 12) := box30597_2_gram28_leftRows.map Grid.ofRows
private theorem box30597_2_gram28_left_eq : splitChild? row30597Orientation.signs box30597_2_gram28_run0 0 0 1 10 (164613921528861) false = box30597_2_gram28_left := by decide +kernel

private def box30597_2_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_2_gram28_run0 0 0 1 10 (164613921528861) true).map Grid.toRows)
private def box30597_2_gram28_right : Option (Grid 12) := box30597_2_gram28_rightRows.map Grid.ofRows
private theorem box30597_2_gram28_right_eq : splitChild? row30597Orientation.signs box30597_2_gram28_run0 0 0 1 10 (164613921528861) true = box30597_2_gram28_right := by decide +kernel

private theorem box30597_2_gram29_run : box30597_2_gram28_left.bind (run row30597Orientation.signs 0 0x0) = box30597_2_gram28_left :=
  run_from_zero row30597Orientation.signs 0 box30597_2_gram28_left

private def box30597_2_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_2_gram28_left 0 0 1 2 (147560366800429) false).map Grid.toRows)
private def box30597_2_gram29_left : Option (Grid 12) := box30597_2_gram29_leftRows.map Grid.ofRows
private theorem box30597_2_gram29_left_eq : splitChild? row30597Orientation.signs box30597_2_gram28_left 0 0 1 2 (147560366800429) false = box30597_2_gram29_left := by decide +kernel

private def box30597_2_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_2_gram28_left 0 0 1 2 (147560366800429) true).map Grid.toRows)
private def box30597_2_gram29_right : Option (Grid 12) := box30597_2_gram29_rightRows.map Grid.ofRows
private theorem box30597_2_gram29_right_eq : splitChild? row30597Orientation.signs box30597_2_gram28_left 0 0 1 2 (147560366800429) true = box30597_2_gram29_right := by decide +kernel

private def box30597_2_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_2_gram29_left.bind (run row30597Orientation.signs 4 0x64525471b0627152))).map Grid.toRows)
private def box30597_2_gram30_run0 : Option (Grid 12) := box30597_2_gram30_run0Rows.map Grid.ofRows
private theorem box30597_2_gram30_run0_eq : (box30597_2_gram29_left.bind (run row30597Orientation.signs 4 0x64525471b0627152)) = box30597_2_gram30_run0 := by decide +kernel

private theorem box30597_2_gram30_run : box30597_2_gram29_left.bind (run row30597Orientation.signs 4 0x64525471b0627152) = box30597_2_gram30_run0 :=
  box30597_2_gram30_run0_eq

private def box30597_2_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_2_gram30_run0 0 0 1 10 (144472786863636) false).map Grid.toRows)
private def box30597_2_gram30_left : Option (Grid 12) := box30597_2_gram30_leftRows.map Grid.ofRows
private theorem box30597_2_gram30_left_eq : splitChild? row30597Orientation.signs box30597_2_gram30_run0 0 0 1 10 (144472786863636) false = box30597_2_gram30_left := by decide +kernel

private def box30597_2_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_2_gram30_run0 0 0 1 10 (144472786863636) true).map Grid.toRows)
private def box30597_2_gram30_right : Option (Grid 12) := box30597_2_gram30_rightRows.map Grid.ofRows
private theorem box30597_2_gram30_right_eq : splitChild? row30597Orientation.signs box30597_2_gram30_run0 0 0 1 10 (144472786863636) true = box30597_2_gram30_right := by decide +kernel

private theorem box30597_2_gram31_run : box30597_2_gram30_left.bind (run row30597Orientation.signs 0 0x0) = box30597_2_gram30_left :=
  run_from_zero row30597Orientation.signs 0 box30597_2_gram30_left

private def box30597_2_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_2_gram30_left 0 0 1 2 (130671164510475) false).map Grid.toRows)
private def box30597_2_gram31_left : Option (Grid 12) := box30597_2_gram31_leftRows.map Grid.ofRows
private theorem box30597_2_gram31_left_eq : splitChild? row30597Orientation.signs box30597_2_gram30_left 0 0 1 2 (130671164510475) false = box30597_2_gram31_left := by decide +kernel

private def box30597_2_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_2_gram30_left 0 0 1 2 (130671164510475) true).map Grid.toRows)
private def box30597_2_gram31_right : Option (Grid 12) := box30597_2_gram31_rightRows.map Grid.ofRows
private theorem box30597_2_gram31_right_eq : splitChild? row30597Orientation.signs box30597_2_gram30_left 0 0 1 2 (130671164510475) true = box30597_2_gram31_right := by decide +kernel

private def box30597_2_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_2_gram31_left.bind (run row30597Orientation.signs 27 0xa0b6b093b342904143b991b79764b4a2a421b32131206475427540755471b7613270b1a27152615270526052a451a251a051a6215021))).map Grid.toRows)
private def box30597_2_gram32_run0 : Option (Grid 12) := box30597_2_gram32_run0Rows.map Grid.ofRows
private theorem box30597_2_gram32_run0_eq : (box30597_2_gram31_left.bind (run row30597Orientation.signs 27 0xa0b6b093b342904143b991b79764b4a2a421b32131206475427540755471b7613270b1a27152615270526052a451a251a051a6215021)) = box30597_2_gram32_run0 := by decide +kernel

private theorem box30597_2_gram32_run : box30597_2_gram31_left.bind (run row30597Orientation.signs 27 0xa0b6b093b342904143b991b79764b4a2a421b32131206475427540755471b7613270b1a27152615270526052a451a251a051a6215021) = box30597_2_gram32_run0 :=
  box30597_2_gram32_run0_eq

def box30597_2_gram32 : Tree 12 := .close 27 0xa0b6b093b342904143b991b79764b4a2a421b32131206475427540755471b7613270b1a27152615270526052a451a251a051a6215021
private theorem box30597_2_gram32_checked : box30597_2_gram32.checkToFrom row30597Orientation.signs (fun _ => false) box30597_2_gram31_left = true :=
  Tree.checkToFrom_close_eq box30597_2_gram32_run (by decide +kernel)

private def box30597_2_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_2_gram31_right.bind (run row30597Orientation.signs 21 0x81759764b321312085a74076a475647542755471b761a7513270b1a27152615270526052a25150213210))).map Grid.toRows)
private def box30597_2_gram33_run0 : Option (Grid 12) := box30597_2_gram33_run0Rows.map Grid.ofRows
private theorem box30597_2_gram33_run0_eq : (box30597_2_gram31_right.bind (run row30597Orientation.signs 21 0x81759764b321312085a74076a475647542755471b761a7513270b1a27152615270526052a25150213210)) = box30597_2_gram33_run0 := by decide +kernel

private theorem box30597_2_gram33_run : box30597_2_gram31_right.bind (run row30597Orientation.signs 21 0x81759764b321312085a74076a475647542755471b761a7513270b1a27152615270526052a25150213210) = box30597_2_gram33_run0 :=
  box30597_2_gram33_run0_eq

private def box30597_2_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_2_gram33_run0 0 0 1 10 (134402219531023) false).map Grid.toRows)
private def box30597_2_gram33_left : Option (Grid 12) := box30597_2_gram33_leftRows.map Grid.ofRows
private theorem box30597_2_gram33_left_eq : splitChild? row30597Orientation.signs box30597_2_gram33_run0 0 0 1 10 (134402219531023) false = box30597_2_gram33_left := by decide +kernel

private def box30597_2_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_2_gram33_run0 0 0 1 10 (134402219531023) true).map Grid.toRows)
private def box30597_2_gram33_right : Option (Grid 12) := box30597_2_gram33_rightRows.map Grid.ofRows
private theorem box30597_2_gram33_right_eq : splitChild? row30597Orientation.signs box30597_2_gram33_run0 0 0 1 10 (134402219531023) true = box30597_2_gram33_right := by decide +kernel

private def box30597_2_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_2_gram33_left.bind (run row30597Orientation.signs 12 0x714040b9b093b342b061904143b991b7b4a2b1a2a471a751))).map Grid.toRows)
private def box30597_2_gram34_run0 : Option (Grid 12) := box30597_2_gram34_run0Rows.map Grid.ofRows
private theorem box30597_2_gram34_run0_eq : (box30597_2_gram33_left.bind (run row30597Orientation.signs 12 0x714040b9b093b342b061904143b991b7b4a2b1a2a471a751)) = box30597_2_gram34_run0 := by decide +kernel

private theorem box30597_2_gram34_run : box30597_2_gram33_left.bind (run row30597Orientation.signs 12 0x714040b9b093b342b061904143b991b7b4a2b1a2a471a751) = box30597_2_gram34_run0 :=
  box30597_2_gram34_run0_eq

def box30597_2_gram34 : Tree 12 := .close 12 0x714040b9b093b342b061904143b991b7b4a2b1a2a471a751
private theorem box30597_2_gram34_checked : box30597_2_gram34.checkToFrom row30597Orientation.signs (fun _ => false) box30597_2_gram33_left = true :=
  Tree.checkToFrom_close_eq box30597_2_gram34_run (by decide +kernel)

private def box30597_2_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_2_gram33_right.bind (run row30597Orientation.signs 19 0x714040b990b7b0939083b342b761b06180619041b32143b991b781a7b4a2b1a2a471a751a251))).map Grid.toRows)
private def box30597_2_gram35_run0 : Option (Grid 12) := box30597_2_gram35_run0Rows.map Grid.ofRows
private theorem box30597_2_gram35_run0_eq : (box30597_2_gram33_right.bind (run row30597Orientation.signs 19 0x714040b990b7b0939083b342b761b06180619041b32143b991b781a7b4a2b1a2a471a751a251)) = box30597_2_gram35_run0 := by decide +kernel

private theorem box30597_2_gram35_run : box30597_2_gram33_right.bind (run row30597Orientation.signs 19 0x714040b990b7b0939083b342b761b06180619041b32143b991b781a7b4a2b1a2a471a751a251) = box30597_2_gram35_run0 :=
  box30597_2_gram35_run0_eq

def box30597_2_gram35 : Tree 12 := .close 19 0x714040b990b7b0939083b342b761b06180619041b32143b991b781a7b4a2b1a2a471a751a251
private theorem box30597_2_gram35_checked : box30597_2_gram35.checkToFrom row30597Orientation.signs (fun _ => false) box30597_2_gram33_right = true :=
  Tree.checkToFrom_close_eq box30597_2_gram35_run (by decide +kernel)

def box30597_2_gram33 : Tree 12 := .split 21 0x81759764b321312085a74076a475647542755471b761a7513270b1a27152615270526052a25150213210 1 10 (134402219531023) box30597_2_gram34 box30597_2_gram35
private theorem box30597_2_gram33_checked : box30597_2_gram33.checkToFrom row30597Orientation.signs (fun _ => false) box30597_2_gram31_right = true :=
  Tree.checkToFrom_split_eq box30597_2_gram33_run box30597_2_gram33_left_eq box30597_2_gram33_right_eq box30597_2_gram34_checked box30597_2_gram35_checked

def box30597_2_gram31 : Tree 12 := .split 0 0x0 1 2 (130671164510475) box30597_2_gram32 box30597_2_gram33
private theorem box30597_2_gram31_checked : box30597_2_gram31.checkToFrom row30597Orientation.signs (fun _ => false) box30597_2_gram30_left = true :=
  Tree.checkToFrom_split_eq box30597_2_gram31_run box30597_2_gram31_left_eq box30597_2_gram31_right_eq box30597_2_gram32_checked box30597_2_gram33_checked

private theorem box30597_2_gram36_run : box30597_2_gram30_right.bind (run row30597Orientation.signs 0 0x0) = box30597_2_gram30_right :=
  run_from_zero row30597Orientation.signs 0 box30597_2_gram30_right

private def box30597_2_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_2_gram30_right 0 0 1 2 (130671164510475) false).map Grid.toRows)
private def box30597_2_gram36_left : Option (Grid 12) := box30597_2_gram36_leftRows.map Grid.ofRows
private theorem box30597_2_gram36_left_eq : splitChild? row30597Orientation.signs box30597_2_gram30_right 0 0 1 2 (130671164510475) false = box30597_2_gram36_left := by decide +kernel

private def box30597_2_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_2_gram30_right 0 0 1 2 (130671164510475) true).map Grid.toRows)
private def box30597_2_gram36_right : Option (Grid 12) := box30597_2_gram36_rightRows.map Grid.ofRows
private theorem box30597_2_gram36_right_eq : splitChild? row30597Orientation.signs box30597_2_gram30_right 0 0 1 2 (130671164510475) true = box30597_2_gram36_right := by decide +kernel

private def box30597_2_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_2_gram36_left.bind (run row30597Orientation.signs 32 0xb760b73060ba73a8a0b6b0939041b321a370312073a891b7976432b1a32131204076a67564755471b761b061a7513270b1a27152615270526052a251a051a6215021))).map Grid.toRows)
private def box30597_2_gram37_run0 : Option (Grid 12) := box30597_2_gram37_run0Rows.map Grid.ofRows
private theorem box30597_2_gram37_run0_eq : (box30597_2_gram36_left.bind (run row30597Orientation.signs 32 0xb760b73060ba73a8a0b6b0939041b321a370312073a891b7976432b1a32131204076a67564755471b761b061a7513270b1a27152615270526052a251a051a6215021)) = box30597_2_gram37_run0 := by decide +kernel

private def box30597_2_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_2_gram37_run0.bind (run row30597Orientation.signs 1 0xb760))).map Grid.toRows)
private def box30597_2_gram37_run32 : Option (Grid 12) := box30597_2_gram37_run32Rows.map Grid.ofRows
private theorem box30597_2_gram37_run32_eq : (box30597_2_gram37_run0.bind (run row30597Orientation.signs 1 0xb760)) = box30597_2_gram37_run32 := by decide +kernel

private theorem box30597_2_gram37_run : box30597_2_gram36_left.bind (run row30597Orientation.signs 33 0xb760b73060ba73a8a0b6b0939041b321a370312073a891b7976432b1a32131204076a67564755471b761b061a7513270b1a27152615270526052a251a051a6215021) = box30597_2_gram37_run32 :=
  run_from_eq row30597Orientation.signs 32 1 0xb760b73060ba73a8a0b6b0939041b321a370312073a891b7976432b1a32131204076a67564755471b761b061a7513270b1a27152615270526052a251a051a6215021 box30597_2_gram37_run0_eq (box30597_2_gram37_run32_eq)

def box30597_2_gram37 : Tree 12 := .close 33 0xb760b73060ba73a8a0b6b0939041b321a370312073a891b7976432b1a32131204076a67564755471b761b061a7513270b1a27152615270526052a251a051a6215021
private theorem box30597_2_gram37_checked : box30597_2_gram37.checkToFrom row30597Orientation.signs (fun _ => false) box30597_2_gram36_left = true :=
  Tree.checkToFrom_close_eq box30597_2_gram37_run (by decide +kernel)

private def box30597_2_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_2_gram36_right.bind (run row30597Orientation.signs 28 0x735453707354537073545370976473545370312085a7647554714071b761a751327053104075b1a27152615270526052a251502131203210))).map Grid.toRows)
private def box30597_2_gram38_run0 : Option (Grid 12) := box30597_2_gram38_run0Rows.map Grid.ofRows
private theorem box30597_2_gram38_run0_eq : (box30597_2_gram36_right.bind (run row30597Orientation.signs 28 0x735453707354537073545370976473545370312085a7647554714071b761a751327053104075b1a27152615270526052a251502131203210)) = box30597_2_gram38_run0 := by decide +kernel

private theorem box30597_2_gram38_run : box30597_2_gram36_right.bind (run row30597Orientation.signs 28 0x735453707354537073545370976473545370312085a7647554714071b761a751327053104075b1a27152615270526052a251502131203210) = box30597_2_gram38_run0 :=
  box30597_2_gram38_run0_eq

private def box30597_2_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_2_gram38_run0 0 0 1 10 (154543354196248) false).map Grid.toRows)
private def box30597_2_gram38_left : Option (Grid 12) := box30597_2_gram38_leftRows.map Grid.ofRows
private theorem box30597_2_gram38_left_eq : splitChild? row30597Orientation.signs box30597_2_gram38_run0 0 0 1 10 (154543354196248) false = box30597_2_gram38_left := by decide +kernel

private def box30597_2_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_2_gram38_run0 0 0 1 10 (154543354196248) true).map Grid.toRows)
private def box30597_2_gram38_right : Option (Grid 12) := box30597_2_gram38_rightRows.map Grid.ofRows
private theorem box30597_2_gram38_right_eq : splitChild? row30597Orientation.signs box30597_2_gram38_run0 0 0 1 10 (154543354196248) true = box30597_2_gram38_right := by decide +kernel

private def box30597_2_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_2_gram38_left.bind (run row30597Orientation.signs 19 0xb093908380619041b37091b781a7a7858175b093b761b0619041b32191b785a7b1a2a751a251))).map Grid.toRows)
private def box30597_2_gram39_run0 : Option (Grid 12) := box30597_2_gram39_run0Rows.map Grid.ofRows
private theorem box30597_2_gram39_run0_eq : (box30597_2_gram38_left.bind (run row30597Orientation.signs 19 0xb093908380619041b37091b781a7a7858175b093b761b0619041b32191b785a7b1a2a751a251)) = box30597_2_gram39_run0 := by decide +kernel

private theorem box30597_2_gram39_run : box30597_2_gram38_left.bind (run row30597Orientation.signs 19 0xb093908380619041b37091b781a7a7858175b093b761b0619041b32191b785a7b1a2a751a251) = box30597_2_gram39_run0 :=
  box30597_2_gram39_run0_eq

def box30597_2_gram39 : Tree 12 := .close 19 0xb093908380619041b37091b781a7a7858175b093b761b0619041b32191b785a7b1a2a751a251
private theorem box30597_2_gram39_checked : box30597_2_gram39.checkToFrom row30597Orientation.signs (fun _ => false) box30597_2_gram38_left = true :=
  Tree.checkToFrom_close_eq box30597_2_gram39_run (by decide +kernel)

private def box30597_2_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_2_gram38_right.bind (run row30597Orientation.signs 32 0xa210a0b6a675b0939083a781a68180619041b37091b781a781a5a7857354b09385a1b761b0619041b3215370816091b780a780a681a5a6757354b1a2a751a251a0515370))).map Grid.toRows)
private def box30597_2_gram40_run0 : Option (Grid 12) := box30597_2_gram40_run0Rows.map Grid.ofRows
private theorem box30597_2_gram40_run0_eq : (box30597_2_gram38_right.bind (run row30597Orientation.signs 32 0xa210a0b6a675b0939083a781a68180619041b37091b781a781a5a7857354b09385a1b761b0619041b3215370816091b780a780a681a5a6757354b1a2a751a251a0515370)) = box30597_2_gram40_run0 := by decide +kernel

private def box30597_2_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_2_gram40_run0.bind (run row30597Orientation.signs 2 0xa210a0b6))).map Grid.toRows)
private def box30597_2_gram40_run32 : Option (Grid 12) := box30597_2_gram40_run32Rows.map Grid.ofRows
private theorem box30597_2_gram40_run32_eq : (box30597_2_gram40_run0.bind (run row30597Orientation.signs 2 0xa210a0b6)) = box30597_2_gram40_run32 := by decide +kernel

private theorem box30597_2_gram40_run : box30597_2_gram38_right.bind (run row30597Orientation.signs 34 0xa210a0b6a675b0939083a781a68180619041b37091b781a781a5a7857354b09385a1b761b0619041b3215370816091b780a780a681a5a6757354b1a2a751a251a0515370) = box30597_2_gram40_run32 :=
  run_from_eq row30597Orientation.signs 32 2 0xa210a0b6a675b0939083a781a68180619041b37091b781a781a5a7857354b09385a1b761b0619041b3215370816091b780a780a681a5a6757354b1a2a751a251a0515370 box30597_2_gram40_run0_eq (box30597_2_gram40_run32_eq)

def box30597_2_gram40 : Tree 12 := .close 34 0xa210a0b6a675b0939083a781a68180619041b37091b781a781a5a7857354b09385a1b761b0619041b3215370816091b780a780a681a5a6757354b1a2a751a251a0515370
private theorem box30597_2_gram40_checked : box30597_2_gram40.checkToFrom row30597Orientation.signs (fun _ => false) box30597_2_gram38_right = true :=
  Tree.checkToFrom_close_eq box30597_2_gram40_run (by decide +kernel)

def box30597_2_gram38 : Tree 12 := .split 28 0x735453707354537073545370976473545370312085a7647554714071b761a751327053104075b1a27152615270526052a251502131203210 1 10 (154543354196248) box30597_2_gram39 box30597_2_gram40
private theorem box30597_2_gram38_checked : box30597_2_gram38.checkToFrom row30597Orientation.signs (fun _ => false) box30597_2_gram36_right = true :=
  Tree.checkToFrom_split_eq box30597_2_gram38_run box30597_2_gram38_left_eq box30597_2_gram38_right_eq box30597_2_gram39_checked box30597_2_gram40_checked

def box30597_2_gram36 : Tree 12 := .split 0 0x0 1 2 (130671164510475) box30597_2_gram37 box30597_2_gram38
private theorem box30597_2_gram36_checked : box30597_2_gram36.checkToFrom row30597Orientation.signs (fun _ => false) box30597_2_gram30_right = true :=
  Tree.checkToFrom_split_eq box30597_2_gram36_run box30597_2_gram36_left_eq box30597_2_gram36_right_eq box30597_2_gram37_checked box30597_2_gram38_checked

def box30597_2_gram30 : Tree 12 := .split 4 0x64525471b0627152 1 10 (144472786863636) box30597_2_gram31 box30597_2_gram36
private theorem box30597_2_gram30_checked : box30597_2_gram30.checkToFrom row30597Orientation.signs (fun _ => false) box30597_2_gram29_left = true :=
  Tree.checkToFrom_split_eq box30597_2_gram30_run box30597_2_gram30_left_eq box30597_2_gram30_right_eq box30597_2_gram31_checked box30597_2_gram36_checked

private def box30597_2_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_2_gram29_right.bind (run row30597Orientation.signs 2 0x71523120))).map Grid.toRows)
private def box30597_2_gram41_run0 : Option (Grid 12) := box30597_2_gram41_run0Rows.map Grid.ofRows
private theorem box30597_2_gram41_run0_eq : (box30597_2_gram29_right.bind (run row30597Orientation.signs 2 0x71523120)) = box30597_2_gram41_run0 := by decide +kernel

private theorem box30597_2_gram41_run : box30597_2_gram29_right.bind (run row30597Orientation.signs 2 0x71523120) = box30597_2_gram41_run0 :=
  box30597_2_gram41_run0_eq

private def box30597_2_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_2_gram41_run0 0 0 1 10 (144472786863636) false).map Grid.toRows)
private def box30597_2_gram41_left : Option (Grid 12) := box30597_2_gram41_leftRows.map Grid.ofRows
private theorem box30597_2_gram41_left_eq : splitChild? row30597Orientation.signs box30597_2_gram41_run0 0 0 1 10 (144472786863636) false = box30597_2_gram41_left := by decide +kernel

private def box30597_2_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_2_gram41_run0 0 0 1 10 (144472786863636) true).map Grid.toRows)
private def box30597_2_gram41_right : Option (Grid 12) := box30597_2_gram41_rightRows.map Grid.ofRows
private theorem box30597_2_gram41_right_eq : splitChild? row30597Orientation.signs box30597_2_gram41_run0 0 0 1 10 (144472786863636) true = box30597_2_gram41_right := by decide +kernel

private theorem box30597_2_gram42_run : box30597_2_gram41_left.bind (run row30597Orientation.signs 0 0x0) = box30597_2_gram41_left :=
  run_from_zero row30597Orientation.signs 0 box30597_2_gram41_left

private def box30597_2_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_2_gram41_left 0 0 1 2 (164449569090383) false).map Grid.toRows)
private def box30597_2_gram42_left : Option (Grid 12) := box30597_2_gram42_leftRows.map Grid.ofRows
private theorem box30597_2_gram42_left_eq : splitChild? row30597Orientation.signs box30597_2_gram41_left 0 0 1 2 (164449569090383) false = box30597_2_gram42_left := by decide +kernel

private def box30597_2_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_2_gram41_left 0 0 1 2 (164449569090383) true).map Grid.toRows)
private def box30597_2_gram42_right : Option (Grid 12) := box30597_2_gram42_rightRows.map Grid.ofRows
private theorem box30597_2_gram42_right_eq : splitChild? row30597Orientation.signs box30597_2_gram41_left 0 0 1 2 (164449569090383) true = box30597_2_gram42_right := by decide +kernel

private def box30597_2_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_2_gram42_left.bind (run row30597Orientation.signs 32 0xb13232b1b3713170321031b77385537085ba53a885a7a785b861738085a781a7a785806185ba81a7a785b871867185a781a7a785817585a7b576b761a7515310b1a27152615270526052a2515021))).map Grid.toRows)
private def box30597_2_gram43_run0 : Option (Grid 12) := box30597_2_gram43_run0Rows.map Grid.ofRows
private theorem box30597_2_gram43_run0_eq : (box30597_2_gram42_left.bind (run row30597Orientation.signs 32 0xb13232b1b3713170321031b77385537085ba53a885a7a785b861738085a781a7a785806185ba81a7a785b871867185a781a7a785817585a7b576b761a7515310b1a27152615270526052a2515021)) = box30597_2_gram43_run0 := by decide +kernel

private def box30597_2_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_2_gram43_run0.bind (run row30597Orientation.signs 7 0xb13232b1b3713170321031b77385))).map Grid.toRows)
private def box30597_2_gram43_run32 : Option (Grid 12) := box30597_2_gram43_run32Rows.map Grid.ofRows
private theorem box30597_2_gram43_run32_eq : (box30597_2_gram43_run0.bind (run row30597Orientation.signs 7 0xb13232b1b3713170321031b77385)) = box30597_2_gram43_run32 := by decide +kernel

private theorem box30597_2_gram43_run : box30597_2_gram42_left.bind (run row30597Orientation.signs 39 0xb13232b1b3713170321031b77385537085ba53a885a7a785b861738085a781a7a785806185ba81a7a785b871867185a781a7a785817585a7b576b761a7515310b1a27152615270526052a2515021) = box30597_2_gram43_run32 :=
  run_from_eq row30597Orientation.signs 32 7 0xb13232b1b3713170321031b77385537085ba53a885a7a785b861738085a781a7a785806185ba81a7a785b871867185a781a7a785817585a7b576b761a7515310b1a27152615270526052a2515021 box30597_2_gram43_run0_eq (box30597_2_gram43_run32_eq)

def box30597_2_gram43 : Tree 12 := .close 39 0xb13232b1b3713170321031b77385537085ba53a885a7a785b861738085a781a7a785806185ba81a7a785b871867185a781a7a785817585a7b576b761a7515310b1a27152615270526052a2515021
private theorem box30597_2_gram43_checked : box30597_2_gram43.checkToFrom row30597Orientation.signs (fun _ => false) box30597_2_gram42_left = true :=
  Tree.checkToFrom_close_eq box30597_2_gram43_run (by decide +kernel)

private def box30597_2_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_2_gram42_right.bind (run row30597Orientation.signs 13 0x81a681a5a675a781a6818671857181a7817585a7a75171526152))).map Grid.toRows)
private def box30597_2_gram44_run0 : Option (Grid 12) := box30597_2_gram44_run0Rows.map Grid.ofRows
private theorem box30597_2_gram44_run0_eq : (box30597_2_gram42_right.bind (run row30597Orientation.signs 13 0x81a681a5a675a781a6818671857181a7817585a7a75171526152)) = box30597_2_gram44_run0 := by decide +kernel

private theorem box30597_2_gram44_run : box30597_2_gram42_right.bind (run row30597Orientation.signs 13 0x81a681a5a675a781a6818671857181a7817585a7a75171526152) = box30597_2_gram44_run0 :=
  box30597_2_gram44_run0_eq

def box30597_2_gram44 : Tree 12 := .close 13 0x81a681a5a675a781a6818671857181a7817585a7a75171526152
private theorem box30597_2_gram44_checked : box30597_2_gram44.checkToFrom row30597Orientation.signs (fun _ => false) box30597_2_gram42_right = true :=
  Tree.checkToFrom_close_eq box30597_2_gram44_run (by decide +kernel)

def box30597_2_gram42 : Tree 12 := .split 0 0x0 1 2 (164449569090383) box30597_2_gram43 box30597_2_gram44
private theorem box30597_2_gram42_checked : box30597_2_gram42.checkToFrom row30597Orientation.signs (fun _ => false) box30597_2_gram41_left = true :=
  Tree.checkToFrom_split_eq box30597_2_gram42_run box30597_2_gram42_left_eq box30597_2_gram42_right_eq box30597_2_gram43_checked box30597_2_gram44_checked

private def box30597_2_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_2_gram41_right.bind (run row30597Orientation.signs 4 0x85a781a5a675a751))).map Grid.toRows)
private def box30597_2_gram45_run0 : Option (Grid 12) := box30597_2_gram45_run0Rows.map Grid.ofRows
private theorem box30597_2_gram45_run0_eq : (box30597_2_gram41_right.bind (run row30597Orientation.signs 4 0x85a781a5a675a751)) = box30597_2_gram45_run0 := by decide +kernel

private theorem box30597_2_gram45_run : box30597_2_gram41_right.bind (run row30597Orientation.signs 4 0x85a781a5a675a751) = box30597_2_gram45_run0 :=
  box30597_2_gram45_run0_eq

private def box30597_2_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_2_gram45_run0 0 0 1 2 (164449569090383) false).map Grid.toRows)
private def box30597_2_gram45_left : Option (Grid 12) := box30597_2_gram45_leftRows.map Grid.ofRows
private theorem box30597_2_gram45_left_eq : splitChild? row30597Orientation.signs box30597_2_gram45_run0 0 0 1 2 (164449569090383) false = box30597_2_gram45_left := by decide +kernel

private def box30597_2_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_2_gram45_run0 0 0 1 2 (164449569090383) true).map Grid.toRows)
private def box30597_2_gram45_right : Option (Grid 12) := box30597_2_gram45_rightRows.map Grid.ofRows
private theorem box30597_2_gram45_right_eq : splitChild? row30597Orientation.signs box30597_2_gram45_run0 0 0 1 2 (164449569090383) true = box30597_2_gram45_right := by decide +kernel

private def box30597_2_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_2_gram45_left.bind (run row30597Orientation.signs 17 0x81a681a58671857181a781a6a675a751816080a680757152615270526052a0515021))).map Grid.toRows)
private def box30597_2_gram46_run0 : Option (Grid 12) := box30597_2_gram46_run0Rows.map Grid.ofRows
private theorem box30597_2_gram46_run0_eq : (box30597_2_gram45_left.bind (run row30597Orientation.signs 17 0x81a681a58671857181a781a6a675a751816080a680757152615270526052a0515021)) = box30597_2_gram46_run0 := by decide +kernel

private theorem box30597_2_gram46_run : box30597_2_gram45_left.bind (run row30597Orientation.signs 17 0x81a681a58671857181a781a6a675a751816080a680757152615270526052a0515021) = box30597_2_gram46_run0 :=
  box30597_2_gram46_run0_eq

def box30597_2_gram46 : Tree 12 := .close 17 0x81a681a58671857181a781a6a675a751816080a680757152615270526052a0515021
private theorem box30597_2_gram46_checked : box30597_2_gram46.checkToFrom row30597Orientation.signs (fun _ => false) box30597_2_gram45_left = true :=
  Tree.checkToFrom_close_eq box30597_2_gram46_run (by decide +kernel)

private def box30597_2_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_2_gram45_right.bind (run row30597Orientation.signs 6 0xa175a78181a781a681757152))).map Grid.toRows)
private def box30597_2_gram47_run0 : Option (Grid 12) := box30597_2_gram47_run0Rows.map Grid.ofRows
private theorem box30597_2_gram47_run0_eq : (box30597_2_gram45_right.bind (run row30597Orientation.signs 6 0xa175a78181a781a681757152)) = box30597_2_gram47_run0 := by decide +kernel

private theorem box30597_2_gram47_run : box30597_2_gram45_right.bind (run row30597Orientation.signs 6 0xa175a78181a781a681757152) = box30597_2_gram47_run0 :=
  box30597_2_gram47_run0_eq

def box30597_2_gram47 : Tree 12 := .close 6 0xa175a78181a781a681757152
private theorem box30597_2_gram47_checked : box30597_2_gram47.checkToFrom row30597Orientation.signs (fun _ => false) box30597_2_gram45_right = true :=
  Tree.checkToFrom_close_eq box30597_2_gram47_run (by decide +kernel)

def box30597_2_gram45 : Tree 12 := .split 4 0x85a781a5a675a751 1 2 (164449569090383) box30597_2_gram46 box30597_2_gram47
private theorem box30597_2_gram45_checked : box30597_2_gram45.checkToFrom row30597Orientation.signs (fun _ => false) box30597_2_gram41_right = true :=
  Tree.checkToFrom_split_eq box30597_2_gram45_run box30597_2_gram45_left_eq box30597_2_gram45_right_eq box30597_2_gram46_checked box30597_2_gram47_checked

def box30597_2_gram41 : Tree 12 := .split 2 0x71523120 1 10 (144472786863636) box30597_2_gram42 box30597_2_gram45
private theorem box30597_2_gram41_checked : box30597_2_gram41.checkToFrom row30597Orientation.signs (fun _ => false) box30597_2_gram29_right = true :=
  Tree.checkToFrom_split_eq box30597_2_gram41_run box30597_2_gram41_left_eq box30597_2_gram41_right_eq box30597_2_gram42_checked box30597_2_gram45_checked

def box30597_2_gram29 : Tree 12 := .split 0 0x0 1 2 (147560366800429) box30597_2_gram30 box30597_2_gram41
private theorem box30597_2_gram29_checked : box30597_2_gram29.checkToFrom row30597Orientation.signs (fun _ => false) box30597_2_gram28_left = true :=
  Tree.checkToFrom_split_eq box30597_2_gram29_run box30597_2_gram29_left_eq box30597_2_gram29_right_eq box30597_2_gram30_checked box30597_2_gram41_checked

private theorem box30597_2_gram48_run : box30597_2_gram28_right.bind (run row30597Orientation.signs 0 0x0) = box30597_2_gram28_right :=
  run_from_zero row30597Orientation.signs 0 box30597_2_gram28_right

private def box30597_2_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_2_gram28_right 0 0 1 2 (147560366800429) false).map Grid.toRows)
private def box30597_2_gram48_left : Option (Grid 12) := box30597_2_gram48_leftRows.map Grid.ofRows
private theorem box30597_2_gram48_left_eq : splitChild? row30597Orientation.signs box30597_2_gram28_right 0 0 1 2 (147560366800429) false = box30597_2_gram48_left := by decide +kernel

private def box30597_2_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_2_gram28_right 0 0 1 2 (147560366800429) true).map Grid.toRows)
private def box30597_2_gram48_right : Option (Grid 12) := box30597_2_gram48_rightRows.map Grid.ofRows
private theorem box30597_2_gram48_right_eq : splitChild? row30597Orientation.signs box30597_2_gram28_right 0 0 1 2 (147560366800429) true = box30597_2_gram48_right := by decide +kernel

private def box30597_2_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_2_gram48_left.bind (run row30597Orientation.signs 3 0x5471b0627152))).map Grid.toRows)
private def box30597_2_gram49_run0 : Option (Grid 12) := box30597_2_gram49_run0Rows.map Grid.ofRows
private theorem box30597_2_gram49_run0_eq : (box30597_2_gram48_left.bind (run row30597Orientation.signs 3 0x5471b0627152)) = box30597_2_gram49_run0 := by decide +kernel

private theorem box30597_2_gram49_run : box30597_2_gram48_left.bind (run row30597Orientation.signs 3 0x5471b0627152) = box30597_2_gram49_run0 :=
  box30597_2_gram49_run0_eq

private def box30597_2_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_2_gram49_run0 0 0 1 10 (184755056194086) false).map Grid.toRows)
private def box30597_2_gram49_left : Option (Grid 12) := box30597_2_gram49_leftRows.map Grid.ofRows
private theorem box30597_2_gram49_left_eq : splitChild? row30597Orientation.signs box30597_2_gram49_run0 0 0 1 10 (184755056194086) false = box30597_2_gram49_left := by decide +kernel

private def box30597_2_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_2_gram49_run0 0 0 1 10 (184755056194086) true).map Grid.toRows)
private def box30597_2_gram49_right : Option (Grid 12) := box30597_2_gram49_rightRows.map Grid.ofRows
private theorem box30597_2_gram49_right_eq : splitChild? row30597Orientation.signs box30597_2_gram49_run0 0 0 1 10 (184755056194086) true = box30597_2_gram49_right := by decide +kernel

private theorem box30597_2_gram50_run : box30597_2_gram49_left.bind (run row30597Orientation.signs 0 0x0) = box30597_2_gram49_left :=
  run_from_zero row30597Orientation.signs 0 box30597_2_gram49_left

private def box30597_2_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_2_gram49_left 0 0 1 2 (130671164510475) false).map Grid.toRows)
private def box30597_2_gram50_left : Option (Grid 12) := box30597_2_gram50_leftRows.map Grid.ofRows
private theorem box30597_2_gram50_left_eq : splitChild? row30597Orientation.signs box30597_2_gram49_left 0 0 1 2 (130671164510475) false = box30597_2_gram50_left := by decide +kernel

private def box30597_2_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_2_gram49_left 0 0 1 2 (130671164510475) true).map Grid.toRows)
private def box30597_2_gram50_right : Option (Grid 12) := box30597_2_gram50_rightRows.map Grid.ofRows
private theorem box30597_2_gram50_right_eq : splitChild? row30597Orientation.signs box30597_2_gram49_left 0 0 1 2 (130671164510475) true = box30597_2_gram50_right := by decide +kernel

private def box30597_2_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_2_gram50_left.bind (run row30597Orientation.signs 30 0xb760b73073a8b0939041b370a37073a891b79764b321a3203120407664755471b761b061a751327064104075b1a27152615270526052a251a0515021))).map Grid.toRows)
private def box30597_2_gram51_run0 : Option (Grid 12) := box30597_2_gram51_run0Rows.map Grid.ofRows
private theorem box30597_2_gram51_run0_eq : (box30597_2_gram50_left.bind (run row30597Orientation.signs 30 0xb760b73073a8b0939041b370a37073a891b79764b321a3203120407664755471b761b061a751327064104075b1a27152615270526052a251a0515021)) = box30597_2_gram51_run0 := by decide +kernel

private theorem box30597_2_gram51_run : box30597_2_gram50_left.bind (run row30597Orientation.signs 30 0xb760b73073a8b0939041b370a37073a891b79764b321a3203120407664755471b761b061a751327064104075b1a27152615270526052a251a0515021) = box30597_2_gram51_run0 :=
  box30597_2_gram51_run0_eq

def box30597_2_gram51 : Tree 12 := .close 30 0xb760b73073a8b0939041b370a37073a891b79764b321a3203120407664755471b761b061a751327064104075b1a27152615270526052a251a0515021
private theorem box30597_2_gram51_checked : box30597_2_gram51.checkToFrom row30597Orientation.signs (fun _ => false) box30597_2_gram50_left = true :=
  Tree.checkToFrom_close_eq box30597_2_gram51_run (by decide +kernel)

private def box30597_2_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_2_gram50_right.bind (run row30597Orientation.signs 22 0x75a8857181a781a681a5812085ba80a7b576a675b861b761a7518160b1a27152615270526052a251a0515021))).map Grid.toRows)
private def box30597_2_gram52_run0 : Option (Grid 12) := box30597_2_gram52_run0Rows.map Grid.ofRows
private theorem box30597_2_gram52_run0_eq : (box30597_2_gram50_right.bind (run row30597Orientation.signs 22 0x75a8857181a781a681a5812085ba80a7b576a675b861b761a7518160b1a27152615270526052a251a0515021)) = box30597_2_gram52_run0 := by decide +kernel

private theorem box30597_2_gram52_run : box30597_2_gram50_right.bind (run row30597Orientation.signs 22 0x75a8857181a781a681a5812085ba80a7b576a675b861b761a7518160b1a27152615270526052a251a0515021) = box30597_2_gram52_run0 :=
  box30597_2_gram52_run0_eq

def box30597_2_gram52 : Tree 12 := .close 22 0x75a8857181a781a681a5812085ba80a7b576a675b861b761a7518160b1a27152615270526052a251a0515021
private theorem box30597_2_gram52_checked : box30597_2_gram52.checkToFrom row30597Orientation.signs (fun _ => false) box30597_2_gram50_right = true :=
  Tree.checkToFrom_close_eq box30597_2_gram52_run (by decide +kernel)

def box30597_2_gram50 : Tree 12 := .split 0 0x0 1 2 (130671164510475) box30597_2_gram51 box30597_2_gram52
private theorem box30597_2_gram50_checked : box30597_2_gram50.checkToFrom row30597Orientation.signs (fun _ => false) box30597_2_gram49_left = true :=
  Tree.checkToFrom_split_eq box30597_2_gram50_run box30597_2_gram50_left_eq box30597_2_gram50_right_eq box30597_2_gram51_checked box30597_2_gram52_checked

private def box30597_2_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_2_gram49_right.bind (run row30597Orientation.signs 4 0x81a585a7a751a451))).map Grid.toRows)
private def box30597_2_gram53_run0 : Option (Grid 12) := box30597_2_gram53_run0Rows.map Grid.ofRows
private theorem box30597_2_gram53_run0_eq : (box30597_2_gram49_right.bind (run row30597Orientation.signs 4 0x81a585a7a751a451)) = box30597_2_gram53_run0 := by decide +kernel

private theorem box30597_2_gram53_run : box30597_2_gram49_right.bind (run row30597Orientation.signs 4 0x81a585a7a751a451) = box30597_2_gram53_run0 :=
  box30597_2_gram53_run0_eq

private def box30597_2_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_2_gram53_run0 0 0 1 2 (130671164510475) false).map Grid.toRows)
private def box30597_2_gram53_left : Option (Grid 12) := box30597_2_gram53_leftRows.map Grid.ofRows
private theorem box30597_2_gram53_left_eq : splitChild? row30597Orientation.signs box30597_2_gram53_run0 0 0 1 2 (130671164510475) false = box30597_2_gram53_left := by decide +kernel

private def box30597_2_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_2_gram53_run0 0 0 1 2 (130671164510475) true).map Grid.toRows)
private def box30597_2_gram53_right : Option (Grid 12) := box30597_2_gram53_rightRows.map Grid.ofRows
private theorem box30597_2_gram53_right_eq : splitChild? row30597Orientation.signs box30597_2_gram53_run0 0 0 1 2 (130671164510475) true = box30597_2_gram53_right := by decide +kernel

private def box30597_2_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_2_gram53_left.bind (run row30597Orientation.signs 32 0x854343b953b773858475b370537073a885a7a785b475a32085bab5765471b861b761b061a7513270816080a7b4a2b1a2b0a27152615270526052a251a0515021))).map Grid.toRows)
private def box30597_2_gram54_run0 : Option (Grid 12) := box30597_2_gram54_run0Rows.map Grid.ofRows
private theorem box30597_2_gram54_run0_eq : (box30597_2_gram53_left.bind (run row30597Orientation.signs 32 0x854343b953b773858475b370537073a885a7a785b475a32085bab5765471b861b761b061a7513270816080a7b4a2b1a2b0a27152615270526052a251a0515021)) = box30597_2_gram54_run0 := by decide +kernel

private theorem box30597_2_gram54_run : box30597_2_gram53_left.bind (run row30597Orientation.signs 32 0x854343b953b773858475b370537073a885a7a785b475a32085bab5765471b861b761b061a7513270816080a7b4a2b1a2b0a27152615270526052a251a0515021) = box30597_2_gram54_run0 :=
  box30597_2_gram54_run0_eq

def box30597_2_gram54 : Tree 12 := .close 32 0x854343b953b773858475b370537073a885a7a785b475a32085bab5765471b861b761b061a7513270816080a7b4a2b1a2b0a27152615270526052a251a0515021
private theorem box30597_2_gram54_checked : box30597_2_gram54.checkToFrom row30597Orientation.signs (fun _ => false) box30597_2_gram53_left = true :=
  Tree.checkToFrom_close_eq box30597_2_gram54_run (by decide +kernel)

private def box30597_2_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_2_gram53_right.bind (run row30597Orientation.signs 11 0x71a881a58571816080a7a751715270526052a0515021))).map Grid.toRows)
private def box30597_2_gram55_run0 : Option (Grid 12) := box30597_2_gram55_run0Rows.map Grid.ofRows
private theorem box30597_2_gram55_run0_eq : (box30597_2_gram53_right.bind (run row30597Orientation.signs 11 0x71a881a58571816080a7a751715270526052a0515021)) = box30597_2_gram55_run0 := by decide +kernel

private theorem box30597_2_gram55_run : box30597_2_gram53_right.bind (run row30597Orientation.signs 11 0x71a881a58571816080a7a751715270526052a0515021) = box30597_2_gram55_run0 :=
  box30597_2_gram55_run0_eq

def box30597_2_gram55 : Tree 12 := .close 11 0x71a881a58571816080a7a751715270526052a0515021
private theorem box30597_2_gram55_checked : box30597_2_gram55.checkToFrom row30597Orientation.signs (fun _ => false) box30597_2_gram53_right = true :=
  Tree.checkToFrom_close_eq box30597_2_gram55_run (by decide +kernel)

def box30597_2_gram53 : Tree 12 := .split 4 0x81a585a7a751a451 1 2 (130671164510475) box30597_2_gram54 box30597_2_gram55
private theorem box30597_2_gram53_checked : box30597_2_gram53.checkToFrom row30597Orientation.signs (fun _ => false) box30597_2_gram49_right = true :=
  Tree.checkToFrom_split_eq box30597_2_gram53_run box30597_2_gram53_left_eq box30597_2_gram53_right_eq box30597_2_gram54_checked box30597_2_gram55_checked

def box30597_2_gram49 : Tree 12 := .split 3 0x5471b0627152 1 10 (184755056194086) box30597_2_gram50 box30597_2_gram53
private theorem box30597_2_gram49_checked : box30597_2_gram49.checkToFrom row30597Orientation.signs (fun _ => false) box30597_2_gram48_left = true :=
  Tree.checkToFrom_split_eq box30597_2_gram49_run box30597_2_gram49_left_eq box30597_2_gram49_right_eq box30597_2_gram50_checked box30597_2_gram53_checked

private def box30597_2_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_2_gram48_right.bind (run row30597Orientation.signs 9 0x75a8857181a5857181a5817585a7a7517152))).map Grid.toRows)
private def box30597_2_gram56_run0 : Option (Grid 12) := box30597_2_gram56_run0Rows.map Grid.ofRows
private theorem box30597_2_gram56_run0_eq : (box30597_2_gram48_right.bind (run row30597Orientation.signs 9 0x75a8857181a5857181a5817585a7a7517152)) = box30597_2_gram56_run0 := by decide +kernel

private theorem box30597_2_gram56_run : box30597_2_gram48_right.bind (run row30597Orientation.signs 9 0x75a8857181a5857181a5817585a7a7517152) = box30597_2_gram56_run0 :=
  box30597_2_gram56_run0_eq

def box30597_2_gram56 : Tree 12 := .close 9 0x75a8857181a5857181a5817585a7a7517152
private theorem box30597_2_gram56_checked : box30597_2_gram56.checkToFrom row30597Orientation.signs (fun _ => false) box30597_2_gram48_right = true :=
  Tree.checkToFrom_close_eq box30597_2_gram56_run (by decide +kernel)

def box30597_2_gram48 : Tree 12 := .split 0 0x0 1 2 (147560366800429) box30597_2_gram49 box30597_2_gram56
private theorem box30597_2_gram48_checked : box30597_2_gram48.checkToFrom row30597Orientation.signs (fun _ => false) box30597_2_gram28_right = true :=
  Tree.checkToFrom_split_eq box30597_2_gram48_run box30597_2_gram48_left_eq box30597_2_gram48_right_eq box30597_2_gram49_checked box30597_2_gram56_checked

def box30597_2_gram28 : Tree 12 := .split 1 0x3210 1 10 (164613921528861) box30597_2_gram29 box30597_2_gram48
private theorem box30597_2_gram28_checked : box30597_2_gram28.checkToFrom row30597Orientation.signs (fun _ => false) box30597_2_gram26_right = true :=
  Tree.checkToFrom_split_eq box30597_2_gram28_run box30597_2_gram28_left_eq box30597_2_gram28_right_eq box30597_2_gram29_checked box30597_2_gram48_checked

def box30597_2_gram26 : Tree 12 := .split 2 0xb1a581a5 1 2 (113781962220522) box30597_2_gram27 box30597_2_gram28
theorem box30597_2_gram26_checked : box30597_2_gram26.checkToFrom row30597Orientation.signs (fun _ => false) box30597_2_gram0_right = true :=
  Tree.checkToFrom_split_eq box30597_2_gram26_run box30597_2_gram26_left_eq box30597_2_gram26_right_eq box30597_2_gram27_checked box30597_2_gram28_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
