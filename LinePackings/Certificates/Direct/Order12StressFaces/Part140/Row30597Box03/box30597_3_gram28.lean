module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30597Box03.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30597Box03.Bounds

/-! # Gram checks for row 30597 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30597_3_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_3_gram0_right.bind (run row30597Orientation.signs 2 0xb1a581a5))).map Grid.toRows)
private def box30597_3_gram28_run0 : Option (Grid 12) := box30597_3_gram28_run0Rows.map Grid.ofRows
private theorem box30597_3_gram28_run0_eq : (box30597_3_gram0_right.bind (run row30597Orientation.signs 2 0xb1a581a5)) = box30597_3_gram28_run0 := by decide +kernel

private theorem box30597_3_gram28_run : box30597_3_gram0_right.bind (run row30597Orientation.signs 2 0xb1a581a5) = box30597_3_gram28_run0 :=
  box30597_3_gram28_run0_eq

private def box30597_3_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_3_gram28_run0 0 0 1 2 (113678564726637) false).map Grid.toRows)
private def box30597_3_gram28_left : Option (Grid 12) := box30597_3_gram28_leftRows.map Grid.ofRows
private theorem box30597_3_gram28_left_eq : splitChild? row30597Orientation.signs box30597_3_gram28_run0 0 0 1 2 (113678564726637) false = box30597_3_gram28_left := by decide +kernel

private def box30597_3_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_3_gram28_run0 0 0 1 2 (113678564726637) true).map Grid.toRows)
private def box30597_3_gram28_right : Option (Grid 12) := box30597_3_gram28_rightRows.map Grid.ofRows
private theorem box30597_3_gram28_right_eq : splitChild? row30597Orientation.signs box30597_3_gram28_run0 0 0 1 2 (113678564726637) true = box30597_3_gram28_right := by decide +kernel

private def box30597_3_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_3_gram28_left.bind (run row30597Orientation.signs 32 0x421040b990b7b47542752175975471545471b761b061b560b16095b795b67154b093b1a2b5727152615260525471b361b06163215021402163703270b170b76031609610321090b74275217597647154b093b1a2b0a296715471b761b361a0516321502191403120321090b76475217590759574917497647154b093b1a2b0a2b06271526152705260525471b761b361a05140519541904163215021402163703270316091406475427521759674917497647154715261527052605254714051b32150214021637063505320312032106475427521757154b1a271527052605254715021327021754075715471527052547121757154715254215021217571545471217661757154645254717152))).map Grid.toRows)
private def box30597_3_gram29_run0 : Option (Grid 12) := box30597_3_gram29_run0Rows.map Grid.ofRows
private theorem box30597_3_gram29_run0_eq : (box30597_3_gram28_left.bind (run row30597Orientation.signs 32 0x421040b990b7b47542752175975471545471b761b061b560b16095b795b67154b093b1a2b5727152615260525471b361b06163215021402163703270b170b76031609610321090b74275217597647154b093b1a2b0a296715471b761b361a0516321502191403120321090b76475217590759574917497647154b093b1a2b0a2b06271526152705260525471b761b361a05140519541904163215021402163703270316091406475427521759674917497647154715261527052605254714051b32150214021637063505320312032106475427521757154b1a271527052605254715021327021754075715471527052547121757154715254215021217571545471217661757154645254717152)) = box30597_3_gram29_run0 := by decide +kernel

private def box30597_3_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_3_gram29_run0.bind (run row30597Orientation.signs 32 0x421040b990b7b47542752175975471545471b761b061b560b16095b795b67154b093b1a2b5727152615260525471b361b06163215021402163703270b170b76031609610321090b74275217597647154b093b1a2b0a296715471b761b361a0516321502191403120321090b76475217590759574917497647154b093b1a2b0a2b06271526152705260525471b761b361a05140519541904163215021402163703270316091406475427521759674917497647154715261527052605254714051b321502140216370635053203120))).map Grid.toRows)
private def box30597_3_gram29_run32 : Option (Grid 12) := box30597_3_gram29_run32Rows.map Grid.ofRows
private theorem box30597_3_gram29_run32_eq : (box30597_3_gram29_run0.bind (run row30597Orientation.signs 32 0x421040b990b7b47542752175975471545471b761b061b560b16095b795b67154b093b1a2b5727152615260525471b361b06163215021402163703270b170b76031609610321090b74275217597647154b093b1a2b0a296715471b761b361a0516321502191403120321090b76475217590759574917497647154b093b1a2b0a2b06271526152705260525471b761b361a05140519541904163215021402163703270316091406475427521759674917497647154715261527052605254714051b321502140216370635053203120)) = box30597_3_gram29_run32 := by decide +kernel

private def box30597_3_gram29_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_3_gram29_run32.bind (run row30597Orientation.signs 32 0x421040b990b7b47542752175975471545471b761b061b560b16095b795b67154b093b1a2b5727152615260525471b361b06163215021402163703270b170b76031609610321090b74275217597647154b093b1a2b0a296715471b761b361a0516321502191403120321090b76475217590759574917497647154b093b1a2b0a2b06271526152705260525471b761))).map Grid.toRows)
private def box30597_3_gram29_run64 : Option (Grid 12) := box30597_3_gram29_run64Rows.map Grid.ofRows
private theorem box30597_3_gram29_run64_eq : (box30597_3_gram29_run32.bind (run row30597Orientation.signs 32 0x421040b990b7b47542752175975471545471b761b061b560b16095b795b67154b093b1a2b5727152615260525471b361b06163215021402163703270b170b76031609610321090b74275217597647154b093b1a2b0a296715471b761b361a0516321502191403120321090b76475217590759574917497647154b093b1a2b0a2b06271526152705260525471b761)) = box30597_3_gram29_run64 := by decide +kernel

private def box30597_3_gram29_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_3_gram29_run64.bind (run row30597Orientation.signs 32 0x421040b990b7b47542752175975471545471b761b061b560b16095b795b67154b093b1a2b5727152615260525471b361b06163215021402163703270b170b76031609610321090b7427521759764))).map Grid.toRows)
private def box30597_3_gram29_run96 : Option (Grid 12) := box30597_3_gram29_run96Rows.map Grid.ofRows
private theorem box30597_3_gram29_run96_eq : (box30597_3_gram29_run64.bind (run row30597Orientation.signs 32 0x421040b990b7b47542752175975471545471b761b061b560b16095b795b67154b093b1a2b5727152615260525471b361b06163215021402163703270b170b76031609610321090b7427521759764)) = box30597_3_gram29_run96 := by decide +kernel

private def box30597_3_gram29_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_3_gram29_run96.bind (run row30597Orientation.signs 7 0x421040b990b7b475427521759754))).map Grid.toRows)
private def box30597_3_gram29_run128 : Option (Grid 12) := box30597_3_gram29_run128Rows.map Grid.ofRows
private theorem box30597_3_gram29_run128_eq : (box30597_3_gram29_run96.bind (run row30597Orientation.signs 7 0x421040b990b7b475427521759754)) = box30597_3_gram29_run128 := by decide +kernel

private theorem box30597_3_gram29_run : box30597_3_gram28_left.bind (run row30597Orientation.signs 135 0x421040b990b7b47542752175975471545471b761b061b560b16095b795b67154b093b1a2b5727152615260525471b361b06163215021402163703270b170b76031609610321090b74275217597647154b093b1a2b0a296715471b761b361a0516321502191403120321090b76475217590759574917497647154b093b1a2b0a2b06271526152705260525471b761b361a05140519541904163215021402163703270316091406475427521759674917497647154715261527052605254714051b32150214021637063505320312032106475427521757154b1a271527052605254715021327021754075715471527052547121757154715254215021217571545471217661757154645254717152) = box30597_3_gram29_run128 :=
  run_from_eq row30597Orientation.signs 32 103 0x421040b990b7b47542752175975471545471b761b061b560b16095b795b67154b093b1a2b5727152615260525471b361b06163215021402163703270b170b76031609610321090b74275217597647154b093b1a2b0a296715471b761b361a0516321502191403120321090b76475217590759574917497647154b093b1a2b0a2b06271526152705260525471b761b361a05140519541904163215021402163703270316091406475427521759674917497647154715261527052605254714051b32150214021637063505320312032106475427521757154b1a271527052605254715021327021754075715471527052547121757154715254215021217571545471217661757154645254717152 box30597_3_gram29_run0_eq (run_from_eq row30597Orientation.signs 32 71 0x421040b990b7b47542752175975471545471b761b061b560b16095b795b67154b093b1a2b5727152615260525471b361b06163215021402163703270b170b76031609610321090b74275217597647154b093b1a2b0a296715471b761b361a0516321502191403120321090b76475217590759574917497647154b093b1a2b0a2b06271526152705260525471b761b361a05140519541904163215021402163703270316091406475427521759674917497647154715261527052605254714051b321502140216370635053203120 box30597_3_gram29_run32_eq (run_from_eq row30597Orientation.signs 32 39 0x421040b990b7b47542752175975471545471b761b061b560b16095b795b67154b093b1a2b5727152615260525471b361b06163215021402163703270b170b76031609610321090b74275217597647154b093b1a2b0a296715471b761b361a0516321502191403120321090b76475217590759574917497647154b093b1a2b0a2b06271526152705260525471b761 box30597_3_gram29_run64_eq (run_from_eq row30597Orientation.signs 32 7 0x421040b990b7b47542752175975471545471b761b061b560b16095b795b67154b093b1a2b5727152615260525471b361b06163215021402163703270b170b76031609610321090b7427521759764 box30597_3_gram29_run96_eq (box30597_3_gram29_run128_eq))))

def box30597_3_gram29 : Tree 12 := .close 135 0x421040b990b7b47542752175975471545471b761b061b560b16095b795b67154b093b1a2b5727152615260525471b361b06163215021402163703270b170b76031609610321090b74275217597647154b093b1a2b0a296715471b761b361a0516321502191403120321090b76475217590759574917497647154b093b1a2b0a2b06271526152705260525471b761b361a05140519541904163215021402163703270316091406475427521759674917497647154715261527052605254714051b32150214021637063505320312032106475427521757154b1a271527052605254715021327021754075715471527052547121757154715254215021217571545471217661757154645254717152
private theorem box30597_3_gram29_checked : box30597_3_gram29.checkToFrom row30597Orientation.signs (fun _ => false) box30597_3_gram28_left = true :=
  Tree.checkToFrom_close_eq box30597_3_gram29_run (by decide +kernel)

private def box30597_3_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_3_gram28_right.bind (run row30597Orientation.signs 1 0x3210))).map Grid.toRows)
private def box30597_3_gram30_run0 : Option (Grid 12) := box30597_3_gram30_run0Rows.map Grid.ofRows
private theorem box30597_3_gram30_run0_eq : (box30597_3_gram28_right.bind (run row30597Orientation.signs 1 0x3210)) = box30597_3_gram30_run0 := by decide +kernel

private theorem box30597_3_gram30_run : box30597_3_gram28_right.bind (run row30597Orientation.signs 1 0x3210) = box30597_3_gram30_run0 :=
  box30597_3_gram30_run0_eq

private def box30597_3_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_3_gram30_run0 0 0 1 10 (165608619307552) false).map Grid.toRows)
private def box30597_3_gram30_left : Option (Grid 12) := box30597_3_gram30_leftRows.map Grid.ofRows
private theorem box30597_3_gram30_left_eq : splitChild? row30597Orientation.signs box30597_3_gram30_run0 0 0 1 10 (165608619307552) false = box30597_3_gram30_left := by decide +kernel

private def box30597_3_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_3_gram30_run0 0 0 1 10 (165608619307552) true).map Grid.toRows)
private def box30597_3_gram30_right : Option (Grid 12) := box30597_3_gram30_rightRows.map Grid.ofRows
private theorem box30597_3_gram30_right_eq : splitChild? row30597Orientation.signs box30597_3_gram30_run0 0 0 1 10 (165608619307552) true = box30597_3_gram30_right := by decide +kernel

private theorem box30597_3_gram31_run : box30597_3_gram30_left.bind (run row30597Orientation.signs 0 0x0) = box30597_3_gram30_left :=
  run_from_zero row30597Orientation.signs 0 box30597_3_gram30_left

private def box30597_3_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_3_gram30_left 0 0 1 2 (146957860279123) false).map Grid.toRows)
private def box30597_3_gram31_left : Option (Grid 12) := box30597_3_gram31_leftRows.map Grid.ofRows
private theorem box30597_3_gram31_left_eq : splitChild? row30597Orientation.signs box30597_3_gram30_left 0 0 1 2 (146957860279123) false = box30597_3_gram31_left := by decide +kernel

private def box30597_3_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_3_gram30_left 0 0 1 2 (146957860279123) true).map Grid.toRows)
private def box30597_3_gram31_right : Option (Grid 12) := box30597_3_gram31_rightRows.map Grid.ofRows
private theorem box30597_3_gram31_right_eq : splitChild? row30597Orientation.signs box30597_3_gram30_left 0 0 1 2 (146957860279123) true = box30597_3_gram31_right := by decide +kernel

private def box30597_3_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_3_gram31_left.bind (run row30597Orientation.signs 4 0x64525471b0627152))).map Grid.toRows)
private def box30597_3_gram32_run0 : Option (Grid 12) := box30597_3_gram32_run0Rows.map Grid.ofRows
private theorem box30597_3_gram32_run0_eq : (box30597_3_gram31_left.bind (run row30597Orientation.signs 4 0x64525471b0627152)) = box30597_3_gram32_run0 := by decide +kernel

private theorem box30597_3_gram32_run : box30597_3_gram31_left.bind (run row30597Orientation.signs 4 0x64525471b0627152) = box30597_3_gram32_run0 :=
  box30597_3_gram32_run0_eq

private def box30597_3_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_3_gram32_run0 0 0 1 10 (145780115578206) false).map Grid.toRows)
private def box30597_3_gram32_left : Option (Grid 12) := box30597_3_gram32_leftRows.map Grid.ofRows
private theorem box30597_3_gram32_left_eq : splitChild? row30597Orientation.signs box30597_3_gram32_run0 0 0 1 10 (145780115578206) false = box30597_3_gram32_left := by decide +kernel

private def box30597_3_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_3_gram32_run0 0 0 1 10 (145780115578206) true).map Grid.toRows)
private def box30597_3_gram32_right : Option (Grid 12) := box30597_3_gram32_rightRows.map Grid.ofRows
private theorem box30597_3_gram32_right_eq : splitChild? row30597Orientation.signs box30597_3_gram32_run0 0 0 1 10 (145780115578206) true = box30597_3_gram32_right := by decide +kernel

private def box30597_3_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_3_gram32_left.bind (run row30597Orientation.signs 1 0xa451))).map Grid.toRows)
private def box30597_3_gram33_run0 : Option (Grid 12) := box30597_3_gram33_run0Rows.map Grid.ofRows
private theorem box30597_3_gram33_run0_eq : (box30597_3_gram32_left.bind (run row30597Orientation.signs 1 0xa451)) = box30597_3_gram33_run0 := by decide +kernel

private theorem box30597_3_gram33_run : box30597_3_gram32_left.bind (run row30597Orientation.signs 1 0xa451) = box30597_3_gram33_run0 :=
  box30597_3_gram33_run0_eq

private def box30597_3_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_3_gram33_run0 0 0 1 2 (130318212502880) false).map Grid.toRows)
private def box30597_3_gram33_left : Option (Grid 12) := box30597_3_gram33_leftRows.map Grid.ofRows
private theorem box30597_3_gram33_left_eq : splitChild? row30597Orientation.signs box30597_3_gram33_run0 0 0 1 2 (130318212502880) false = box30597_3_gram33_left := by decide +kernel

private def box30597_3_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_3_gram33_run0 0 0 1 2 (130318212502880) true).map Grid.toRows)
private def box30597_3_gram33_right : Option (Grid 12) := box30597_3_gram33_rightRows.map Grid.ofRows
private theorem box30597_3_gram33_right_eq : splitChild? row30597Orientation.signs box30597_3_gram33_run0 0 0 1 2 (130318212502880) true = box30597_3_gram33_right := by decide +kernel

private def box30597_3_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_3_gram33_left.bind (run row30597Orientation.signs 26 0xa6b0a610a0b6b0939041b321312091b7976432b13120407664755471b7613270b1a2b0a27152615270526052a251a051a6215021))).map Grid.toRows)
private def box30597_3_gram34_run0 : Option (Grid 12) := box30597_3_gram34_run0Rows.map Grid.ofRows
private theorem box30597_3_gram34_run0_eq : (box30597_3_gram33_left.bind (run row30597Orientation.signs 26 0xa6b0a610a0b6b0939041b321312091b7976432b13120407664755471b7613270b1a2b0a27152615270526052a251a051a6215021)) = box30597_3_gram34_run0 := by decide +kernel

private theorem box30597_3_gram34_run : box30597_3_gram33_left.bind (run row30597Orientation.signs 26 0xa6b0a610a0b6b0939041b321312091b7976432b13120407664755471b7613270b1a2b0a27152615270526052a251a051a6215021) = box30597_3_gram34_run0 :=
  box30597_3_gram34_run0_eq

def box30597_3_gram34 : Tree 12 := .close 26 0xa6b0a610a0b6b0939041b321312091b7976432b13120407664755471b7613270b1a2b0a27152615270526052a251a051a6215021
private theorem box30597_3_gram34_checked : box30597_3_gram34.checkToFrom row30597Orientation.signs (fun _ => false) box30597_3_gram33_left = true :=
  Tree.checkToFrom_close_eq box30597_3_gram34_run (by decide +kernel)

private def box30597_3_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_3_gram33_right.bind (run row30597Orientation.signs 32 0xb093b371b0613170b760b16073a8b093b3429041a37043b973a891b79764b4a2a061b321a3213120a67564754275a47154714071b761b061a75132704075b1a27152615270526052a251a051a62150213210))).map Grid.toRows)
private def box30597_3_gram35_run0 : Option (Grid 12) := box30597_3_gram35_run0Rows.map Grid.ofRows
private theorem box30597_3_gram35_run0_eq : (box30597_3_gram33_right.bind (run row30597Orientation.signs 32 0xb093b371b0613170b760b16073a8b093b3429041a37043b973a891b79764b4a2a061b321a3213120a67564754275a47154714071b761b061a75132704075b1a27152615270526052a251a051a62150213210)) = box30597_3_gram35_run0 := by decide +kernel

private def box30597_3_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_3_gram35_run0.bind (run row30597Orientation.signs 9 0xb093b371b0613170b760b16073a8b093b342))).map Grid.toRows)
private def box30597_3_gram35_run32 : Option (Grid 12) := box30597_3_gram35_run32Rows.map Grid.ofRows
private theorem box30597_3_gram35_run32_eq : (box30597_3_gram35_run0.bind (run row30597Orientation.signs 9 0xb093b371b0613170b760b16073a8b093b342)) = box30597_3_gram35_run32 := by decide +kernel

private theorem box30597_3_gram35_run : box30597_3_gram33_right.bind (run row30597Orientation.signs 41 0xb093b371b0613170b760b16073a8b093b3429041a37043b973a891b79764b4a2a061b321a3213120a67564754275a47154714071b761b061a75132704075b1a27152615270526052a251a051a62150213210) = box30597_3_gram35_run32 :=
  run_from_eq row30597Orientation.signs 32 9 0xb093b371b0613170b760b16073a8b093b3429041a37043b973a891b79764b4a2a061b321a3213120a67564754275a47154714071b761b061a75132704075b1a27152615270526052a251a051a62150213210 box30597_3_gram35_run0_eq (box30597_3_gram35_run32_eq)

def box30597_3_gram35 : Tree 12 := .close 41 0xb093b371b0613170b760b16073a8b093b3429041a37043b973a891b79764b4a2a061b321a3213120a67564754275a47154714071b761b061a75132704075b1a27152615270526052a251a051a62150213210
private theorem box30597_3_gram35_checked : box30597_3_gram35.checkToFrom row30597Orientation.signs (fun _ => false) box30597_3_gram33_right = true :=
  Tree.checkToFrom_close_eq box30597_3_gram35_run (by decide +kernel)

def box30597_3_gram33 : Tree 12 := .split 1 0xa451 1 2 (130318212502880) box30597_3_gram34 box30597_3_gram35
private theorem box30597_3_gram33_checked : box30597_3_gram33.checkToFrom row30597Orientation.signs (fun _ => false) box30597_3_gram32_left = true :=
  Tree.checkToFrom_split_eq box30597_3_gram33_run box30597_3_gram33_left_eq box30597_3_gram33_right_eq box30597_3_gram34_checked box30597_3_gram35_checked

private theorem box30597_3_gram36_run : box30597_3_gram32_right.bind (run row30597Orientation.signs 0 0x0) = box30597_3_gram32_right :=
  run_from_zero row30597Orientation.signs 0 box30597_3_gram32_right

private def box30597_3_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_3_gram32_right 0 0 1 2 (130318212502880) false).map Grid.toRows)
private def box30597_3_gram36_left : Option (Grid 12) := box30597_3_gram36_leftRows.map Grid.ofRows
private theorem box30597_3_gram36_left_eq : splitChild? row30597Orientation.signs box30597_3_gram32_right 0 0 1 2 (130318212502880) false = box30597_3_gram36_left := by decide +kernel

private def box30597_3_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_3_gram32_right 0 0 1 2 (130318212502880) true).map Grid.toRows)
private def box30597_3_gram36_right : Option (Grid 12) := box30597_3_gram36_rightRows.map Grid.ofRows
private theorem box30597_3_gram36_right_eq : splitChild? row30597Orientation.signs box30597_3_gram32_right 0 0 1 2 (130318212502880) true = box30597_3_gram36_right := by decide +kernel

private def box30597_3_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_3_gram36_left.bind (run row30597Orientation.signs 29 0xa6b0a610a0b6b0939041b3213270312073a891b7976432b1a3203120407664755471b761a7513270b1a27152615270526052a251a051a6215021))).map Grid.toRows)
private def box30597_3_gram37_run0 : Option (Grid 12) := box30597_3_gram37_run0Rows.map Grid.ofRows
private theorem box30597_3_gram37_run0_eq : (box30597_3_gram36_left.bind (run row30597Orientation.signs 29 0xa6b0a610a0b6b0939041b3213270312073a891b7976432b1a3203120407664755471b761a7513270b1a27152615270526052a251a051a6215021)) = box30597_3_gram37_run0 := by decide +kernel

private theorem box30597_3_gram37_run : box30597_3_gram36_left.bind (run row30597Orientation.signs 29 0xa6b0a610a0b6b0939041b3213270312073a891b7976432b1a3203120407664755471b761a7513270b1a27152615270526052a251a051a6215021) = box30597_3_gram37_run0 :=
  box30597_3_gram37_run0_eq

def box30597_3_gram37 : Tree 12 := .close 29 0xa6b0a610a0b6b0939041b3213270312073a891b7976432b1a3203120407664755471b761a7513270b1a27152615270526052a251a051a6215021
private theorem box30597_3_gram37_checked : box30597_3_gram37.checkToFrom row30597Orientation.signs (fun _ => false) box30597_3_gram36_left = true :=
  Tree.checkToFrom_close_eq box30597_3_gram37_run (by decide +kernel)

private def box30597_3_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_3_gram36_right.bind (run row30597Orientation.signs 25 0x7354537073545370976473543120647554714071b76163705370327053104075b1a27152615270526052a251502131203210))).map Grid.toRows)
private def box30597_3_gram38_run0 : Option (Grid 12) := box30597_3_gram38_run0Rows.map Grid.ofRows
private theorem box30597_3_gram38_run0_eq : (box30597_3_gram36_right.bind (run row30597Orientation.signs 25 0x7354537073545370976473543120647554714071b76163705370327053104075b1a27152615270526052a251502131203210)) = box30597_3_gram38_run0 := by decide +kernel

private theorem box30597_3_gram38_run : box30597_3_gram36_right.bind (run row30597Orientation.signs 25 0x7354537073545370976473543120647554714071b76163705370327053104075b1a27152615270526052a251502131203210) = box30597_3_gram38_run0 :=
  box30597_3_gram38_run0_eq

private def box30597_3_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_3_gram38_run0 0 0 1 10 (155694367442879) false).map Grid.toRows)
private def box30597_3_gram38_left : Option (Grid 12) := box30597_3_gram38_leftRows.map Grid.ofRows
private theorem box30597_3_gram38_left_eq : splitChild? row30597Orientation.signs box30597_3_gram38_run0 0 0 1 10 (155694367442879) false = box30597_3_gram38_left := by decide +kernel

private def box30597_3_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_3_gram38_run0 0 0 1 10 (155694367442879) true).map Grid.toRows)
private def box30597_3_gram38_right : Option (Grid 12) := box30597_3_gram38_rightRows.map Grid.ofRows
private theorem box30597_3_gram38_right_eq : splitChild? row30597Orientation.signs box30597_3_gram38_run0 0 0 1 10 (155694367442879) true = box30597_3_gram38_right := by decide +kernel

private def box30597_3_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_3_gram38_left.bind (run row30597Orientation.signs 19 0x706373b163b131b0b3703170b16073a8b093b0619041b321a37091b7b1a2a751a251a051a321))).map Grid.toRows)
private def box30597_3_gram39_run0 : Option (Grid 12) := box30597_3_gram39_run0Rows.map Grid.ofRows
private theorem box30597_3_gram39_run0_eq : (box30597_3_gram38_left.bind (run row30597Orientation.signs 19 0x706373b163b131b0b3703170b16073a8b093b0619041b321a37091b7b1a2a751a251a051a321)) = box30597_3_gram39_run0 := by decide +kernel

private theorem box30597_3_gram39_run : box30597_3_gram38_left.bind (run row30597Orientation.signs 19 0x706373b163b131b0b3703170b16073a8b093b0619041b321a37091b7b1a2a751a251a051a321) = box30597_3_gram39_run0 :=
  box30597_3_gram39_run0_eq

def box30597_3_gram39 : Tree 12 := .close 19 0x706373b163b131b0b3703170b16073a8b093b0619041b321a37091b7b1a2a751a251a051a321
private theorem box30597_3_gram39_checked : box30597_3_gram39.checkToFrom row30597Orientation.signs (fun _ => false) box30597_3_gram38_left = true :=
  Tree.checkToFrom_close_eq box30597_3_gram39_run (by decide +kernel)

private def box30597_3_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_3_gram38_right.bind (run row30597Orientation.signs 22 0x8063637263b18061b3703170b3a873a881a7b861b761b061a370816080a6a6757354b1a2a751a251a0515370))).map Grid.toRows)
private def box30597_3_gram40_run0 : Option (Grid 12) := box30597_3_gram40_run0Rows.map Grid.ofRows
private theorem box30597_3_gram40_run0_eq : (box30597_3_gram38_right.bind (run row30597Orientation.signs 22 0x8063637263b18061b3703170b3a873a881a7b861b761b061a370816080a6a6757354b1a2a751a251a0515370)) = box30597_3_gram40_run0 := by decide +kernel

private theorem box30597_3_gram40_run : box30597_3_gram38_right.bind (run row30597Orientation.signs 22 0x8063637263b18061b3703170b3a873a881a7b861b761b061a370816080a6a6757354b1a2a751a251a0515370) = box30597_3_gram40_run0 :=
  box30597_3_gram40_run0_eq

def box30597_3_gram40 : Tree 12 := .close 22 0x8063637263b18061b3703170b3a873a881a7b861b761b061a370816080a6a6757354b1a2a751a251a0515370
private theorem box30597_3_gram40_checked : box30597_3_gram40.checkToFrom row30597Orientation.signs (fun _ => false) box30597_3_gram38_right = true :=
  Tree.checkToFrom_close_eq box30597_3_gram40_run (by decide +kernel)

def box30597_3_gram38 : Tree 12 := .split 25 0x7354537073545370976473543120647554714071b76163705370327053104075b1a27152615270526052a251502131203210 1 10 (155694367442879) box30597_3_gram39 box30597_3_gram40
private theorem box30597_3_gram38_checked : box30597_3_gram38.checkToFrom row30597Orientation.signs (fun _ => false) box30597_3_gram36_right = true :=
  Tree.checkToFrom_split_eq box30597_3_gram38_run box30597_3_gram38_left_eq box30597_3_gram38_right_eq box30597_3_gram39_checked box30597_3_gram40_checked

def box30597_3_gram36 : Tree 12 := .split 0 0x0 1 2 (130318212502880) box30597_3_gram37 box30597_3_gram38
private theorem box30597_3_gram36_checked : box30597_3_gram36.checkToFrom row30597Orientation.signs (fun _ => false) box30597_3_gram32_right = true :=
  Tree.checkToFrom_split_eq box30597_3_gram36_run box30597_3_gram36_left_eq box30597_3_gram36_right_eq box30597_3_gram37_checked box30597_3_gram38_checked

def box30597_3_gram32 : Tree 12 := .split 4 0x64525471b0627152 1 10 (145780115578206) box30597_3_gram33 box30597_3_gram36
private theorem box30597_3_gram32_checked : box30597_3_gram32.checkToFrom row30597Orientation.signs (fun _ => false) box30597_3_gram31_left = true :=
  Tree.checkToFrom_split_eq box30597_3_gram32_run box30597_3_gram32_left_eq box30597_3_gram32_right_eq box30597_3_gram33_checked box30597_3_gram36_checked

private def box30597_3_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_3_gram31_right.bind (run row30597Orientation.signs 3 0xb06271523120))).map Grid.toRows)
private def box30597_3_gram41_run0 : Option (Grid 12) := box30597_3_gram41_run0Rows.map Grid.ofRows
private theorem box30597_3_gram41_run0_eq : (box30597_3_gram31_right.bind (run row30597Orientation.signs 3 0xb06271523120)) = box30597_3_gram41_run0 := by decide +kernel

private theorem box30597_3_gram41_run : box30597_3_gram31_right.bind (run row30597Orientation.signs 3 0xb06271523120) = box30597_3_gram41_run0 :=
  box30597_3_gram41_run0_eq

private def box30597_3_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_3_gram41_run0 0 0 1 10 (145780115578206) false).map Grid.toRows)
private def box30597_3_gram41_left : Option (Grid 12) := box30597_3_gram41_leftRows.map Grid.ofRows
private theorem box30597_3_gram41_left_eq : splitChild? row30597Orientation.signs box30597_3_gram41_run0 0 0 1 10 (145780115578206) false = box30597_3_gram41_left := by decide +kernel

private def box30597_3_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_3_gram41_run0 0 0 1 10 (145780115578206) true).map Grid.toRows)
private def box30597_3_gram41_right : Option (Grid 12) := box30597_3_gram41_rightRows.map Grid.ofRows
private theorem box30597_3_gram41_right_eq : splitChild? row30597Orientation.signs box30597_3_gram41_run0 0 0 1 10 (145780115578206) true = box30597_3_gram41_right := by decide +kernel

private theorem box30597_3_gram42_run : box30597_3_gram41_left.bind (run row30597Orientation.signs 0 0x0) = box30597_3_gram41_left :=
  run_from_zero row30597Orientation.signs 0 box30597_3_gram41_left

private def box30597_3_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_3_gram41_left 0 0 1 2 (163597508055366) false).map Grid.toRows)
private def box30597_3_gram42_left : Option (Grid 12) := box30597_3_gram42_leftRows.map Grid.ofRows
private theorem box30597_3_gram42_left_eq : splitChild? row30597Orientation.signs box30597_3_gram41_left 0 0 1 2 (163597508055366) false = box30597_3_gram42_left := by decide +kernel

private def box30597_3_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_3_gram41_left 0 0 1 2 (163597508055366) true).map Grid.toRows)
private def box30597_3_gram42_right : Option (Grid 12) := box30597_3_gram42_rightRows.map Grid.ofRows
private theorem box30597_3_gram42_right_eq : splitChild? row30597Orientation.signs box30597_3_gram41_left 0 0 1 2 (163597508055366) true = box30597_3_gram42_right := by decide +kernel

private def box30597_3_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_3_gram42_left.bind (run row30597Orientation.signs 32 0xa0b6a675b083a083b371a3703170a78573857380b8618061537053a885a781a7a78585ba7354b871537081a7817585a7b5725471b761a7515310b1a27152615270526052a251a051a6215021))).map Grid.toRows)
private def box30597_3_gram43_run0 : Option (Grid 12) := box30597_3_gram43_run0Rows.map Grid.ofRows
private theorem box30597_3_gram43_run0_eq : (box30597_3_gram42_left.bind (run row30597Orientation.signs 32 0xa0b6a675b083a083b371a3703170a78573857380b8618061537053a885a781a7a78585ba7354b871537081a7817585a7b5725471b761a7515310b1a27152615270526052a251a051a6215021)) = box30597_3_gram43_run0 := by decide +kernel

private def box30597_3_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_3_gram43_run0.bind (run row30597Orientation.signs 6 0xa0b6a675b083a083b371a370))).map Grid.toRows)
private def box30597_3_gram43_run32 : Option (Grid 12) := box30597_3_gram43_run32Rows.map Grid.ofRows
private theorem box30597_3_gram43_run32_eq : (box30597_3_gram43_run0.bind (run row30597Orientation.signs 6 0xa0b6a675b083a083b371a370)) = box30597_3_gram43_run32 := by decide +kernel

private theorem box30597_3_gram43_run : box30597_3_gram42_left.bind (run row30597Orientation.signs 38 0xa0b6a675b083a083b371a3703170a78573857380b8618061537053a885a781a7a78585ba7354b871537081a7817585a7b5725471b761a7515310b1a27152615270526052a251a051a6215021) = box30597_3_gram43_run32 :=
  run_from_eq row30597Orientation.signs 32 6 0xa0b6a675b083a083b371a3703170a78573857380b8618061537053a885a781a7a78585ba7354b871537081a7817585a7b5725471b761a7515310b1a27152615270526052a251a051a6215021 box30597_3_gram43_run0_eq (box30597_3_gram43_run32_eq)

def box30597_3_gram43 : Tree 12 := .close 38 0xa0b6a675b083a083b371a3703170a78573857380b8618061537053a885a781a7a78585ba7354b871537081a7817585a7b5725471b761a7515310b1a27152615270526052a251a051a6215021
private theorem box30597_3_gram43_checked : box30597_3_gram43.checkToFrom row30597Orientation.signs (fun _ => false) box30597_3_gram42_left = true :=
  Tree.checkToFrom_close_eq box30597_3_gram43_run (by decide +kernel)

private def box30597_3_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_3_gram42_right.bind (run row30597Orientation.signs 8 0xa18781a5857181a7817585a7a7517152))).map Grid.toRows)
private def box30597_3_gram44_run0 : Option (Grid 12) := box30597_3_gram44_run0Rows.map Grid.ofRows
private theorem box30597_3_gram44_run0_eq : (box30597_3_gram42_right.bind (run row30597Orientation.signs 8 0xa18781a5857181a7817585a7a7517152)) = box30597_3_gram44_run0 := by decide +kernel

private theorem box30597_3_gram44_run : box30597_3_gram42_right.bind (run row30597Orientation.signs 8 0xa18781a5857181a7817585a7a7517152) = box30597_3_gram44_run0 :=
  box30597_3_gram44_run0_eq

def box30597_3_gram44 : Tree 12 := .close 8 0xa18781a5857181a7817585a7a7517152
private theorem box30597_3_gram44_checked : box30597_3_gram44.checkToFrom row30597Orientation.signs (fun _ => false) box30597_3_gram42_right = true :=
  Tree.checkToFrom_close_eq box30597_3_gram44_run (by decide +kernel)

def box30597_3_gram42 : Tree 12 := .split 0 0x0 1 2 (163597508055366) box30597_3_gram43 box30597_3_gram44
private theorem box30597_3_gram42_checked : box30597_3_gram42.checkToFrom row30597Orientation.signs (fun _ => false) box30597_3_gram41_left = true :=
  Tree.checkToFrom_split_eq box30597_3_gram42_run box30597_3_gram42_left_eq box30597_3_gram42_right_eq box30597_3_gram43_checked box30597_3_gram44_checked

private def box30597_3_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_3_gram41_right.bind (run row30597Orientation.signs 5 0x817585a781a5a675a751))).map Grid.toRows)
private def box30597_3_gram45_run0 : Option (Grid 12) := box30597_3_gram45_run0Rows.map Grid.ofRows
private theorem box30597_3_gram45_run0_eq : (box30597_3_gram41_right.bind (run row30597Orientation.signs 5 0x817585a781a5a675a751)) = box30597_3_gram45_run0 := by decide +kernel

private theorem box30597_3_gram45_run : box30597_3_gram41_right.bind (run row30597Orientation.signs 5 0x817585a781a5a675a751) = box30597_3_gram45_run0 :=
  box30597_3_gram45_run0_eq

private def box30597_3_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_3_gram45_run0 0 0 1 2 (163597508055366) false).map Grid.toRows)
private def box30597_3_gram45_left : Option (Grid 12) := box30597_3_gram45_leftRows.map Grid.ofRows
private theorem box30597_3_gram45_left_eq : splitChild? row30597Orientation.signs box30597_3_gram45_run0 0 0 1 2 (163597508055366) false = box30597_3_gram45_left := by decide +kernel

private def box30597_3_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_3_gram45_run0 0 0 1 2 (163597508055366) true).map Grid.toRows)
private def box30597_3_gram45_right : Option (Grid 12) := box30597_3_gram45_rightRows.map Grid.ofRows
private theorem box30597_3_gram45_right_eq : splitChild? row30597Orientation.signs box30597_3_gram45_run0 0 0 1 2 (163597508055366) true = box30597_3_gram45_right := by decide +kernel

private def box30597_3_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_3_gram45_left.bind (run row30597Orientation.signs 8 0xa18781a5857181a6a675a75171526152))).map Grid.toRows)
private def box30597_3_gram46_run0 : Option (Grid 12) := box30597_3_gram46_run0Rows.map Grid.ofRows
private theorem box30597_3_gram46_run0_eq : (box30597_3_gram45_left.bind (run row30597Orientation.signs 8 0xa18781a5857181a6a675a75171526152)) = box30597_3_gram46_run0 := by decide +kernel

private theorem box30597_3_gram46_run : box30597_3_gram45_left.bind (run row30597Orientation.signs 8 0xa18781a5857181a6a675a75171526152) = box30597_3_gram46_run0 :=
  box30597_3_gram46_run0_eq

def box30597_3_gram46 : Tree 12 := .close 8 0xa18781a5857181a6a675a75171526152
private theorem box30597_3_gram46_checked : box30597_3_gram46.checkToFrom row30597Orientation.signs (fun _ => false) box30597_3_gram45_left = true :=
  Tree.checkToFrom_close_eq box30597_3_gram46_run (by decide +kernel)

private def box30597_3_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_3_gram45_right.bind (run row30597Orientation.signs 10 0xa185817585a1857181a781a681756175a6b27152))).map Grid.toRows)
private def box30597_3_gram47_run0 : Option (Grid 12) := box30597_3_gram47_run0Rows.map Grid.ofRows
private theorem box30597_3_gram47_run0_eq : (box30597_3_gram45_right.bind (run row30597Orientation.signs 10 0xa185817585a1857181a781a681756175a6b27152)) = box30597_3_gram47_run0 := by decide +kernel

private theorem box30597_3_gram47_run : box30597_3_gram45_right.bind (run row30597Orientation.signs 10 0xa185817585a1857181a781a681756175a6b27152) = box30597_3_gram47_run0 :=
  box30597_3_gram47_run0_eq

def box30597_3_gram47 : Tree 12 := .close 10 0xa185817585a1857181a781a681756175a6b27152
private theorem box30597_3_gram47_checked : box30597_3_gram47.checkToFrom row30597Orientation.signs (fun _ => false) box30597_3_gram45_right = true :=
  Tree.checkToFrom_close_eq box30597_3_gram47_run (by decide +kernel)

def box30597_3_gram45 : Tree 12 := .split 5 0x817585a781a5a675a751 1 2 (163597508055366) box30597_3_gram46 box30597_3_gram47
private theorem box30597_3_gram45_checked : box30597_3_gram45.checkToFrom row30597Orientation.signs (fun _ => false) box30597_3_gram41_right = true :=
  Tree.checkToFrom_split_eq box30597_3_gram45_run box30597_3_gram45_left_eq box30597_3_gram45_right_eq box30597_3_gram46_checked box30597_3_gram47_checked

def box30597_3_gram41 : Tree 12 := .split 3 0xb06271523120 1 10 (145780115578206) box30597_3_gram42 box30597_3_gram45
private theorem box30597_3_gram41_checked : box30597_3_gram41.checkToFrom row30597Orientation.signs (fun _ => false) box30597_3_gram31_right = true :=
  Tree.checkToFrom_split_eq box30597_3_gram41_run box30597_3_gram41_left_eq box30597_3_gram41_right_eq box30597_3_gram42_checked box30597_3_gram45_checked

def box30597_3_gram31 : Tree 12 := .split 0 0x0 1 2 (146957860279123) box30597_3_gram32 box30597_3_gram41
private theorem box30597_3_gram31_checked : box30597_3_gram31.checkToFrom row30597Orientation.signs (fun _ => false) box30597_3_gram30_left = true :=
  Tree.checkToFrom_split_eq box30597_3_gram31_run box30597_3_gram31_left_eq box30597_3_gram31_right_eq box30597_3_gram32_checked box30597_3_gram41_checked

private theorem box30597_3_gram48_run : box30597_3_gram30_right.bind (run row30597Orientation.signs 0 0x0) = box30597_3_gram30_right :=
  run_from_zero row30597Orientation.signs 0 box30597_3_gram30_right

private def box30597_3_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_3_gram30_right 0 0 1 2 (146957860279123) false).map Grid.toRows)
private def box30597_3_gram48_left : Option (Grid 12) := box30597_3_gram48_leftRows.map Grid.ofRows
private theorem box30597_3_gram48_left_eq : splitChild? row30597Orientation.signs box30597_3_gram30_right 0 0 1 2 (146957860279123) false = box30597_3_gram48_left := by decide +kernel

private def box30597_3_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_3_gram30_right 0 0 1 2 (146957860279123) true).map Grid.toRows)
private def box30597_3_gram48_right : Option (Grid 12) := box30597_3_gram48_rightRows.map Grid.ofRows
private theorem box30597_3_gram48_right_eq : splitChild? row30597Orientation.signs box30597_3_gram30_right 0 0 1 2 (146957860279123) true = box30597_3_gram48_right := by decide +kernel

private def box30597_3_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_3_gram48_left.bind (run row30597Orientation.signs 3 0x5471b0627152))).map Grid.toRows)
private def box30597_3_gram49_run0 : Option (Grid 12) := box30597_3_gram49_run0Rows.map Grid.ofRows
private theorem box30597_3_gram49_run0_eq : (box30597_3_gram48_left.bind (run row30597Orientation.signs 3 0x5471b0627152)) = box30597_3_gram49_run0 := by decide +kernel

private theorem box30597_3_gram49_run : box30597_3_gram48_left.bind (run row30597Orientation.signs 3 0x5471b0627152) = box30597_3_gram49_run0 :=
  box30597_3_gram49_run0_eq

private def box30597_3_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_3_gram49_run0 0 0 1 10 (185437123036898) false).map Grid.toRows)
private def box30597_3_gram49_left : Option (Grid 12) := box30597_3_gram49_leftRows.map Grid.ofRows
private theorem box30597_3_gram49_left_eq : splitChild? row30597Orientation.signs box30597_3_gram49_run0 0 0 1 10 (185437123036898) false = box30597_3_gram49_left := by decide +kernel

private def box30597_3_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_3_gram49_run0 0 0 1 10 (185437123036898) true).map Grid.toRows)
private def box30597_3_gram49_right : Option (Grid 12) := box30597_3_gram49_rightRows.map Grid.ofRows
private theorem box30597_3_gram49_right_eq : splitChild? row30597Orientation.signs box30597_3_gram49_run0 0 0 1 10 (185437123036898) true = box30597_3_gram49_right := by decide +kernel

private theorem box30597_3_gram50_run : box30597_3_gram49_left.bind (run row30597Orientation.signs 0 0x0) = box30597_3_gram49_left :=
  run_from_zero row30597Orientation.signs 0 box30597_3_gram49_left

private def box30597_3_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_3_gram49_left 0 0 1 2 (130318212502880) false).map Grid.toRows)
private def box30597_3_gram50_left : Option (Grid 12) := box30597_3_gram50_leftRows.map Grid.ofRows
private theorem box30597_3_gram50_left_eq : splitChild? row30597Orientation.signs box30597_3_gram49_left 0 0 1 2 (130318212502880) false = box30597_3_gram50_left := by decide +kernel

private def box30597_3_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_3_gram49_left 0 0 1 2 (130318212502880) true).map Grid.toRows)
private def box30597_3_gram50_right : Option (Grid 12) := box30597_3_gram50_rightRows.map Grid.ofRows
private theorem box30597_3_gram50_right_eq : splitChild? row30597Orientation.signs box30597_3_gram49_left 0 0 1 2 (130318212502880) true = box30597_3_gram50_right := by decide +kernel

private def box30597_3_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_3_gram50_left.bind (run row30597Orientation.signs 32 0xb06363b131b0b3706370b16073a8b09363519041b370a370537073a891b79764b321a3203120407664755471b761b061a75132706410b1a271526152705260524052a251a0515021))).map Grid.toRows)
private def box30597_3_gram51_run0 : Option (Grid 12) := box30597_3_gram51_run0Rows.map Grid.ofRows
private theorem box30597_3_gram51_run0_eq : (box30597_3_gram50_left.bind (run row30597Orientation.signs 32 0xb06363b131b0b3706370b16073a8b09363519041b370a370537073a891b79764b321a3203120407664755471b761b061a75132706410b1a271526152705260524052a251a0515021)) = box30597_3_gram51_run0 := by decide +kernel

private def box30597_3_gram51_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_3_gram51_run0.bind (run row30597Orientation.signs 4 0xb06363b131b0b370))).map Grid.toRows)
private def box30597_3_gram51_run32 : Option (Grid 12) := box30597_3_gram51_run32Rows.map Grid.ofRows
private theorem box30597_3_gram51_run32_eq : (box30597_3_gram51_run0.bind (run row30597Orientation.signs 4 0xb06363b131b0b370)) = box30597_3_gram51_run32 := by decide +kernel

private theorem box30597_3_gram51_run : box30597_3_gram50_left.bind (run row30597Orientation.signs 36 0xb06363b131b0b3706370b16073a8b09363519041b370a370537073a891b79764b321a3203120407664755471b761b061a75132706410b1a271526152705260524052a251a0515021) = box30597_3_gram51_run32 :=
  run_from_eq row30597Orientation.signs 32 4 0xb06363b131b0b3706370b16073a8b09363519041b370a370537073a891b79764b321a3203120407664755471b761b061a75132706410b1a271526152705260524052a251a0515021 box30597_3_gram51_run0_eq (box30597_3_gram51_run32_eq)

def box30597_3_gram51 : Tree 12 := .close 36 0xb06363b131b0b3706370b16073a8b09363519041b370a370537073a891b79764b321a3203120407664755471b761b061a75132706410b1a271526152705260524052a251a0515021
private theorem box30597_3_gram51_checked : box30597_3_gram51.checkToFrom row30597Orientation.signs (fun _ => false) box30597_3_gram50_left = true :=
  Tree.checkToFrom_close_eq box30597_3_gram51_run (by decide +kernel)

private def box30597_3_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_3_gram50_right.bind (run row30597Orientation.signs 22 0x81a58175857185a781a781a5a78585bab861816080a7b576b761a751b1a27152615270526052a251a0515021))).map Grid.toRows)
private def box30597_3_gram52_run0 : Option (Grid 12) := box30597_3_gram52_run0Rows.map Grid.ofRows
private theorem box30597_3_gram52_run0_eq : (box30597_3_gram50_right.bind (run row30597Orientation.signs 22 0x81a58175857185a781a781a5a78585bab861816080a7b576b761a751b1a27152615270526052a251a0515021)) = box30597_3_gram52_run0 := by decide +kernel

private theorem box30597_3_gram52_run : box30597_3_gram50_right.bind (run row30597Orientation.signs 22 0x81a58175857185a781a781a5a78585bab861816080a7b576b761a751b1a27152615270526052a251a0515021) = box30597_3_gram52_run0 :=
  box30597_3_gram52_run0_eq

def box30597_3_gram52 : Tree 12 := .close 22 0x81a58175857185a781a781a5a78585bab861816080a7b576b761a751b1a27152615270526052a251a0515021
private theorem box30597_3_gram52_checked : box30597_3_gram52.checkToFrom row30597Orientation.signs (fun _ => false) box30597_3_gram50_right = true :=
  Tree.checkToFrom_close_eq box30597_3_gram52_run (by decide +kernel)

def box30597_3_gram50 : Tree 12 := .split 0 0x0 1 2 (130318212502880) box30597_3_gram51 box30597_3_gram52
private theorem box30597_3_gram50_checked : box30597_3_gram50.checkToFrom row30597Orientation.signs (fun _ => false) box30597_3_gram49_left = true :=
  Tree.checkToFrom_split_eq box30597_3_gram50_run box30597_3_gram50_left_eq box30597_3_gram50_right_eq box30597_3_gram51_checked box30597_3_gram52_checked

private def box30597_3_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_3_gram49_right.bind (run row30597Orientation.signs 3 0x81a585a7a751))).map Grid.toRows)
private def box30597_3_gram53_run0 : Option (Grid 12) := box30597_3_gram53_run0Rows.map Grid.ofRows
private theorem box30597_3_gram53_run0_eq : (box30597_3_gram49_right.bind (run row30597Orientation.signs 3 0x81a585a7a751)) = box30597_3_gram53_run0 := by decide +kernel

private theorem box30597_3_gram53_run : box30597_3_gram49_right.bind (run row30597Orientation.signs 3 0x81a585a7a751) = box30597_3_gram53_run0 :=
  box30597_3_gram53_run0_eq

private def box30597_3_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_3_gram53_run0 0 0 1 2 (130318212502880) false).map Grid.toRows)
private def box30597_3_gram53_left : Option (Grid 12) := box30597_3_gram53_leftRows.map Grid.ofRows
private theorem box30597_3_gram53_left_eq : splitChild? row30597Orientation.signs box30597_3_gram53_run0 0 0 1 2 (130318212502880) false = box30597_3_gram53_left := by decide +kernel

private def box30597_3_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_3_gram53_run0 0 0 1 2 (130318212502880) true).map Grid.toRows)
private def box30597_3_gram53_right : Option (Grid 12) := box30597_3_gram53_rightRows.map Grid.ofRows
private theorem box30597_3_gram53_right_eq : splitChild? row30597Orientation.signs box30597_3_gram53_run0 0 0 1 2 (130318212502880) true = box30597_3_gram53_right := by decide +kernel

private def box30597_3_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_3_gram53_left.bind (run row30597Orientation.signs 31 0x70b6b073b73073a8b083b8618061b370a37073a880a7a7858175a32085bab576b861b761a7513270816080a7b1a2b0a27152615270526052a251a0515021))).map Grid.toRows)
private def box30597_3_gram54_run0 : Option (Grid 12) := box30597_3_gram54_run0Rows.map Grid.ofRows
private theorem box30597_3_gram54_run0_eq : (box30597_3_gram53_left.bind (run row30597Orientation.signs 31 0x70b6b073b73073a8b083b8618061b370a37073a880a7a7858175a32085bab576b861b761a7513270816080a7b1a2b0a27152615270526052a251a0515021)) = box30597_3_gram54_run0 := by decide +kernel

private theorem box30597_3_gram54_run : box30597_3_gram53_left.bind (run row30597Orientation.signs 31 0x70b6b073b73073a8b083b8618061b370a37073a880a7a7858175a32085bab576b861b761a7513270816080a7b1a2b0a27152615270526052a251a0515021) = box30597_3_gram54_run0 :=
  box30597_3_gram54_run0_eq

def box30597_3_gram54 : Tree 12 := .close 31 0x70b6b073b73073a8b083b8618061b370a37073a880a7a7858175a32085bab576b861b761a7513270816080a7b1a2b0a27152615270526052a251a0515021
private theorem box30597_3_gram54_checked : box30597_3_gram54.checkToFrom row30597Orientation.signs (fun _ => false) box30597_3_gram53_left = true :=
  Tree.checkToFrom_close_eq box30597_3_gram54_run (by decide +kernel)

private def box30597_3_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_3_gram53_right.bind (run row30597Orientation.signs 10 0x75a88571816080a7a751715270526052a0515021))).map Grid.toRows)
private def box30597_3_gram55_run0 : Option (Grid 12) := box30597_3_gram55_run0Rows.map Grid.ofRows
private theorem box30597_3_gram55_run0_eq : (box30597_3_gram53_right.bind (run row30597Orientation.signs 10 0x75a88571816080a7a751715270526052a0515021)) = box30597_3_gram55_run0 := by decide +kernel

private theorem box30597_3_gram55_run : box30597_3_gram53_right.bind (run row30597Orientation.signs 10 0x75a88571816080a7a751715270526052a0515021) = box30597_3_gram55_run0 :=
  box30597_3_gram55_run0_eq

def box30597_3_gram55 : Tree 12 := .close 10 0x75a88571816080a7a751715270526052a0515021
private theorem box30597_3_gram55_checked : box30597_3_gram55.checkToFrom row30597Orientation.signs (fun _ => false) box30597_3_gram53_right = true :=
  Tree.checkToFrom_close_eq box30597_3_gram55_run (by decide +kernel)

def box30597_3_gram53 : Tree 12 := .split 3 0x81a585a7a751 1 2 (130318212502880) box30597_3_gram54 box30597_3_gram55
private theorem box30597_3_gram53_checked : box30597_3_gram53.checkToFrom row30597Orientation.signs (fun _ => false) box30597_3_gram49_right = true :=
  Tree.checkToFrom_split_eq box30597_3_gram53_run box30597_3_gram53_left_eq box30597_3_gram53_right_eq box30597_3_gram54_checked box30597_3_gram55_checked

def box30597_3_gram49 : Tree 12 := .split 3 0x5471b0627152 1 10 (185437123036898) box30597_3_gram50 box30597_3_gram53
private theorem box30597_3_gram49_checked : box30597_3_gram49.checkToFrom row30597Orientation.signs (fun _ => false) box30597_3_gram48_left = true :=
  Tree.checkToFrom_split_eq box30597_3_gram49_run box30597_3_gram49_left_eq box30597_3_gram49_right_eq box30597_3_gram50_checked box30597_3_gram53_checked

private def box30597_3_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_3_gram48_right.bind (run row30597Orientation.signs 3 0x85a7a7517152))).map Grid.toRows)
private def box30597_3_gram56_run0 : Option (Grid 12) := box30597_3_gram56_run0Rows.map Grid.ofRows
private theorem box30597_3_gram56_run0_eq : (box30597_3_gram48_right.bind (run row30597Orientation.signs 3 0x85a7a7517152)) = box30597_3_gram56_run0 := by decide +kernel

private theorem box30597_3_gram56_run : box30597_3_gram48_right.bind (run row30597Orientation.signs 3 0x85a7a7517152) = box30597_3_gram56_run0 :=
  box30597_3_gram56_run0_eq

private def box30597_3_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_3_gram56_run0 0 0 1 10 (185437123036898) false).map Grid.toRows)
private def box30597_3_gram56_left : Option (Grid 12) := box30597_3_gram56_leftRows.map Grid.ofRows
private theorem box30597_3_gram56_left_eq : splitChild? row30597Orientation.signs box30597_3_gram56_run0 0 0 1 10 (185437123036898) false = box30597_3_gram56_left := by decide +kernel

private def box30597_3_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_3_gram56_run0 0 0 1 10 (185437123036898) true).map Grid.toRows)
private def box30597_3_gram56_right : Option (Grid 12) := box30597_3_gram56_rightRows.map Grid.ofRows
private theorem box30597_3_gram56_right_eq : splitChild? row30597Orientation.signs box30597_3_gram56_run0 0 0 1 10 (185437123036898) true = box30597_3_gram56_right := by decide +kernel

private def box30597_3_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_3_gram56_left.bind (run row30597Orientation.signs 12 0xa18781a58571a75171a885a781a681a5a6758175a6b2a751))).map Grid.toRows)
private def box30597_3_gram57_run0 : Option (Grid 12) := box30597_3_gram57_run0Rows.map Grid.ofRows
private theorem box30597_3_gram57_run0_eq : (box30597_3_gram56_left.bind (run row30597Orientation.signs 12 0xa18781a58571a75171a885a781a681a5a6758175a6b2a751)) = box30597_3_gram57_run0 := by decide +kernel

private theorem box30597_3_gram57_run : box30597_3_gram56_left.bind (run row30597Orientation.signs 12 0xa18781a58571a75171a885a781a681a5a6758175a6b2a751) = box30597_3_gram57_run0 :=
  box30597_3_gram57_run0_eq

def box30597_3_gram57 : Tree 12 := .close 12 0xa18781a58571a75171a885a781a681a5a6758175a6b2a751
private theorem box30597_3_gram57_checked : box30597_3_gram57.checkToFrom row30597Orientation.signs (fun _ => false) box30597_3_gram56_left = true :=
  Tree.checkToFrom_close_eq box30597_3_gram57_run (by decide +kernel)

private def box30597_3_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_3_gram56_right.bind (run row30597Orientation.signs 10 0xa18781a5a7858175857171a885a781a58175a751))).map Grid.toRows)
private def box30597_3_gram58_run0 : Option (Grid 12) := box30597_3_gram58_run0Rows.map Grid.ofRows
private theorem box30597_3_gram58_run0_eq : (box30597_3_gram56_right.bind (run row30597Orientation.signs 10 0xa18781a5a7858175857171a885a781a58175a751)) = box30597_3_gram58_run0 := by decide +kernel

private theorem box30597_3_gram58_run : box30597_3_gram56_right.bind (run row30597Orientation.signs 10 0xa18781a5a7858175857171a885a781a58175a751) = box30597_3_gram58_run0 :=
  box30597_3_gram58_run0_eq

def box30597_3_gram58 : Tree 12 := .close 10 0xa18781a5a7858175857171a885a781a58175a751
private theorem box30597_3_gram58_checked : box30597_3_gram58.checkToFrom row30597Orientation.signs (fun _ => false) box30597_3_gram56_right = true :=
  Tree.checkToFrom_close_eq box30597_3_gram58_run (by decide +kernel)

def box30597_3_gram56 : Tree 12 := .split 3 0x85a7a7517152 1 10 (185437123036898) box30597_3_gram57 box30597_3_gram58
private theorem box30597_3_gram56_checked : box30597_3_gram56.checkToFrom row30597Orientation.signs (fun _ => false) box30597_3_gram48_right = true :=
  Tree.checkToFrom_split_eq box30597_3_gram56_run box30597_3_gram56_left_eq box30597_3_gram56_right_eq box30597_3_gram57_checked box30597_3_gram58_checked

def box30597_3_gram48 : Tree 12 := .split 0 0x0 1 2 (146957860279123) box30597_3_gram49 box30597_3_gram56
private theorem box30597_3_gram48_checked : box30597_3_gram48.checkToFrom row30597Orientation.signs (fun _ => false) box30597_3_gram30_right = true :=
  Tree.checkToFrom_split_eq box30597_3_gram48_run box30597_3_gram48_left_eq box30597_3_gram48_right_eq box30597_3_gram49_checked box30597_3_gram56_checked

def box30597_3_gram30 : Tree 12 := .split 1 0x3210 1 10 (165608619307552) box30597_3_gram31 box30597_3_gram48
private theorem box30597_3_gram30_checked : box30597_3_gram30.checkToFrom row30597Orientation.signs (fun _ => false) box30597_3_gram28_right = true :=
  Tree.checkToFrom_split_eq box30597_3_gram30_run box30597_3_gram30_left_eq box30597_3_gram30_right_eq box30597_3_gram31_checked box30597_3_gram48_checked

def box30597_3_gram28 : Tree 12 := .split 2 0xb1a581a5 1 2 (113678564726637) box30597_3_gram29 box30597_3_gram30
theorem box30597_3_gram28_checked : box30597_3_gram28.checkToFrom row30597Orientation.signs (fun _ => false) box30597_3_gram0_right = true :=
  Tree.checkToFrom_split_eq box30597_3_gram28_run box30597_3_gram28_left_eq box30597_3_gram28_right_eq box30597_3_gram29_checked box30597_3_gram30_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
