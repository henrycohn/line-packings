module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30597Box00.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30597Box00.Bounds

/-! # Gram checks for row 30597 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30597_0_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_0_gram0_right.bind (run row30597Orientation.signs 2 0xb1a581a5))).map Grid.toRows)
private def box30597_0_gram26_run0 : Option (Grid 12) := box30597_0_gram26_run0Rows.map Grid.ofRows
private theorem box30597_0_gram26_run0_eq : (box30597_0_gram0_right.bind (run row30597Orientation.signs 2 0xb1a581a5)) = box30597_0_gram26_run0 := by decide +kernel

private theorem box30597_0_gram26_run : box30597_0_gram0_right.bind (run row30597Orientation.signs 2 0xb1a581a5) = box30597_0_gram26_run0 :=
  box30597_0_gram26_run0_eq

private def box30597_0_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_0_gram26_run0 0 0 1 2 (113976041079460) false).map Grid.toRows)
private def box30597_0_gram26_left : Option (Grid 12) := box30597_0_gram26_leftRows.map Grid.ofRows
private theorem box30597_0_gram26_left_eq : splitChild? row30597Orientation.signs box30597_0_gram26_run0 0 0 1 2 (113976041079460) false = box30597_0_gram26_left := by decide +kernel

private def box30597_0_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_0_gram26_run0 0 0 1 2 (113976041079460) true).map Grid.toRows)
private def box30597_0_gram26_right : Option (Grid 12) := box30597_0_gram26_rightRows.map Grid.ofRows
private theorem box30597_0_gram26_right_eq : splitChild? row30597Orientation.signs box30597_0_gram26_run0 0 0 1 2 (113976041079460) true = box30597_0_gram26_right := by decide +kernel

private def box30597_0_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_0_gram26_left.bind (run row30597Orientation.signs 32 0xa086a675807585a4a7548063a4b2b4a2b49263b18471b261a051b16081603160921063b990b791b642758175217596749274917497649754a2547154b093b1a25471b361a621a421b170b76095403120961090b77154b093a4b2b06271526152705260525471b36140519541904163215021402163703270b760914031203210b4766475427521759075b0949574917497647154b1a2b06271526152705260525471b7614051b3215021402132706350532031203210b47664754275217596747154b1a2715270526052547150213270647521754075715454717154715270525471502121757154715254712176617571546452715254717162))).map Grid.toRows)
private def box30597_0_gram27_run0 : Option (Grid 12) := box30597_0_gram27_run0Rows.map Grid.ofRows
private theorem box30597_0_gram27_run0_eq : (box30597_0_gram26_left.bind (run row30597Orientation.signs 32 0xa086a675807585a4a7548063a4b2b4a2b49263b18471b261a051b16081603160921063b990b791b642758175217596749274917497649754a2547154b093b1a25471b361a621a421b170b76095403120961090b77154b093a4b2b06271526152705260525471b36140519541904163215021402163703270b760914031203210b4766475427521759075b0949574917497647154b1a2b06271526152705260525471b7614051b3215021402132706350532031203210b47664754275217596747154b1a2715270526052547150213270647521754075715454717154715270525471502121757154715254712176617571546452715254717162)) = box30597_0_gram27_run0 := by decide +kernel

private def box30597_0_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_0_gram27_run0.bind (run row30597Orientation.signs 32 0xa086a675807585a4a7548063a4b2b4a2b49263b18471b261a051b16081603160921063b990b791b642758175217596749274917497649754a2547154b093b1a25471b361a621a421b170b76095403120961090b77154b093a4b2b06271526152705260525471b36140519541904163215021402163703270b760914031203210b4766475427521759075b0949574917497647154b1a2b06271526152705260525471b7614051b3215021402132706350532031203210b4766475))).map Grid.toRows)
private def box30597_0_gram27_run32 : Option (Grid 12) := box30597_0_gram27_run32Rows.map Grid.ofRows
private theorem box30597_0_gram27_run32_eq : (box30597_0_gram27_run0.bind (run row30597Orientation.signs 32 0xa086a675807585a4a7548063a4b2b4a2b49263b18471b261a051b16081603160921063b990b791b642758175217596749274917497649754a2547154b093b1a25471b361a621a421b170b76095403120961090b77154b093a4b2b06271526152705260525471b36140519541904163215021402163703270b760914031203210b4766475427521759075b0949574917497647154b1a2b06271526152705260525471b7614051b3215021402132706350532031203210b4766475)) = box30597_0_gram27_run32 := by decide +kernel

private def box30597_0_gram27_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_0_gram27_run32.bind (run row30597Orientation.signs 32 0xa086a675807585a4a7548063a4b2b4a2b49263b18471b261a051b16081603160921063b990b791b642758175217596749274917497649754a2547154b093b1a25471b361a621a421b170b76095403120961090b77154b093a4b2b06271526152705260525471b36140519541904163215021402163703270b760))).map Grid.toRows)
private def box30597_0_gram27_run64 : Option (Grid 12) := box30597_0_gram27_run64Rows.map Grid.ofRows
private theorem box30597_0_gram27_run64_eq : (box30597_0_gram27_run32.bind (run row30597Orientation.signs 32 0xa086a675807585a4a7548063a4b2b4a2b49263b18471b261a051b16081603160921063b990b791b642758175217596749274917497649754a2547154b093b1a25471b361a621a421b170b76095403120961090b77154b093a4b2b06271526152705260525471b36140519541904163215021402163703270b760)) = box30597_0_gram27_run64 := by decide +kernel

private def box30597_0_gram27_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_0_gram27_run64.bind (run row30597Orientation.signs 29 0xa086a675807585a4a7548063a4b2b4a2b49263b18471b261a051b16081603160921063b990b791b642758175217596749274917497649754a254))).map Grid.toRows)
private def box30597_0_gram27_run96 : Option (Grid 12) := box30597_0_gram27_run96Rows.map Grid.ofRows
private theorem box30597_0_gram27_run96_eq : (box30597_0_gram27_run64.bind (run row30597Orientation.signs 29 0xa086a675807585a4a7548063a4b2b4a2b49263b18471b261a051b16081603160921063b990b791b642758175217596749274917497649754a254)) = box30597_0_gram27_run96 := by decide +kernel

private theorem box30597_0_gram27_run : box30597_0_gram26_left.bind (run row30597Orientation.signs 125 0xa086a675807585a4a7548063a4b2b4a2b49263b18471b261a051b16081603160921063b990b791b642758175217596749274917497649754a2547154b093b1a25471b361a621a421b170b76095403120961090b77154b093a4b2b06271526152705260525471b36140519541904163215021402163703270b760914031203210b4766475427521759075b0949574917497647154b1a2b06271526152705260525471b7614051b3215021402132706350532031203210b47664754275217596747154b1a2715270526052547150213270647521754075715454717154715270525471502121757154715254712176617571546452715254717162) = box30597_0_gram27_run96 :=
  run_from_eq row30597Orientation.signs 32 93 0xa086a675807585a4a7548063a4b2b4a2b49263b18471b261a051b16081603160921063b990b791b642758175217596749274917497649754a2547154b093b1a25471b361a621a421b170b76095403120961090b77154b093a4b2b06271526152705260525471b36140519541904163215021402163703270b760914031203210b4766475427521759075b0949574917497647154b1a2b06271526152705260525471b7614051b3215021402132706350532031203210b47664754275217596747154b1a2715270526052547150213270647521754075715454717154715270525471502121757154715254712176617571546452715254717162 box30597_0_gram27_run0_eq (run_from_eq row30597Orientation.signs 32 61 0xa086a675807585a4a7548063a4b2b4a2b49263b18471b261a051b16081603160921063b990b791b642758175217596749274917497649754a2547154b093b1a25471b361a621a421b170b76095403120961090b77154b093a4b2b06271526152705260525471b36140519541904163215021402163703270b760914031203210b4766475427521759075b0949574917497647154b1a2b06271526152705260525471b7614051b3215021402132706350532031203210b4766475 box30597_0_gram27_run32_eq (run_from_eq row30597Orientation.signs 32 29 0xa086a675807585a4a7548063a4b2b4a2b49263b18471b261a051b16081603160921063b990b791b642758175217596749274917497649754a2547154b093b1a25471b361a621a421b170b76095403120961090b77154b093a4b2b06271526152705260525471b36140519541904163215021402163703270b760 box30597_0_gram27_run64_eq (box30597_0_gram27_run96_eq)))

def box30597_0_gram27 : Tree 12 := .close 125 0xa086a675807585a4a7548063a4b2b4a2b49263b18471b261a051b16081603160921063b990b791b642758175217596749274917497649754a2547154b093b1a25471b361a621a421b170b76095403120961090b77154b093a4b2b06271526152705260525471b36140519541904163215021402163703270b760914031203210b4766475427521759075b0949574917497647154b1a2b06271526152705260525471b7614051b3215021402132706350532031203210b47664754275217596747154b1a2715270526052547150213270647521754075715454717154715270525471502121757154715254712176617571546452715254717162
private theorem box30597_0_gram27_checked : box30597_0_gram27.checkToFrom row30597Orientation.signs (fun _ => false) box30597_0_gram26_left = true :=
  Tree.checkToFrom_close_eq box30597_0_gram27_run (by decide +kernel)

private def box30597_0_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_0_gram26_right.bind (run row30597Orientation.signs 1 0x3210))).map Grid.toRows)
private def box30597_0_gram28_run0 : Option (Grid 12) := box30597_0_gram28_run0Rows.map Grid.ofRows
private theorem box30597_0_gram28_run0_eq : (box30597_0_gram26_right.bind (run row30597Orientation.signs 1 0x3210)) = box30597_0_gram28_run0 := by decide +kernel

private theorem box30597_0_gram28_run : box30597_0_gram26_right.bind (run row30597Orientation.signs 1 0x3210) = box30597_0_gram28_run0 :=
  box30597_0_gram28_run0_eq

private def box30597_0_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_0_gram28_run0 0 0 1 10 (162673533717889) false).map Grid.toRows)
private def box30597_0_gram28_left : Option (Grid 12) := box30597_0_gram28_leftRows.map Grid.ofRows
private theorem box30597_0_gram28_left_eq : splitChild? row30597Orientation.signs box30597_0_gram28_run0 0 0 1 10 (162673533717889) false = box30597_0_gram28_left := by decide +kernel

private def box30597_0_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_0_gram28_run0 0 0 1 10 (162673533717889) true).map Grid.toRows)
private def box30597_0_gram28_right : Option (Grid 12) := box30597_0_gram28_rightRows.map Grid.ofRows
private theorem box30597_0_gram28_right_eq : splitChild? row30597Orientation.signs box30597_0_gram28_run0 0 0 1 10 (162673533717889) true = box30597_0_gram28_right := by decide +kernel

private theorem box30597_0_gram29_run : box30597_0_gram28_left.bind (run row30597Orientation.signs 0 0x0) = box30597_0_gram28_left :=
  run_from_zero row30597Orientation.signs 0 box30597_0_gram28_left

private def box30597_0_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_0_gram28_left 0 0 1 2 (148743819642236) false).map Grid.toRows)
private def box30597_0_gram29_left : Option (Grid 12) := box30597_0_gram29_leftRows.map Grid.ofRows
private theorem box30597_0_gram29_left_eq : splitChild? row30597Orientation.signs box30597_0_gram28_left 0 0 1 2 (148743819642236) false = box30597_0_gram29_left := by decide +kernel

private def box30597_0_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_0_gram28_left 0 0 1 2 (148743819642236) true).map Grid.toRows)
private def box30597_0_gram29_right : Option (Grid 12) := box30597_0_gram29_rightRows.map Grid.ofRows
private theorem box30597_0_gram29_right_eq : splitChild? row30597Orientation.signs box30597_0_gram28_left 0 0 1 2 (148743819642236) true = box30597_0_gram29_right := by decide +kernel

private def box30597_0_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_0_gram29_left.bind (run row30597Orientation.signs 4 0x64525471b0627152))).map Grid.toRows)
private def box30597_0_gram30_run0 : Option (Grid 12) := box30597_0_gram30_run0Rows.map Grid.ofRows
private theorem box30597_0_gram30_run0_eq : (box30597_0_gram29_left.bind (run row30597Orientation.signs 4 0x64525471b0627152)) = box30597_0_gram30_run0 := by decide +kernel

private theorem box30597_0_gram30_run : box30597_0_gram29_left.bind (run row30597Orientation.signs 4 0x64525471b0627152) = box30597_0_gram30_run0 :=
  box30597_0_gram30_run0_eq

private def box30597_0_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_0_gram30_run0 0 0 1 10 (141931641054110) false).map Grid.toRows)
private def box30597_0_gram30_left : Option (Grid 12) := box30597_0_gram30_leftRows.map Grid.ofRows
private theorem box30597_0_gram30_left_eq : splitChild? row30597Orientation.signs box30597_0_gram30_run0 0 0 1 10 (141931641054110) false = box30597_0_gram30_left := by decide +kernel

private def box30597_0_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_0_gram30_run0 0 0 1 10 (141931641054110) true).map Grid.toRows)
private def box30597_0_gram30_right : Option (Grid 12) := box30597_0_gram30_rightRows.map Grid.ofRows
private theorem box30597_0_gram30_right_eq : splitChild? row30597Orientation.signs box30597_0_gram30_run0 0 0 1 10 (141931641054110) true = box30597_0_gram30_right := by decide +kernel

private theorem box30597_0_gram31_run : box30597_0_gram30_left.bind (run row30597Orientation.signs 0 0x0) = box30597_0_gram30_left :=
  run_from_zero row30597Orientation.signs 0 box30597_0_gram30_left

private def box30597_0_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_0_gram30_left 0 0 1 2 (131359930360848) false).map Grid.toRows)
private def box30597_0_gram31_left : Option (Grid 12) := box30597_0_gram31_leftRows.map Grid.ofRows
private theorem box30597_0_gram31_left_eq : splitChild? row30597Orientation.signs box30597_0_gram30_left 0 0 1 2 (131359930360848) false = box30597_0_gram31_left := by decide +kernel

private def box30597_0_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_0_gram30_left 0 0 1 2 (131359930360848) true).map Grid.toRows)
private def box30597_0_gram31_right : Option (Grid 12) := box30597_0_gram31_rightRows.map Grid.ofRows
private theorem box30597_0_gram31_right_eq : splitChild? row30597Orientation.signs box30597_0_gram30_left 0 0 1 2 (131359930360848) true = box30597_0_gram31_right := by decide +kernel

private def box30597_0_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_0_gram31_left.bind (run row30597Orientation.signs 26 0xa0b6b093b342904143b991b797b4b4a2a421b3213120427540755471b7613270b1a27152615270526052a451a251a051a6215021))).map Grid.toRows)
private def box30597_0_gram32_run0 : Option (Grid 12) := box30597_0_gram32_run0Rows.map Grid.ofRows
private theorem box30597_0_gram32_run0_eq : (box30597_0_gram31_left.bind (run row30597Orientation.signs 26 0xa0b6b093b342904143b991b797b4b4a2a421b3213120427540755471b7613270b1a27152615270526052a451a251a051a6215021)) = box30597_0_gram32_run0 := by decide +kernel

private theorem box30597_0_gram32_run : box30597_0_gram31_left.bind (run row30597Orientation.signs 26 0xa0b6b093b342904143b991b797b4b4a2a421b3213120427540755471b7613270b1a27152615270526052a451a251a051a6215021) = box30597_0_gram32_run0 :=
  box30597_0_gram32_run0_eq

def box30597_0_gram32 : Tree 12 := .close 26 0xa0b6b093b342904143b991b797b4b4a2a421b3213120427540755471b7613270b1a27152615270526052a451a251a051a6215021
private theorem box30597_0_gram32_checked : box30597_0_gram32.checkToFrom row30597Orientation.signs (fun _ => false) box30597_0_gram31_left = true :=
  Tree.checkToFrom_close_eq box30597_0_gram32_run (by decide +kernel)

private def box30597_0_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_0_gram31_right.bind (run row30597Orientation.signs 18 0x8175976485a74076a47564755471b761a751b1a27152615270526052a251502131203210))).map Grid.toRows)
private def box30597_0_gram33_run0 : Option (Grid 12) := box30597_0_gram33_run0Rows.map Grid.ofRows
private theorem box30597_0_gram33_run0_eq : (box30597_0_gram31_right.bind (run row30597Orientation.signs 18 0x8175976485a74076a47564755471b761a751b1a27152615270526052a251502131203210)) = box30597_0_gram33_run0 := by decide +kernel

private theorem box30597_0_gram33_run : box30597_0_gram31_right.bind (run row30597Orientation.signs 18 0x8175976485a74076a47564755471b761a751b1a27152615270526052a251502131203210) = box30597_0_gram33_run0 :=
  box30597_0_gram33_run0_eq

private def box30597_0_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_0_gram33_run0 0 0 1 10 (131560694722221) false).map Grid.toRows)
private def box30597_0_gram33_left : Option (Grid 12) := box30597_0_gram33_leftRows.map Grid.ofRows
private theorem box30597_0_gram33_left_eq : splitChild? row30597Orientation.signs box30597_0_gram33_run0 0 0 1 10 (131560694722221) false = box30597_0_gram33_left := by decide +kernel

private def box30597_0_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_0_gram33_run0 0 0 1 10 (131560694722221) true).map Grid.toRows)
private def box30597_0_gram33_right : Option (Grid 12) := box30597_0_gram33_rightRows.map Grid.ofRows
private theorem box30597_0_gram33_right_eq : splitChild? row30597Orientation.signs box30597_0_gram33_run0 0 0 1 10 (131560694722221) true = box30597_0_gram33_right := by decide +kernel

private def box30597_0_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_0_gram33_left.bind (run row30597Orientation.signs 13 0x40b9b0949083b0618061904191b781a7b4a2b1a2a471a751a251))).map Grid.toRows)
private def box30597_0_gram34_run0 : Option (Grid 12) := box30597_0_gram34_run0Rows.map Grid.ofRows
private theorem box30597_0_gram34_run0_eq : (box30597_0_gram33_left.bind (run row30597Orientation.signs 13 0x40b9b0949083b0618061904191b781a7b4a2b1a2a471a751a251)) = box30597_0_gram34_run0 := by decide +kernel

private theorem box30597_0_gram34_run : box30597_0_gram33_left.bind (run row30597Orientation.signs 13 0x40b9b0949083b0618061904191b781a7b4a2b1a2a471a751a251) = box30597_0_gram34_run0 :=
  box30597_0_gram34_run0_eq

def box30597_0_gram34 : Tree 12 := .close 13 0x40b9b0949083b0618061904191b781a7b4a2b1a2a471a751a251
private theorem box30597_0_gram34_checked : box30597_0_gram34.checkToFrom row30597Orientation.signs (fun _ => false) box30597_0_gram33_left = true :=
  Tree.checkToFrom_close_eq box30597_0_gram34_run (by decide +kernel)

private def box30597_0_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_0_gram33_right.bind (run row30597Orientation.signs 15 0x714040b9b0939083b06180619041b32191b781a7b4a2b1a2a471a751a251))).map Grid.toRows)
private def box30597_0_gram35_run0 : Option (Grid 12) := box30597_0_gram35_run0Rows.map Grid.ofRows
private theorem box30597_0_gram35_run0_eq : (box30597_0_gram33_right.bind (run row30597Orientation.signs 15 0x714040b9b0939083b06180619041b32191b781a7b4a2b1a2a471a751a251)) = box30597_0_gram35_run0 := by decide +kernel

private theorem box30597_0_gram35_run : box30597_0_gram33_right.bind (run row30597Orientation.signs 15 0x714040b9b0939083b06180619041b32191b781a7b4a2b1a2a471a751a251) = box30597_0_gram35_run0 :=
  box30597_0_gram35_run0_eq

def box30597_0_gram35 : Tree 12 := .close 15 0x714040b9b0939083b06180619041b32191b781a7b4a2b1a2a471a751a251
private theorem box30597_0_gram35_checked : box30597_0_gram35.checkToFrom row30597Orientation.signs (fun _ => false) box30597_0_gram33_right = true :=
  Tree.checkToFrom_close_eq box30597_0_gram35_run (by decide +kernel)

def box30597_0_gram33 : Tree 12 := .split 18 0x8175976485a74076a47564755471b761a751b1a27152615270526052a251502131203210 1 10 (131560694722221) box30597_0_gram34 box30597_0_gram35
private theorem box30597_0_gram33_checked : box30597_0_gram33.checkToFrom row30597Orientation.signs (fun _ => false) box30597_0_gram31_right = true :=
  Tree.checkToFrom_split_eq box30597_0_gram33_run box30597_0_gram33_left_eq box30597_0_gram33_right_eq box30597_0_gram34_checked box30597_0_gram35_checked

def box30597_0_gram31 : Tree 12 := .split 0 0x0 1 2 (131359930360848) box30597_0_gram32 box30597_0_gram33
private theorem box30597_0_gram31_checked : box30597_0_gram31.checkToFrom row30597Orientation.signs (fun _ => false) box30597_0_gram30_left = true :=
  Tree.checkToFrom_split_eq box30597_0_gram31_run box30597_0_gram31_left_eq box30597_0_gram31_right_eq box30597_0_gram32_checked box30597_0_gram33_checked

private theorem box30597_0_gram36_run : box30597_0_gram30_right.bind (run row30597Orientation.signs 0 0x0) = box30597_0_gram30_right :=
  run_from_zero row30597Orientation.signs 0 box30597_0_gram30_right

private def box30597_0_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_0_gram30_right 0 0 1 2 (131359930360848) false).map Grid.toRows)
private def box30597_0_gram36_left : Option (Grid 12) := box30597_0_gram36_leftRows.map Grid.ofRows
private theorem box30597_0_gram36_left_eq : splitChild? row30597Orientation.signs box30597_0_gram30_right 0 0 1 2 (131359930360848) false = box30597_0_gram36_left := by decide +kernel

private def box30597_0_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_0_gram30_right 0 0 1 2 (131359930360848) true).map Grid.toRows)
private def box30597_0_gram36_right : Option (Grid 12) := box30597_0_gram36_rightRows.map Grid.ofRows
private theorem box30597_0_gram36_right_eq : splitChild? row30597Orientation.signs box30597_0_gram30_right 0 0 1 2 (131359930360848) true = box30597_0_gram36_right := by decide +kernel

private def box30597_0_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_0_gram36_left.bind (run row30597Orientation.signs 23 0xa0b6b0939041b321312091b7976432b13120407664755471b7613270b1a27152615270526052a251a051a6215021))).map Grid.toRows)
private def box30597_0_gram37_run0 : Option (Grid 12) := box30597_0_gram37_run0Rows.map Grid.ofRows
private theorem box30597_0_gram37_run0_eq : (box30597_0_gram36_left.bind (run row30597Orientation.signs 23 0xa0b6b0939041b321312091b7976432b13120407664755471b7613270b1a27152615270526052a251a051a6215021)) = box30597_0_gram37_run0 := by decide +kernel

private theorem box30597_0_gram37_run : box30597_0_gram36_left.bind (run row30597Orientation.signs 23 0xa0b6b0939041b321312091b7976432b13120407664755471b7613270b1a27152615270526052a251a051a6215021) = box30597_0_gram37_run0 :=
  box30597_0_gram37_run0_eq

def box30597_0_gram37 : Tree 12 := .close 23 0xa0b6b0939041b321312091b7976432b13120407664755471b7613270b1a27152615270526052a251a051a6215021
private theorem box30597_0_gram37_checked : box30597_0_gram37.checkToFrom row30597Orientation.signs (fun _ => false) box30597_0_gram36_left = true :=
  Tree.checkToFrom_close_eq box30597_0_gram37_run (by decide +kernel)

private def box30597_0_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_0_gram36_right.bind (run row30597Orientation.signs 32 0x40b990b69674b0939083b4a2a471b0618061904197b0983040b981a7a785b0939083b4a2a471806185ba81a7a785b86185ba81a7b8619041816091b780a780a680759764a061a45185a7b5764076a6756475427554714071b761a751b3214075b1a2b0a27152615270526052a251a051a621502131203210))).map Grid.toRows)
private def box30597_0_gram38_run0 : Option (Grid 12) := box30597_0_gram38_run0Rows.map Grid.ofRows
private theorem box30597_0_gram38_run0_eq : (box30597_0_gram36_right.bind (run row30597Orientation.signs 32 0x40b990b69674b0939083b4a2a471b0618061904197b0983040b981a7a785b0939083b4a2a471806185ba81a7a785b86185ba81a7b8619041816091b780a780a680759764a061a45185a7b5764076a6756475427554714071b761a751b3214075b1a2b0a27152615270526052a251a051a621502131203210)) = box30597_0_gram38_run0 := by decide +kernel

private def box30597_0_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_0_gram38_run0.bind (run row30597Orientation.signs 28 0x40b990b69674b0939083b4a2a471b0618061904197b0983040b981a7a785b0939083b4a2a471806185ba81a7a785b86185ba81a7b8619041))).map Grid.toRows)
private def box30597_0_gram38_run32 : Option (Grid 12) := box30597_0_gram38_run32Rows.map Grid.ofRows
private theorem box30597_0_gram38_run32_eq : (box30597_0_gram38_run0.bind (run row30597Orientation.signs 28 0x40b990b69674b0939083b4a2a471b0618061904197b0983040b981a7a785b0939083b4a2a471806185ba81a7a785b86185ba81a7b8619041)) = box30597_0_gram38_run32 := by decide +kernel

private theorem box30597_0_gram38_run : box30597_0_gram36_right.bind (run row30597Orientation.signs 60 0x40b990b69674b0939083b4a2a471b0618061904197b0983040b981a7a785b0939083b4a2a471806185ba81a7a785b86185ba81a7b8619041816091b780a780a680759764a061a45185a7b5764076a6756475427554714071b761a751b3214075b1a2b0a27152615270526052a251a051a621502131203210) = box30597_0_gram38_run32 :=
  run_from_eq row30597Orientation.signs 32 28 0x40b990b69674b0939083b4a2a471b0618061904197b0983040b981a7a785b0939083b4a2a471806185ba81a7a785b86185ba81a7b8619041816091b780a780a680759764a061a45185a7b5764076a6756475427554714071b761a751b3214075b1a2b0a27152615270526052a251a051a621502131203210 box30597_0_gram38_run0_eq (box30597_0_gram38_run32_eq)

def box30597_0_gram38 : Tree 12 := .close 60 0x40b990b69674b0939083b4a2a471b0618061904197b0983040b981a7a785b0939083b4a2a471806185ba81a7a785b86185ba81a7b8619041816091b780a780a680759764a061a45185a7b5764076a6756475427554714071b761a751b3214075b1a2b0a27152615270526052a251a051a621502131203210
private theorem box30597_0_gram38_checked : box30597_0_gram38.checkToFrom row30597Orientation.signs (fun _ => false) box30597_0_gram36_right = true :=
  Tree.checkToFrom_close_eq box30597_0_gram38_run (by decide +kernel)

def box30597_0_gram36 : Tree 12 := .split 0 0x0 1 2 (131359930360848) box30597_0_gram37 box30597_0_gram38
private theorem box30597_0_gram36_checked : box30597_0_gram36.checkToFrom row30597Orientation.signs (fun _ => false) box30597_0_gram30_right = true :=
  Tree.checkToFrom_split_eq box30597_0_gram36_run box30597_0_gram36_left_eq box30597_0_gram36_right_eq box30597_0_gram37_checked box30597_0_gram38_checked

def box30597_0_gram30 : Tree 12 := .split 4 0x64525471b0627152 1 10 (141931641054110) box30597_0_gram31 box30597_0_gram36
private theorem box30597_0_gram30_checked : box30597_0_gram30.checkToFrom row30597Orientation.signs (fun _ => false) box30597_0_gram29_left = true :=
  Tree.checkToFrom_split_eq box30597_0_gram30_run box30597_0_gram30_left_eq box30597_0_gram30_right_eq box30597_0_gram31_checked box30597_0_gram36_checked

private def box30597_0_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_0_gram29_right.bind (run row30597Orientation.signs 3 0x85a7a7517152))).map Grid.toRows)
private def box30597_0_gram39_run0 : Option (Grid 12) := box30597_0_gram39_run0Rows.map Grid.ofRows
private theorem box30597_0_gram39_run0_eq : (box30597_0_gram29_right.bind (run row30597Orientation.signs 3 0x85a7a7517152)) = box30597_0_gram39_run0 := by decide +kernel

private theorem box30597_0_gram39_run : box30597_0_gram29_right.bind (run row30597Orientation.signs 3 0x85a7a7517152) = box30597_0_gram39_run0 :=
  box30597_0_gram39_run0_eq

private def box30597_0_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_0_gram39_run0 0 0 1 10 (141931641054110) false).map Grid.toRows)
private def box30597_0_gram39_left : Option (Grid 12) := box30597_0_gram39_leftRows.map Grid.ofRows
private theorem box30597_0_gram39_left_eq : splitChild? row30597Orientation.signs box30597_0_gram39_run0 0 0 1 10 (141931641054110) false = box30597_0_gram39_left := by decide +kernel

private def box30597_0_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_0_gram39_run0 0 0 1 10 (141931641054110) true).map Grid.toRows)
private def box30597_0_gram39_right : Option (Grid 12) := box30597_0_gram39_rightRows.map Grid.ofRows
private theorem box30597_0_gram39_right_eq : splitChild? row30597Orientation.signs box30597_0_gram39_run0 0 0 1 10 (141931641054110) true = box30597_0_gram39_right := by decide +kernel

private theorem box30597_0_gram40_run : box30597_0_gram39_left.bind (run row30597Orientation.signs 0 0x0) = box30597_0_gram39_left :=
  run_from_zero row30597Orientation.signs 0 box30597_0_gram39_left

private def box30597_0_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_0_gram39_left 0 0 1 2 (166127708923624) false).map Grid.toRows)
private def box30597_0_gram40_left : Option (Grid 12) := box30597_0_gram40_leftRows.map Grid.ofRows
private theorem box30597_0_gram40_left_eq : splitChild? row30597Orientation.signs box30597_0_gram39_left 0 0 1 2 (166127708923624) false = box30597_0_gram40_left := by decide +kernel

private def box30597_0_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_0_gram39_left 0 0 1 2 (166127708923624) true).map Grid.toRows)
private def box30597_0_gram40_right : Option (Grid 12) := box30597_0_gram40_rightRows.map Grid.ofRows
private theorem box30597_0_gram40_right_eq : splitChild? row30597Orientation.signs box30597_0_gram39_left 0 0 1 2 (166127708923624) true = box30597_0_gram40_right := by decide +kernel

private def box30597_0_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_0_gram40_left.bind (run row30597Orientation.signs 32 0x321032b731b732877385827573b15370317073a853a885a7a785a371738085ba82baa785b861806185a781a7a78581753120321085a7b576b761a751b1a27152615270526052a2515021532031203210))).map Grid.toRows)
private def box30597_0_gram41_run0 : Option (Grid 12) := box30597_0_gram41_run0Rows.map Grid.ofRows
private theorem box30597_0_gram41_run0_eq : (box30597_0_gram40_left.bind (run row30597Orientation.signs 32 0x321032b731b732877385827573b15370317073a853a885a7a785a371738085ba82baa785b861806185a781a7a78581753120321085a7b576b761a751b1a27152615270526052a2515021532031203210)) = box30597_0_gram41_run0 := by decide +kernel

private def box30597_0_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_0_gram41_run0.bind (run row30597Orientation.signs 8 0x321032b731b732877385827573b15370))).map Grid.toRows)
private def box30597_0_gram41_run32 : Option (Grid 12) := box30597_0_gram41_run32Rows.map Grid.ofRows
private theorem box30597_0_gram41_run32_eq : (box30597_0_gram41_run0.bind (run row30597Orientation.signs 8 0x321032b731b732877385827573b15370)) = box30597_0_gram41_run32 := by decide +kernel

private theorem box30597_0_gram41_run : box30597_0_gram40_left.bind (run row30597Orientation.signs 40 0x321032b731b732877385827573b15370317073a853a885a7a785a371738085ba82baa785b861806185a781a7a78581753120321085a7b576b761a751b1a27152615270526052a2515021532031203210) = box30597_0_gram41_run32 :=
  run_from_eq row30597Orientation.signs 32 8 0x321032b731b732877385827573b15370317073a853a885a7a785a371738085ba82baa785b861806185a781a7a78581753120321085a7b576b761a751b1a27152615270526052a2515021532031203210 box30597_0_gram41_run0_eq (box30597_0_gram41_run32_eq)

def box30597_0_gram41 : Tree 12 := .close 40 0x321032b731b732877385827573b15370317073a853a885a7a785a371738085ba82baa785b861806185a781a7a78581753120321085a7b576b761a751b1a27152615270526052a2515021532031203210
private theorem box30597_0_gram41_checked : box30597_0_gram41.checkToFrom row30597Orientation.signs (fun _ => false) box30597_0_gram40_left = true :=
  Tree.checkToFrom_close_eq box30597_0_gram41_run (by decide +kernel)

private def box30597_0_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_0_gram40_right.bind (run row30597Orientation.signs 10 0x81a5857181a781a6a675a751a651817571526152))).map Grid.toRows)
private def box30597_0_gram42_run0 : Option (Grid 12) := box30597_0_gram42_run0Rows.map Grid.ofRows
private theorem box30597_0_gram42_run0_eq : (box30597_0_gram40_right.bind (run row30597Orientation.signs 10 0x81a5857181a781a6a675a751a651817571526152)) = box30597_0_gram42_run0 := by decide +kernel

private theorem box30597_0_gram42_run : box30597_0_gram40_right.bind (run row30597Orientation.signs 10 0x81a5857181a781a6a675a751a651817571526152) = box30597_0_gram42_run0 :=
  box30597_0_gram42_run0_eq

def box30597_0_gram42 : Tree 12 := .close 10 0x81a5857181a781a6a675a751a651817571526152
private theorem box30597_0_gram42_checked : box30597_0_gram42.checkToFrom row30597Orientation.signs (fun _ => false) box30597_0_gram40_right = true :=
  Tree.checkToFrom_close_eq box30597_0_gram42_run (by decide +kernel)

def box30597_0_gram40 : Tree 12 := .split 0 0x0 1 2 (166127708923624) box30597_0_gram41 box30597_0_gram42
private theorem box30597_0_gram40_checked : box30597_0_gram40.checkToFrom row30597Orientation.signs (fun _ => false) box30597_0_gram39_left = true :=
  Tree.checkToFrom_split_eq box30597_0_gram40_run box30597_0_gram40_left_eq box30597_0_gram40_right_eq box30597_0_gram41_checked box30597_0_gram42_checked

private def box30597_0_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_0_gram39_right.bind (run row30597Orientation.signs 11 0xa18781a5857181a781a6a6758175617585a781a5a751))).map Grid.toRows)
private def box30597_0_gram43_run0 : Option (Grid 12) := box30597_0_gram43_run0Rows.map Grid.ofRows
private theorem box30597_0_gram43_run0_eq : (box30597_0_gram39_right.bind (run row30597Orientation.signs 11 0xa18781a5857181a781a6a6758175617585a781a5a751)) = box30597_0_gram43_run0 := by decide +kernel

private theorem box30597_0_gram43_run : box30597_0_gram39_right.bind (run row30597Orientation.signs 11 0xa18781a5857181a781a6a6758175617585a781a5a751) = box30597_0_gram43_run0 :=
  box30597_0_gram43_run0_eq

def box30597_0_gram43 : Tree 12 := .close 11 0xa18781a5857181a781a6a6758175617585a781a5a751
private theorem box30597_0_gram43_checked : box30597_0_gram43.checkToFrom row30597Orientation.signs (fun _ => false) box30597_0_gram39_right = true :=
  Tree.checkToFrom_close_eq box30597_0_gram43_run (by decide +kernel)

def box30597_0_gram39 : Tree 12 := .split 3 0x85a7a7517152 1 10 (141931641054110) box30597_0_gram40 box30597_0_gram43
private theorem box30597_0_gram39_checked : box30597_0_gram39.checkToFrom row30597Orientation.signs (fun _ => false) box30597_0_gram29_right = true :=
  Tree.checkToFrom_split_eq box30597_0_gram39_run box30597_0_gram39_left_eq box30597_0_gram39_right_eq box30597_0_gram40_checked box30597_0_gram43_checked

def box30597_0_gram29 : Tree 12 := .split 0 0x0 1 2 (148743819642236) box30597_0_gram30 box30597_0_gram39
private theorem box30597_0_gram29_checked : box30597_0_gram29.checkToFrom row30597Orientation.signs (fun _ => false) box30597_0_gram28_left = true :=
  Tree.checkToFrom_split_eq box30597_0_gram29_run box30597_0_gram29_left_eq box30597_0_gram29_right_eq box30597_0_gram30_checked box30597_0_gram39_checked

private theorem box30597_0_gram44_run : box30597_0_gram28_right.bind (run row30597Orientation.signs 0 0x0) = box30597_0_gram28_right :=
  run_from_zero row30597Orientation.signs 0 box30597_0_gram28_right

private def box30597_0_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_0_gram28_right 0 0 1 2 (148743819642236) false).map Grid.toRows)
private def box30597_0_gram44_left : Option (Grid 12) := box30597_0_gram44_leftRows.map Grid.ofRows
private theorem box30597_0_gram44_left_eq : splitChild? row30597Orientation.signs box30597_0_gram28_right 0 0 1 2 (148743819642236) false = box30597_0_gram44_left := by decide +kernel

private def box30597_0_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_0_gram28_right 0 0 1 2 (148743819642236) true).map Grid.toRows)
private def box30597_0_gram44_right : Option (Grid 12) := box30597_0_gram44_rightRows.map Grid.ofRows
private theorem box30597_0_gram44_right_eq : splitChild? row30597Orientation.signs box30597_0_gram28_right 0 0 1 2 (148743819642236) true = box30597_0_gram44_right := by decide +kernel

private def box30597_0_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_0_gram44_left.bind (run row30597Orientation.signs 3 0x5471b0627152))).map Grid.toRows)
private def box30597_0_gram45_run0 : Option (Grid 12) := box30597_0_gram45_run0Rows.map Grid.ofRows
private theorem box30597_0_gram45_run0_eq : (box30597_0_gram44_left.bind (run row30597Orientation.signs 3 0x5471b0627152)) = box30597_0_gram45_run0 := by decide +kernel

private theorem box30597_0_gram45_run : box30597_0_gram44_left.bind (run row30597Orientation.signs 3 0x5471b0627152) = box30597_0_gram45_run0 :=
  box30597_0_gram45_run0_eq

private def box30597_0_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_0_gram45_run0 0 0 1 10 (183415426381667) false).map Grid.toRows)
private def box30597_0_gram45_left : Option (Grid 12) := box30597_0_gram45_leftRows.map Grid.ofRows
private theorem box30597_0_gram45_left_eq : splitChild? row30597Orientation.signs box30597_0_gram45_run0 0 0 1 10 (183415426381667) false = box30597_0_gram45_left := by decide +kernel

private def box30597_0_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_0_gram45_run0 0 0 1 10 (183415426381667) true).map Grid.toRows)
private def box30597_0_gram45_right : Option (Grid 12) := box30597_0_gram45_rightRows.map Grid.ofRows
private theorem box30597_0_gram45_right_eq : splitChild? row30597Orientation.signs box30597_0_gram45_run0 0 0 1 10 (183415426381667) true = box30597_0_gram45_right := by decide +kernel

private theorem box30597_0_gram46_run : box30597_0_gram45_left.bind (run row30597Orientation.signs 0 0x0) = box30597_0_gram45_left :=
  run_from_zero row30597Orientation.signs 0 box30597_0_gram45_left

private def box30597_0_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_0_gram45_left 0 0 1 2 (131359930360848) false).map Grid.toRows)
private def box30597_0_gram46_left : Option (Grid 12) := box30597_0_gram46_leftRows.map Grid.ofRows
private theorem box30597_0_gram46_left_eq : splitChild? row30597Orientation.signs box30597_0_gram45_left 0 0 1 2 (131359930360848) false = box30597_0_gram46_left := by decide +kernel

private def box30597_0_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_0_gram45_left 0 0 1 2 (131359930360848) true).map Grid.toRows)
private def box30597_0_gram46_right : Option (Grid 12) := box30597_0_gram46_rightRows.map Grid.ofRows
private theorem box30597_0_gram46_right_eq : splitChild? row30597Orientation.signs box30597_0_gram45_left 0 0 1 2 (131359930360848) true = box30597_0_gram46_right := by decide +kernel

private def box30597_0_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_0_gram46_left.bind (run row30597Orientation.signs 31 0xb730b72073a8b0939041b370a37073a891b79764b3214021a3203120647542755471b761b061a75132706410b1a2b0a27152615270524052a251a0515021))).map Grid.toRows)
private def box30597_0_gram47_run0 : Option (Grid 12) := box30597_0_gram47_run0Rows.map Grid.ofRows
private theorem box30597_0_gram47_run0_eq : (box30597_0_gram46_left.bind (run row30597Orientation.signs 31 0xb730b72073a8b0939041b370a37073a891b79764b3214021a3203120647542755471b761b061a75132706410b1a2b0a27152615270524052a251a0515021)) = box30597_0_gram47_run0 := by decide +kernel

private theorem box30597_0_gram47_run : box30597_0_gram46_left.bind (run row30597Orientation.signs 31 0xb730b72073a8b0939041b370a37073a891b79764b3214021a3203120647542755471b761b061a75132706410b1a2b0a27152615270524052a251a0515021) = box30597_0_gram47_run0 :=
  box30597_0_gram47_run0_eq

def box30597_0_gram47 : Tree 12 := .close 31 0xb730b72073a8b0939041b370a37073a891b79764b3214021a3203120647542755471b761b061a75132706410b1a2b0a27152615270524052a251a0515021
private theorem box30597_0_gram47_checked : box30597_0_gram47.checkToFrom row30597Orientation.signs (fun _ => false) box30597_0_gram46_left = true :=
  Tree.checkToFrom_close_eq box30597_0_gram47_run (by decide +kernel)

private def box30597_0_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_0_gram46_right.bind (run row30597Orientation.signs 24 0x81a58175857185ba81a781a5a785b861816085ba80a6b576a675b861b761a7518160b1a2715261526052a251a0515021))).map Grid.toRows)
private def box30597_0_gram48_run0 : Option (Grid 12) := box30597_0_gram48_run0Rows.map Grid.ofRows
private theorem box30597_0_gram48_run0_eq : (box30597_0_gram46_right.bind (run row30597Orientation.signs 24 0x81a58175857185ba81a781a5a785b861816085ba80a6b576a675b861b761a7518160b1a2715261526052a251a0515021)) = box30597_0_gram48_run0 := by decide +kernel

private theorem box30597_0_gram48_run : box30597_0_gram46_right.bind (run row30597Orientation.signs 24 0x81a58175857185ba81a781a5a785b861816085ba80a6b576a675b861b761a7518160b1a2715261526052a251a0515021) = box30597_0_gram48_run0 :=
  box30597_0_gram48_run0_eq

def box30597_0_gram48 : Tree 12 := .close 24 0x81a58175857185ba81a781a5a785b861816085ba80a6b576a675b861b761a7518160b1a2715261526052a251a0515021
private theorem box30597_0_gram48_checked : box30597_0_gram48.checkToFrom row30597Orientation.signs (fun _ => false) box30597_0_gram46_right = true :=
  Tree.checkToFrom_close_eq box30597_0_gram48_run (by decide +kernel)

def box30597_0_gram46 : Tree 12 := .split 0 0x0 1 2 (131359930360848) box30597_0_gram47 box30597_0_gram48
private theorem box30597_0_gram46_checked : box30597_0_gram46.checkToFrom row30597Orientation.signs (fun _ => false) box30597_0_gram45_left = true :=
  Tree.checkToFrom_split_eq box30597_0_gram46_run box30597_0_gram46_left_eq box30597_0_gram46_right_eq box30597_0_gram47_checked box30597_0_gram48_checked

private def box30597_0_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_0_gram45_right.bind (run row30597Orientation.signs 3 0x81a585a7a751))).map Grid.toRows)
private def box30597_0_gram49_run0 : Option (Grid 12) := box30597_0_gram49_run0Rows.map Grid.ofRows
private theorem box30597_0_gram49_run0_eq : (box30597_0_gram45_right.bind (run row30597Orientation.signs 3 0x81a585a7a751)) = box30597_0_gram49_run0 := by decide +kernel

private theorem box30597_0_gram49_run : box30597_0_gram45_right.bind (run row30597Orientation.signs 3 0x81a585a7a751) = box30597_0_gram49_run0 :=
  box30597_0_gram49_run0_eq

private def box30597_0_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_0_gram49_run0 0 0 1 2 (131359930360848) false).map Grid.toRows)
private def box30597_0_gram49_left : Option (Grid 12) := box30597_0_gram49_leftRows.map Grid.ofRows
private theorem box30597_0_gram49_left_eq : splitChild? row30597Orientation.signs box30597_0_gram49_run0 0 0 1 2 (131359930360848) false = box30597_0_gram49_left := by decide +kernel

private def box30597_0_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_0_gram49_run0 0 0 1 2 (131359930360848) true).map Grid.toRows)
private def box30597_0_gram49_right : Option (Grid 12) := box30597_0_gram49_rightRows.map Grid.ofRows
private theorem box30597_0_gram49_right_eq : splitChild? row30597Orientation.signs box30597_0_gram49_run0 0 0 1 2 (131359930360848) true = box30597_0_gram49_right := by decide +kernel

private def box30597_0_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_0_gram49_left.bind (run row30597Orientation.signs 30 0xb760b73073a8b083b8618061b370a37073a881a7a785a32085bab861b761b061a751b5213270816080a7b1a2b0a27152615270526052a251a0515021))).map Grid.toRows)
private def box30597_0_gram50_run0 : Option (Grid 12) := box30597_0_gram50_run0Rows.map Grid.ofRows
private theorem box30597_0_gram50_run0_eq : (box30597_0_gram49_left.bind (run row30597Orientation.signs 30 0xb760b73073a8b083b8618061b370a37073a881a7a785a32085bab861b761b061a751b5213270816080a7b1a2b0a27152615270526052a251a0515021)) = box30597_0_gram50_run0 := by decide +kernel

private theorem box30597_0_gram50_run : box30597_0_gram49_left.bind (run row30597Orientation.signs 30 0xb760b73073a8b083b8618061b370a37073a881a7a785a32085bab861b761b061a751b5213270816080a7b1a2b0a27152615270526052a251a0515021) = box30597_0_gram50_run0 :=
  box30597_0_gram50_run0_eq

def box30597_0_gram50 : Tree 12 := .close 30 0xb760b73073a8b083b8618061b370a37073a881a7a785a32085bab861b761b061a751b5213270816080a7b1a2b0a27152615270526052a251a0515021
private theorem box30597_0_gram50_checked : box30597_0_gram50.checkToFrom row30597Orientation.signs (fun _ => false) box30597_0_gram49_left = true :=
  Tree.checkToFrom_close_eq box30597_0_gram50_run (by decide +kernel)

private def box30597_0_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_0_gram49_right.bind (run row30597Orientation.signs 18 0xa1858175857185ba75a881a781a6b576a675b861b761a7518175a6b2b1a271526152a251))).map Grid.toRows)
private def box30597_0_gram51_run0 : Option (Grid 12) := box30597_0_gram51_run0Rows.map Grid.ofRows
private theorem box30597_0_gram51_run0_eq : (box30597_0_gram49_right.bind (run row30597Orientation.signs 18 0xa1858175857185ba75a881a781a6b576a675b861b761a7518175a6b2b1a271526152a251)) = box30597_0_gram51_run0 := by decide +kernel

private theorem box30597_0_gram51_run : box30597_0_gram49_right.bind (run row30597Orientation.signs 18 0xa1858175857185ba75a881a781a6b576a675b861b761a7518175a6b2b1a271526152a251) = box30597_0_gram51_run0 :=
  box30597_0_gram51_run0_eq

def box30597_0_gram51 : Tree 12 := .close 18 0xa1858175857185ba75a881a781a6b576a675b861b761a7518175a6b2b1a271526152a251
private theorem box30597_0_gram51_checked : box30597_0_gram51.checkToFrom row30597Orientation.signs (fun _ => false) box30597_0_gram49_right = true :=
  Tree.checkToFrom_close_eq box30597_0_gram51_run (by decide +kernel)

def box30597_0_gram49 : Tree 12 := .split 3 0x81a585a7a751 1 2 (131359930360848) box30597_0_gram50 box30597_0_gram51
private theorem box30597_0_gram49_checked : box30597_0_gram49.checkToFrom row30597Orientation.signs (fun _ => false) box30597_0_gram45_right = true :=
  Tree.checkToFrom_split_eq box30597_0_gram49_run box30597_0_gram49_left_eq box30597_0_gram49_right_eq box30597_0_gram50_checked box30597_0_gram51_checked

def box30597_0_gram45 : Tree 12 := .split 3 0x5471b0627152 1 10 (183415426381667) box30597_0_gram46 box30597_0_gram49
private theorem box30597_0_gram45_checked : box30597_0_gram45.checkToFrom row30597Orientation.signs (fun _ => false) box30597_0_gram44_left = true :=
  Tree.checkToFrom_split_eq box30597_0_gram45_run box30597_0_gram45_left_eq box30597_0_gram45_right_eq box30597_0_gram46_checked box30597_0_gram49_checked

private def box30597_0_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_0_gram44_right.bind (run row30597Orientation.signs 8 0x71a881a5857181a5817585a7a7517152))).map Grid.toRows)
private def box30597_0_gram52_run0 : Option (Grid 12) := box30597_0_gram52_run0Rows.map Grid.ofRows
private theorem box30597_0_gram52_run0_eq : (box30597_0_gram44_right.bind (run row30597Orientation.signs 8 0x71a881a5857181a5817585a7a7517152)) = box30597_0_gram52_run0 := by decide +kernel

private theorem box30597_0_gram52_run : box30597_0_gram44_right.bind (run row30597Orientation.signs 8 0x71a881a5857181a5817585a7a7517152) = box30597_0_gram52_run0 :=
  box30597_0_gram52_run0_eq

def box30597_0_gram52 : Tree 12 := .close 8 0x71a881a5857181a5817585a7a7517152
private theorem box30597_0_gram52_checked : box30597_0_gram52.checkToFrom row30597Orientation.signs (fun _ => false) box30597_0_gram44_right = true :=
  Tree.checkToFrom_close_eq box30597_0_gram52_run (by decide +kernel)

def box30597_0_gram44 : Tree 12 := .split 0 0x0 1 2 (148743819642236) box30597_0_gram45 box30597_0_gram52
private theorem box30597_0_gram44_checked : box30597_0_gram44.checkToFrom row30597Orientation.signs (fun _ => false) box30597_0_gram28_right = true :=
  Tree.checkToFrom_split_eq box30597_0_gram44_run box30597_0_gram44_left_eq box30597_0_gram44_right_eq box30597_0_gram45_checked box30597_0_gram52_checked

def box30597_0_gram28 : Tree 12 := .split 1 0x3210 1 10 (162673533717889) box30597_0_gram29 box30597_0_gram44
private theorem box30597_0_gram28_checked : box30597_0_gram28.checkToFrom row30597Orientation.signs (fun _ => false) box30597_0_gram26_right = true :=
  Tree.checkToFrom_split_eq box30597_0_gram28_run box30597_0_gram28_left_eq box30597_0_gram28_right_eq box30597_0_gram29_checked box30597_0_gram44_checked

def box30597_0_gram26 : Tree 12 := .split 2 0xb1a581a5 1 2 (113976041079460) box30597_0_gram27 box30597_0_gram28
theorem box30597_0_gram26_checked : box30597_0_gram26.checkToFrom row30597Orientation.signs (fun _ => false) box30597_0_gram0_right = true :=
  Tree.checkToFrom_split_eq box30597_0_gram26_run box30597_0_gram26_left_eq box30597_0_gram26_right_eq box30597_0_gram27_checked box30597_0_gram28_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
