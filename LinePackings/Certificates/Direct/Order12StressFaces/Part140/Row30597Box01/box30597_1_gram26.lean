module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30597Box01.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30597Box01.Bounds

/-! # Gram checks for row 30597 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30597_1_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_1_gram0_right.bind (run row30597Orientation.signs 2 0xb1a581a5))).map Grid.toRows)
private def box30597_1_gram26_run0 : Option (Grid 12) := box30597_1_gram26_run0Rows.map Grid.ofRows
private theorem box30597_1_gram26_run0_eq : (box30597_1_gram0_right.bind (run row30597Orientation.signs 2 0xb1a581a5)) = box30597_1_gram26_run0 := by decide +kernel

private theorem box30597_1_gram26_run : box30597_1_gram0_right.bind (run row30597Orientation.signs 2 0xb1a581a5) = box30597_1_gram26_run0 :=
  box30597_1_gram26_run0_eq

private def box30597_1_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_1_gram26_run0 0 0 1 2 (113881080339652) false).map Grid.toRows)
private def box30597_1_gram26_left : Option (Grid 12) := box30597_1_gram26_leftRows.map Grid.ofRows
private theorem box30597_1_gram26_left_eq : splitChild? row30597Orientation.signs box30597_1_gram26_run0 0 0 1 2 (113881080339652) false = box30597_1_gram26_left := by decide +kernel

private def box30597_1_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_1_gram26_run0 0 0 1 2 (113881080339652) true).map Grid.toRows)
private def box30597_1_gram26_right : Option (Grid 12) := box30597_1_gram26_rightRows.map Grid.ofRows
private theorem box30597_1_gram26_right_eq : splitChild? row30597Orientation.signs box30597_1_gram26_run0 0 0 1 2 (113881080339652) true = box30597_1_gram26_right := by decide +kernel

private def box30597_1_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_1_gram26_left.bind (run row30597Orientation.signs 32 0xa08780a6a086a675a754a0548063a4b2b4a2b49263b1a0519241a421b1603160921063b990b791b642752175967492749174976497549654b093a4b2b1a2b170b760954090b7b47664757154b0936152705260525471b761b36140519541904163215021402163709140312032104275217590759574917497647154b1a2b062715261525471b32140213270635053203120321064754275217596747154b1a27152705260525471405150213270647521757154715270525471217571547152542150212175715454712176617571546452715254717162))).map Grid.toRows)
private def box30597_1_gram27_run0 : Option (Grid 12) := box30597_1_gram27_run0Rows.map Grid.ofRows
private theorem box30597_1_gram27_run0_eq : (box30597_1_gram26_left.bind (run row30597Orientation.signs 32 0xa08780a6a086a675a754a0548063a4b2b4a2b49263b1a0519241a421b1603160921063b990b791b642752175967492749174976497549654b093a4b2b1a2b170b760954090b7b47664757154b0936152705260525471b761b36140519541904163215021402163709140312032104275217590759574917497647154b1a2b062715261525471b32140213270635053203120321064754275217596747154b1a27152705260525471405150213270647521757154715270525471217571547152542150212175715454712176617571546452715254717162)) = box30597_1_gram27_run0 := by decide +kernel

private def box30597_1_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_1_gram27_run0.bind (run row30597Orientation.signs 32 0xa08780a6a086a675a754a0548063a4b2b4a2b49263b1a0519241a421b1603160921063b990b791b642752175967492749174976497549654b093a4b2b1a2b170b760954090b7b47664757154b0936152705260525471b761b36140519541904163215021402163709140312032104275217590759574917497647154b1a2b062715261525471b32140213270635053203120321064754275))).map Grid.toRows)
private def box30597_1_gram27_run32 : Option (Grid 12) := box30597_1_gram27_run32Rows.map Grid.ofRows
private theorem box30597_1_gram27_run32_eq : (box30597_1_gram27_run0.bind (run row30597Orientation.signs 32 0xa08780a6a086a675a754a0548063a4b2b4a2b49263b1a0519241a421b1603160921063b990b791b642752175967492749174976497549654b093a4b2b1a2b170b760954090b7b47664757154b0936152705260525471b761b36140519541904163215021402163709140312032104275217590759574917497647154b1a2b062715261525471b32140213270635053203120321064754275)) = box30597_1_gram27_run32 := by decide +kernel

private def box30597_1_gram27_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_1_gram27_run32.bind (run row30597Orientation.signs 32 0xa08780a6a086a675a754a0548063a4b2b4a2b49263b1a0519241a421b1603160921063b990b791b642752175967492749174976497549654b093a4b2b1a2b170b760954090b7b47664757154b0936152705260525471b761))).map Grid.toRows)
private def box30597_1_gram27_run64 : Option (Grid 12) := box30597_1_gram27_run64Rows.map Grid.ofRows
private theorem box30597_1_gram27_run64_eq : (box30597_1_gram27_run32.bind (run row30597Orientation.signs 32 0xa08780a6a086a675a754a0548063a4b2b4a2b49263b1a0519241a421b1603160921063b990b791b642752175967492749174976497549654b093a4b2b1a2b170b760954090b7b47664757154b0936152705260525471b761)) = box30597_1_gram27_run64 := by decide +kernel

private def box30597_1_gram27_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_1_gram27_run64.bind (run row30597Orientation.signs 12 0xa08780a6a086a675a754a0548063a4b2b4a2b49263b1a051))).map Grid.toRows)
private def box30597_1_gram27_run96 : Option (Grid 12) := box30597_1_gram27_run96Rows.map Grid.ofRows
private theorem box30597_1_gram27_run96_eq : (box30597_1_gram27_run64.bind (run row30597Orientation.signs 12 0xa08780a6a086a675a754a0548063a4b2b4a2b49263b1a051)) = box30597_1_gram27_run96 := by decide +kernel

private theorem box30597_1_gram27_run : box30597_1_gram26_left.bind (run row30597Orientation.signs 108 0xa08780a6a086a675a754a0548063a4b2b4a2b49263b1a0519241a421b1603160921063b990b791b642752175967492749174976497549654b093a4b2b1a2b170b760954090b7b47664757154b0936152705260525471b761b36140519541904163215021402163709140312032104275217590759574917497647154b1a2b062715261525471b32140213270635053203120321064754275217596747154b1a27152705260525471405150213270647521757154715270525471217571547152542150212175715454712176617571546452715254717162) = box30597_1_gram27_run96 :=
  run_from_eq row30597Orientation.signs 32 76 0xa08780a6a086a675a754a0548063a4b2b4a2b49263b1a0519241a421b1603160921063b990b791b642752175967492749174976497549654b093a4b2b1a2b170b760954090b7b47664757154b0936152705260525471b761b36140519541904163215021402163709140312032104275217590759574917497647154b1a2b062715261525471b32140213270635053203120321064754275217596747154b1a27152705260525471405150213270647521757154715270525471217571547152542150212175715454712176617571546452715254717162 box30597_1_gram27_run0_eq (run_from_eq row30597Orientation.signs 32 44 0xa08780a6a086a675a754a0548063a4b2b4a2b49263b1a0519241a421b1603160921063b990b791b642752175967492749174976497549654b093a4b2b1a2b170b760954090b7b47664757154b0936152705260525471b761b36140519541904163215021402163709140312032104275217590759574917497647154b1a2b062715261525471b32140213270635053203120321064754275 box30597_1_gram27_run32_eq (run_from_eq row30597Orientation.signs 32 12 0xa08780a6a086a675a754a0548063a4b2b4a2b49263b1a0519241a421b1603160921063b990b791b642752175967492749174976497549654b093a4b2b1a2b170b760954090b7b47664757154b0936152705260525471b761 box30597_1_gram27_run64_eq (box30597_1_gram27_run96_eq)))

def box30597_1_gram27 : Tree 12 := .close 108 0xa08780a6a086a675a754a0548063a4b2b4a2b49263b1a0519241a421b1603160921063b990b791b642752175967492749174976497549654b093a4b2b1a2b170b760954090b7b47664757154b0936152705260525471b761b36140519541904163215021402163709140312032104275217590759574917497647154b1a2b062715261525471b32140213270635053203120321064754275217596747154b1a27152705260525471405150213270647521757154715270525471217571547152542150212175715454712176617571546452715254717162
private theorem box30597_1_gram27_checked : box30597_1_gram27.checkToFrom row30597Orientation.signs (fun _ => false) box30597_1_gram26_left = true :=
  Tree.checkToFrom_close_eq box30597_1_gram27_run (by decide +kernel)

private def box30597_1_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_1_gram26_right.bind (run row30597Orientation.signs 1 0x3210))).map Grid.toRows)
private def box30597_1_gram28_run0 : Option (Grid 12) := box30597_1_gram28_run0Rows.map Grid.ofRows
private theorem box30597_1_gram28_run0_eq : (box30597_1_gram26_right.bind (run row30597Orientation.signs 1 0x3210)) = box30597_1_gram28_run0 := by decide +kernel

private theorem box30597_1_gram28_run : box30597_1_gram26_right.bind (run row30597Orientation.signs 1 0x3210) = box30597_1_gram28_run0 :=
  box30597_1_gram28_run0_eq

private def box30597_1_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_1_gram28_run0 0 0 1 10 (163635633136739) false).map Grid.toRows)
private def box30597_1_gram28_left : Option (Grid 12) := box30597_1_gram28_leftRows.map Grid.ofRows
private theorem box30597_1_gram28_left_eq : splitChild? row30597Orientation.signs box30597_1_gram28_run0 0 0 1 10 (163635633136739) false = box30597_1_gram28_left := by decide +kernel

private def box30597_1_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_1_gram28_run0 0 0 1 10 (163635633136739) true).map Grid.toRows)
private def box30597_1_gram28_right : Option (Grid 12) := box30597_1_gram28_rightRows.map Grid.ofRows
private theorem box30597_1_gram28_right_eq : splitChild? row30597Orientation.signs box30597_1_gram28_run0 0 0 1 10 (163635633136739) true = box30597_1_gram28_right := by decide +kernel

private theorem box30597_1_gram29_run : box30597_1_gram28_left.bind (run row30597Orientation.signs 0 0x0) = box30597_1_gram28_left :=
  run_from_zero row30597Orientation.signs 0 box30597_1_gram28_left

private def box30597_1_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_1_gram28_left 0 0 1 2 (148155624345367) false).map Grid.toRows)
private def box30597_1_gram29_left : Option (Grid 12) := box30597_1_gram29_leftRows.map Grid.ofRows
private theorem box30597_1_gram29_left_eq : splitChild? row30597Orientation.signs box30597_1_gram28_left 0 0 1 2 (148155624345367) false = box30597_1_gram29_left := by decide +kernel

private def box30597_1_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_1_gram28_left 0 0 1 2 (148155624345367) true).map Grid.toRows)
private def box30597_1_gram29_right : Option (Grid 12) := box30597_1_gram29_rightRows.map Grid.ofRows
private theorem box30597_1_gram29_right_eq : splitChild? row30597Orientation.signs box30597_1_gram28_left 0 0 1 2 (148155624345367) true = box30597_1_gram29_right := by decide +kernel

private def box30597_1_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_1_gram29_left.bind (run row30597Orientation.signs 4 0x64525471b0627152))).map Grid.toRows)
private def box30597_1_gram30_run0 : Option (Grid 12) := box30597_1_gram30_run0Rows.map Grid.ofRows
private theorem box30597_1_gram30_run0_eq : (box30597_1_gram29_left.bind (run row30597Orientation.signs 4 0x64525471b0627152)) = box30597_1_gram30_run0 := by decide +kernel

private theorem box30597_1_gram30_run : box30597_1_gram29_left.bind (run row30597Orientation.signs 4 0x64525471b0627152) = box30597_1_gram30_run0 :=
  box30597_1_gram30_run0_eq

private def box30597_1_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_1_gram30_run0 0 0 1 10 (143190072228919) false).map Grid.toRows)
private def box30597_1_gram30_left : Option (Grid 12) := box30597_1_gram30_leftRows.map Grid.ofRows
private theorem box30597_1_gram30_left_eq : splitChild? row30597Orientation.signs box30597_1_gram30_run0 0 0 1 10 (143190072228919) false = box30597_1_gram30_left := by decide +kernel

private def box30597_1_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_1_gram30_run0 0 0 1 10 (143190072228919) true).map Grid.toRows)
private def box30597_1_gram30_right : Option (Grid 12) := box30597_1_gram30_rightRows.map Grid.ofRows
private theorem box30597_1_gram30_right_eq : splitChild? row30597Orientation.signs box30597_1_gram30_run0 0 0 1 10 (143190072228919) true = box30597_1_gram30_right := by decide +kernel

private theorem box30597_1_gram31_run : box30597_1_gram30_left.bind (run row30597Orientation.signs 0 0x0) = box30597_1_gram30_left :=
  run_from_zero row30597Orientation.signs 0 box30597_1_gram30_left

private def box30597_1_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_1_gram30_left 0 0 1 2 (131018352342509) false).map Grid.toRows)
private def box30597_1_gram31_left : Option (Grid 12) := box30597_1_gram31_leftRows.map Grid.ofRows
private theorem box30597_1_gram31_left_eq : splitChild? row30597Orientation.signs box30597_1_gram30_left 0 0 1 2 (131018352342509) false = box30597_1_gram31_left := by decide +kernel

private def box30597_1_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_1_gram30_left 0 0 1 2 (131018352342509) true).map Grid.toRows)
private def box30597_1_gram31_right : Option (Grid 12) := box30597_1_gram31_rightRows.map Grid.ofRows
private theorem box30597_1_gram31_right_eq : splitChild? row30597Orientation.signs box30597_1_gram30_left 0 0 1 2 (131018352342509) true = box30597_1_gram31_right := by decide +kernel

private def box30597_1_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_1_gram31_left.bind (run row30597Orientation.signs 25 0xa0b6b0939041b321312091b79174976432b1b3213120407664755471b7613270b1a27152615270526052a251a051a6215021))).map Grid.toRows)
private def box30597_1_gram32_run0 : Option (Grid 12) := box30597_1_gram32_run0Rows.map Grid.ofRows
private theorem box30597_1_gram32_run0_eq : (box30597_1_gram31_left.bind (run row30597Orientation.signs 25 0xa0b6b0939041b321312091b79174976432b1b3213120407664755471b7613270b1a27152615270526052a251a051a6215021)) = box30597_1_gram32_run0 := by decide +kernel

private theorem box30597_1_gram32_run : box30597_1_gram31_left.bind (run row30597Orientation.signs 25 0xa0b6b0939041b321312091b79174976432b1b3213120407664755471b7613270b1a27152615270526052a251a051a6215021) = box30597_1_gram32_run0 :=
  box30597_1_gram32_run0_eq

def box30597_1_gram32 : Tree 12 := .close 25 0xa0b6b0939041b321312091b79174976432b1b3213120407664755471b7613270b1a27152615270526052a251a051a6215021
private theorem box30597_1_gram32_checked : box30597_1_gram32.checkToFrom row30597Orientation.signs (fun _ => false) box30597_1_gram31_left = true :=
  Tree.checkToFrom_close_eq box30597_1_gram32_run (by decide +kernel)

private def box30597_1_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_1_gram31_right.bind (run row30597Orientation.signs 19 0x8175976485a74076a475647542755471b761a751b1a27152615270526052a251502131203210))).map Grid.toRows)
private def box30597_1_gram33_run0 : Option (Grid 12) := box30597_1_gram33_run0Rows.map Grid.ofRows
private theorem box30597_1_gram33_run0_eq : (box30597_1_gram31_right.bind (run row30597Orientation.signs 19 0x8175976485a74076a475647542755471b761a751b1a27152615270526052a251502131203210)) = box30597_1_gram33_run0 := by decide +kernel

private theorem box30597_1_gram33_run : box30597_1_gram31_right.bind (run row30597Orientation.signs 19 0x8175976485a74076a475647542755471b761a751b1a27152615270526052a251502131203210) = box30597_1_gram33_run0 :=
  box30597_1_gram33_run0_eq

private def box30597_1_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_1_gram33_run0 0 0 1 10 (132967291775009) false).map Grid.toRows)
private def box30597_1_gram33_left : Option (Grid 12) := box30597_1_gram33_leftRows.map Grid.ofRows
private theorem box30597_1_gram33_left_eq : splitChild? row30597Orientation.signs box30597_1_gram33_run0 0 0 1 10 (132967291775009) false = box30597_1_gram33_left := by decide +kernel

private def box30597_1_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_1_gram33_run0 0 0 1 10 (132967291775009) true).map Grid.toRows)
private def box30597_1_gram33_right : Option (Grid 12) := box30597_1_gram33_rightRows.map Grid.ofRows
private theorem box30597_1_gram33_right_eq : splitChild? row30597Orientation.signs box30597_1_gram33_run0 0 0 1 10 (132967291775009) true = box30597_1_gram33_right := by decide +kernel

private def box30597_1_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_1_gram33_left.bind (run row30597Orientation.signs 14 0x714040b9b0949083b0618061904191b781a7b4a2b1a2a471a751a251))).map Grid.toRows)
private def box30597_1_gram34_run0 : Option (Grid 12) := box30597_1_gram34_run0Rows.map Grid.ofRows
private theorem box30597_1_gram34_run0_eq : (box30597_1_gram33_left.bind (run row30597Orientation.signs 14 0x714040b9b0949083b0618061904191b781a7b4a2b1a2a471a751a251)) = box30597_1_gram34_run0 := by decide +kernel

private theorem box30597_1_gram34_run : box30597_1_gram33_left.bind (run row30597Orientation.signs 14 0x714040b9b0949083b0618061904191b781a7b4a2b1a2a471a751a251) = box30597_1_gram34_run0 :=
  box30597_1_gram34_run0_eq

def box30597_1_gram34 : Tree 12 := .close 14 0x714040b9b0949083b0618061904191b781a7b4a2b1a2a471a751a251
private theorem box30597_1_gram34_checked : box30597_1_gram34.checkToFrom row30597Orientation.signs (fun _ => false) box30597_1_gram33_left = true :=
  Tree.checkToFrom_close_eq box30597_1_gram34_run (by decide +kernel)

private def box30597_1_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_1_gram33_right.bind (run row30597Orientation.signs 19 0xb791b7619741b160914040b9b0939083b06180619041b32191b781a7b4a2b1a2a471a751a251))).map Grid.toRows)
private def box30597_1_gram35_run0 : Option (Grid 12) := box30597_1_gram35_run0Rows.map Grid.ofRows
private theorem box30597_1_gram35_run0_eq : (box30597_1_gram33_right.bind (run row30597Orientation.signs 19 0xb791b7619741b160914040b9b0939083b06180619041b32191b781a7b4a2b1a2a471a751a251)) = box30597_1_gram35_run0 := by decide +kernel

private theorem box30597_1_gram35_run : box30597_1_gram33_right.bind (run row30597Orientation.signs 19 0xb791b7619741b160914040b9b0939083b06180619041b32191b781a7b4a2b1a2a471a751a251) = box30597_1_gram35_run0 :=
  box30597_1_gram35_run0_eq

def box30597_1_gram35 : Tree 12 := .close 19 0xb791b7619741b160914040b9b0939083b06180619041b32191b781a7b4a2b1a2a471a751a251
private theorem box30597_1_gram35_checked : box30597_1_gram35.checkToFrom row30597Orientation.signs (fun _ => false) box30597_1_gram33_right = true :=
  Tree.checkToFrom_close_eq box30597_1_gram35_run (by decide +kernel)

def box30597_1_gram33 : Tree 12 := .split 19 0x8175976485a74076a475647542755471b761a751b1a27152615270526052a251502131203210 1 10 (132967291775009) box30597_1_gram34 box30597_1_gram35
private theorem box30597_1_gram33_checked : box30597_1_gram33.checkToFrom row30597Orientation.signs (fun _ => false) box30597_1_gram31_right = true :=
  Tree.checkToFrom_split_eq box30597_1_gram33_run box30597_1_gram33_left_eq box30597_1_gram33_right_eq box30597_1_gram34_checked box30597_1_gram35_checked

def box30597_1_gram31 : Tree 12 := .split 0 0x0 1 2 (131018352342509) box30597_1_gram32 box30597_1_gram33
private theorem box30597_1_gram31_checked : box30597_1_gram31.checkToFrom row30597Orientation.signs (fun _ => false) box30597_1_gram30_left = true :=
  Tree.checkToFrom_split_eq box30597_1_gram31_run box30597_1_gram31_left_eq box30597_1_gram31_right_eq box30597_1_gram32_checked box30597_1_gram33_checked

private def box30597_1_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_1_gram30_right.bind (run row30597Orientation.signs 1 0x81a5))).map Grid.toRows)
private def box30597_1_gram36_run0 : Option (Grid 12) := box30597_1_gram36_run0Rows.map Grid.ofRows
private theorem box30597_1_gram36_run0_eq : (box30597_1_gram30_right.bind (run row30597Orientation.signs 1 0x81a5)) = box30597_1_gram36_run0 := by decide +kernel

private theorem box30597_1_gram36_run : box30597_1_gram30_right.bind (run row30597Orientation.signs 1 0x81a5) = box30597_1_gram36_run0 :=
  box30597_1_gram36_run0_eq

private def box30597_1_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_1_gram36_run0 0 0 1 2 (131018352342509) false).map Grid.toRows)
private def box30597_1_gram36_left : Option (Grid 12) := box30597_1_gram36_leftRows.map Grid.ofRows
private theorem box30597_1_gram36_left_eq : splitChild? row30597Orientation.signs box30597_1_gram36_run0 0 0 1 2 (131018352342509) false = box30597_1_gram36_left := by decide +kernel

private def box30597_1_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_1_gram36_run0 0 0 1 2 (131018352342509) true).map Grid.toRows)
private def box30597_1_gram36_right : Option (Grid 12) := box30597_1_gram36_rightRows.map Grid.ofRows
private theorem box30597_1_gram36_right_eq : splitChild? row30597Orientation.signs box30597_1_gram36_run0 0 0 1 2 (131018352342509) true = box30597_1_gram36_right := by decide +kernel

private def box30597_1_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_1_gram36_left.bind (run row30597Orientation.signs 30 0x60baa0b6b0939041b3213270312073a891b7976432b1a32140213120647542755471b761a7513270b1a271526152705260524052a251a051a6215021))).map Grid.toRows)
private def box30597_1_gram37_run0 : Option (Grid 12) := box30597_1_gram37_run0Rows.map Grid.ofRows
private theorem box30597_1_gram37_run0_eq : (box30597_1_gram36_left.bind (run row30597Orientation.signs 30 0x60baa0b6b0939041b3213270312073a891b7976432b1a32140213120647542755471b761a7513270b1a271526152705260524052a251a051a6215021)) = box30597_1_gram37_run0 := by decide +kernel

private theorem box30597_1_gram37_run : box30597_1_gram36_left.bind (run row30597Orientation.signs 30 0x60baa0b6b0939041b3213270312073a891b7976432b1a32140213120647542755471b761a7513270b1a271526152705260524052a251a051a6215021) = box30597_1_gram37_run0 :=
  box30597_1_gram37_run0_eq

def box30597_1_gram37 : Tree 12 := .close 30 0x60baa0b6b0939041b3213270312073a891b7976432b1a32140213120647542755471b761a7513270b1a271526152705260524052a251a051a6215021
private theorem box30597_1_gram37_checked : box30597_1_gram37.checkToFrom row30597Orientation.signs (fun _ => false) box30597_1_gram36_left = true :=
  Tree.checkToFrom_close_eq box30597_1_gram37_run (by decide +kernel)

private def box30597_1_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_1_gram36_right.bind (run row30597Orientation.signs 32 0x814343b231b2b4a23162a43263b132b1b371637173413140321043b940b9b3a843a831b7638773858475b0949083b4a2b0a2a471b86180617380a370537085ba53a885a7a78581758075b86185ba81a7a7858671b86185a781a7a78585ba7354b86180615370816080a780757354537085ba7354b8619041537091b7817597647354a061a451537085a7b5764076a675647554714071b761a75153104075b1a27152615270526052a251a051a62150213120))).map Grid.toRows)
private def box30597_1_gram38_run0 : Option (Grid 12) := box30597_1_gram38_run0Rows.map Grid.ofRows
private theorem box30597_1_gram38_run0_eq : (box30597_1_gram36_right.bind (run row30597Orientation.signs 32 0x814343b231b2b4a23162a43263b132b1b371637173413140321043b940b9b3a843a831b7638773858475b0949083b4a2b0a2a471b86180617380a370537085ba53a885a7a78581758075b86185ba81a7a7858671b86185a781a7a78585ba7354b86180615370816080a780757354537085ba7354b8619041537091b7817597647354a061a451537085a7b5764076a675647554714071b761a75153104075b1a27152615270526052a251a051a62150213120)) = box30597_1_gram38_run0 := by decide +kernel

private def box30597_1_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_1_gram38_run0.bind (run row30597Orientation.signs 32 0x814343b231b2b4a23162a43263b132b1b371637173413140321043b940b9b3a843a831b7638773858475b0949083b4a2b0a2a471b86180617380a370537085ba53a885a7a78581758075b86185ba81a7a7858671b86185a781a7a78585ba7354b86180615370816080a780757354537085ba))).map Grid.toRows)
private def box30597_1_gram38_run32 : Option (Grid 12) := box30597_1_gram38_run32Rows.map Grid.ofRows
private theorem box30597_1_gram38_run32_eq : (box30597_1_gram38_run0.bind (run row30597Orientation.signs 32 0x814343b231b2b4a23162a43263b132b1b371637173413140321043b940b9b3a843a831b7638773858475b0949083b4a2b0a2a471b86180617380a370537085ba53a885a7a78581758075b86185ba81a7a7858671b86185a781a7a78585ba7354b86180615370816080a780757354537085ba)) = box30597_1_gram38_run32 := by decide +kernel

private def box30597_1_gram38_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_1_gram38_run32.bind (run row30597Orientation.signs 25 0x814343b231b2b4a23162a43263b132b1b371637173413140321043b940b9b3a843a831b7638773858475b0949083b4a2b0a2))).map Grid.toRows)
private def box30597_1_gram38_run64 : Option (Grid 12) := box30597_1_gram38_run64Rows.map Grid.ofRows
private theorem box30597_1_gram38_run64_eq : (box30597_1_gram38_run32.bind (run row30597Orientation.signs 25 0x814343b231b2b4a23162a43263b132b1b371637173413140321043b940b9b3a843a831b7638773858475b0949083b4a2b0a2)) = box30597_1_gram38_run64 := by decide +kernel

private theorem box30597_1_gram38_run : box30597_1_gram36_right.bind (run row30597Orientation.signs 89 0x814343b231b2b4a23162a43263b132b1b371637173413140321043b940b9b3a843a831b7638773858475b0949083b4a2b0a2a471b86180617380a370537085ba53a885a7a78581758075b86185ba81a7a7858671b86185a781a7a78585ba7354b86180615370816080a780757354537085ba7354b8619041537091b7817597647354a061a451537085a7b5764076a675647554714071b761a75153104075b1a27152615270526052a251a051a62150213120) = box30597_1_gram38_run64 :=
  run_from_eq row30597Orientation.signs 32 57 0x814343b231b2b4a23162a43263b132b1b371637173413140321043b940b9b3a843a831b7638773858475b0949083b4a2b0a2a471b86180617380a370537085ba53a885a7a78581758075b86185ba81a7a7858671b86185a781a7a78585ba7354b86180615370816080a780757354537085ba7354b8619041537091b7817597647354a061a451537085a7b5764076a675647554714071b761a75153104075b1a27152615270526052a251a051a62150213120 box30597_1_gram38_run0_eq (run_from_eq row30597Orientation.signs 32 25 0x814343b231b2b4a23162a43263b132b1b371637173413140321043b940b9b3a843a831b7638773858475b0949083b4a2b0a2a471b86180617380a370537085ba53a885a7a78581758075b86185ba81a7a7858671b86185a781a7a78585ba7354b86180615370816080a780757354537085ba box30597_1_gram38_run32_eq (box30597_1_gram38_run64_eq))

def box30597_1_gram38 : Tree 12 := .close 89 0x814343b231b2b4a23162a43263b132b1b371637173413140321043b940b9b3a843a831b7638773858475b0949083b4a2b0a2a471b86180617380a370537085ba53a885a7a78581758075b86185ba81a7a7858671b86185a781a7a78585ba7354b86180615370816080a780757354537085ba7354b8619041537091b7817597647354a061a451537085a7b5764076a675647554714071b761a75153104075b1a27152615270526052a251a051a62150213120
private theorem box30597_1_gram38_checked : box30597_1_gram38.checkToFrom row30597Orientation.signs (fun _ => false) box30597_1_gram36_right = true :=
  Tree.checkToFrom_close_eq box30597_1_gram38_run (by decide +kernel)

def box30597_1_gram36 : Tree 12 := .split 1 0x81a5 1 2 (131018352342509) box30597_1_gram37 box30597_1_gram38
private theorem box30597_1_gram36_checked : box30597_1_gram36.checkToFrom row30597Orientation.signs (fun _ => false) box30597_1_gram30_right = true :=
  Tree.checkToFrom_split_eq box30597_1_gram36_run box30597_1_gram36_left_eq box30597_1_gram36_right_eq box30597_1_gram37_checked box30597_1_gram38_checked

def box30597_1_gram30 : Tree 12 := .split 4 0x64525471b0627152 1 10 (143190072228919) box30597_1_gram31 box30597_1_gram36
private theorem box30597_1_gram30_checked : box30597_1_gram30.checkToFrom row30597Orientation.signs (fun _ => false) box30597_1_gram29_left = true :=
  Tree.checkToFrom_split_eq box30597_1_gram30_run box30597_1_gram30_left_eq box30597_1_gram30_right_eq box30597_1_gram31_checked box30597_1_gram36_checked

private def box30597_1_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_1_gram29_right.bind (run row30597Orientation.signs 4 0x85a7a75131207152))).map Grid.toRows)
private def box30597_1_gram39_run0 : Option (Grid 12) := box30597_1_gram39_run0Rows.map Grid.ofRows
private theorem box30597_1_gram39_run0_eq : (box30597_1_gram29_right.bind (run row30597Orientation.signs 4 0x85a7a75131207152)) = box30597_1_gram39_run0 := by decide +kernel

private theorem box30597_1_gram39_run : box30597_1_gram29_right.bind (run row30597Orientation.signs 4 0x85a7a75131207152) = box30597_1_gram39_run0 :=
  box30597_1_gram39_run0_eq

private def box30597_1_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_1_gram39_run0 0 0 1 10 (143190072228919) false).map Grid.toRows)
private def box30597_1_gram39_left : Option (Grid 12) := box30597_1_gram39_leftRows.map Grid.ofRows
private theorem box30597_1_gram39_left_eq : splitChild? row30597Orientation.signs box30597_1_gram39_run0 0 0 1 10 (143190072228919) false = box30597_1_gram39_left := by decide +kernel

private def box30597_1_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_1_gram39_run0 0 0 1 10 (143190072228919) true).map Grid.toRows)
private def box30597_1_gram39_right : Option (Grid 12) := box30597_1_gram39_rightRows.map Grid.ofRows
private theorem box30597_1_gram39_right_eq : splitChild? row30597Orientation.signs box30597_1_gram39_run0 0 0 1 10 (143190072228919) true = box30597_1_gram39_right := by decide +kernel

private theorem box30597_1_gram40_run : box30597_1_gram39_left.bind (run row30597Orientation.signs 0 0x0) = box30597_1_gram39_left :=
  run_from_zero row30597Orientation.signs 0 box30597_1_gram39_left

private def box30597_1_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_1_gram39_left 0 0 1 2 (165292896348225) false).map Grid.toRows)
private def box30597_1_gram40_left : Option (Grid 12) := box30597_1_gram40_leftRows.map Grid.ofRows
private theorem box30597_1_gram40_left_eq : splitChild? row30597Orientation.signs box30597_1_gram39_left 0 0 1 2 (165292896348225) false = box30597_1_gram40_left := by decide +kernel

private def box30597_1_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_1_gram39_left 0 0 1 2 (165292896348225) true).map Grid.toRows)
private def box30597_1_gram40_right : Option (Grid 12) := box30597_1_gram40_rightRows.map Grid.ofRows
private theorem box30597_1_gram40_right_eq : splitChild? row30597Orientation.signs box30597_1_gram39_left 0 0 1 2 (165292896348225) true = box30597_1_gram40_right := by decide +kernel

private def box30597_1_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_1_gram40_left.bind (run row30597Orientation.signs 32 0x603263b132b1b3713170631073a831b763877385a370537053a885a7a785738085bab861806181a78175a06185a7b576a675b761a7515310b1a27152615270526052a2515021))).map Grid.toRows)
private def box30597_1_gram41_run0 : Option (Grid 12) := box30597_1_gram41_run0Rows.map Grid.ofRows
private theorem box30597_1_gram41_run0_eq : (box30597_1_gram40_left.bind (run row30597Orientation.signs 32 0x603263b132b1b3713170631073a831b763877385a370537053a885a7a785738085bab861806181a78175a06185a7b576a675b761a7515310b1a27152615270526052a2515021)) = box30597_1_gram41_run0 := by decide +kernel

private def box30597_1_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_1_gram41_run0.bind (run row30597Orientation.signs 3 0x603263b132b1))).map Grid.toRows)
private def box30597_1_gram41_run32 : Option (Grid 12) := box30597_1_gram41_run32Rows.map Grid.ofRows
private theorem box30597_1_gram41_run32_eq : (box30597_1_gram41_run0.bind (run row30597Orientation.signs 3 0x603263b132b1)) = box30597_1_gram41_run32 := by decide +kernel

private theorem box30597_1_gram41_run : box30597_1_gram40_left.bind (run row30597Orientation.signs 35 0x603263b132b1b3713170631073a831b763877385a370537053a885a7a785738085bab861806181a78175a06185a7b576a675b761a7515310b1a27152615270526052a2515021) = box30597_1_gram41_run32 :=
  run_from_eq row30597Orientation.signs 32 3 0x603263b132b1b3713170631073a831b763877385a370537053a885a7a785738085bab861806181a78175a06185a7b576a675b761a7515310b1a27152615270526052a2515021 box30597_1_gram41_run0_eq (box30597_1_gram41_run32_eq)

def box30597_1_gram41 : Tree 12 := .close 35 0x603263b132b1b3713170631073a831b763877385a370537053a885a7a785738085bab861806181a78175a06185a7b576a675b761a7515310b1a27152615270526052a2515021
private theorem box30597_1_gram41_checked : box30597_1_gram41.checkToFrom row30597Orientation.signs (fun _ => false) box30597_1_gram40_left = true :=
  Tree.checkToFrom_close_eq box30597_1_gram41_run (by decide +kernel)

private def box30597_1_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_1_gram40_right.bind (run row30597Orientation.signs 29 0x71a5a785857185ba81a781a5b8718571816080a7b5a680a6a67570526052b761a06180615061a751a65181756175b1a2607271527052a2515021))).map Grid.toRows)
private def box30597_1_gram42_run0 : Option (Grid 12) := box30597_1_gram42_run0Rows.map Grid.ofRows
private theorem box30597_1_gram42_run0_eq : (box30597_1_gram40_right.bind (run row30597Orientation.signs 29 0x71a5a785857185ba81a781a5b8718571816080a7b5a680a6a67570526052b761a06180615061a751a65181756175b1a2607271527052a2515021)) = box30597_1_gram42_run0 := by decide +kernel

private theorem box30597_1_gram42_run : box30597_1_gram40_right.bind (run row30597Orientation.signs 29 0x71a5a785857185ba81a781a5b8718571816080a7b5a680a6a67570526052b761a06180615061a751a65181756175b1a2607271527052a2515021) = box30597_1_gram42_run0 :=
  box30597_1_gram42_run0_eq

def box30597_1_gram42 : Tree 12 := .close 29 0x71a5a785857185ba81a781a5b8718571816080a7b5a680a6a67570526052b761a06180615061a751a65181756175b1a2607271527052a2515021
private theorem box30597_1_gram42_checked : box30597_1_gram42.checkToFrom row30597Orientation.signs (fun _ => false) box30597_1_gram40_right = true :=
  Tree.checkToFrom_close_eq box30597_1_gram42_run (by decide +kernel)

def box30597_1_gram40 : Tree 12 := .split 0 0x0 1 2 (165292896348225) box30597_1_gram41 box30597_1_gram42
private theorem box30597_1_gram40_checked : box30597_1_gram40.checkToFrom row30597Orientation.signs (fun _ => false) box30597_1_gram39_left = true :=
  Tree.checkToFrom_split_eq box30597_1_gram40_run box30597_1_gram40_left_eq box30597_1_gram40_right_eq box30597_1_gram41_checked box30597_1_gram42_checked

private def box30597_1_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_1_gram39_right.bind (run row30597Orientation.signs 5 0x817585a781a5a675a751))).map Grid.toRows)
private def box30597_1_gram43_run0 : Option (Grid 12) := box30597_1_gram43_run0Rows.map Grid.ofRows
private theorem box30597_1_gram43_run0_eq : (box30597_1_gram39_right.bind (run row30597Orientation.signs 5 0x817585a781a5a675a751)) = box30597_1_gram43_run0 := by decide +kernel

private theorem box30597_1_gram43_run : box30597_1_gram39_right.bind (run row30597Orientation.signs 5 0x817585a781a5a675a751) = box30597_1_gram43_run0 :=
  box30597_1_gram43_run0_eq

private def box30597_1_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_1_gram43_run0 0 0 1 2 (165292896348225) false).map Grid.toRows)
private def box30597_1_gram43_left : Option (Grid 12) := box30597_1_gram43_leftRows.map Grid.ofRows
private theorem box30597_1_gram43_left_eq : splitChild? row30597Orientation.signs box30597_1_gram43_run0 0 0 1 2 (165292896348225) false = box30597_1_gram43_left := by decide +kernel

private def box30597_1_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_1_gram43_run0 0 0 1 2 (165292896348225) true).map Grid.toRows)
private def box30597_1_gram43_right : Option (Grid 12) := box30597_1_gram43_rightRows.map Grid.ofRows
private theorem box30597_1_gram43_right_eq : splitChild? row30597Orientation.signs box30597_1_gram43_run0 0 0 1 2 (165292896348225) true = box30597_1_gram43_right := by decide +kernel

private def box30597_1_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_1_gram43_left.bind (run row30597Orientation.signs 10 0x81a681a5a67586718571a75181a781a671526152))).map Grid.toRows)
private def box30597_1_gram44_run0 : Option (Grid 12) := box30597_1_gram44_run0Rows.map Grid.ofRows
private theorem box30597_1_gram44_run0_eq : (box30597_1_gram43_left.bind (run row30597Orientation.signs 10 0x81a681a5a67586718571a75181a781a671526152)) = box30597_1_gram44_run0 := by decide +kernel

private theorem box30597_1_gram44_run : box30597_1_gram43_left.bind (run row30597Orientation.signs 10 0x81a681a5a67586718571a75181a781a671526152) = box30597_1_gram44_run0 :=
  box30597_1_gram44_run0_eq

def box30597_1_gram44 : Tree 12 := .close 10 0x81a681a5a67586718571a75181a781a671526152
private theorem box30597_1_gram44_checked : box30597_1_gram44.checkToFrom row30597Orientation.signs (fun _ => false) box30597_1_gram43_left = true :=
  Tree.checkToFrom_close_eq box30597_1_gram44_run (by decide +kernel)

private def box30597_1_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_1_gram43_right.bind (run row30597Orientation.signs 6 0xa175a78181a781a681757152))).map Grid.toRows)
private def box30597_1_gram45_run0 : Option (Grid 12) := box30597_1_gram45_run0Rows.map Grid.ofRows
private theorem box30597_1_gram45_run0_eq : (box30597_1_gram43_right.bind (run row30597Orientation.signs 6 0xa175a78181a781a681757152)) = box30597_1_gram45_run0 := by decide +kernel

private theorem box30597_1_gram45_run : box30597_1_gram43_right.bind (run row30597Orientation.signs 6 0xa175a78181a781a681757152) = box30597_1_gram45_run0 :=
  box30597_1_gram45_run0_eq

def box30597_1_gram45 : Tree 12 := .close 6 0xa175a78181a781a681757152
private theorem box30597_1_gram45_checked : box30597_1_gram45.checkToFrom row30597Orientation.signs (fun _ => false) box30597_1_gram43_right = true :=
  Tree.checkToFrom_close_eq box30597_1_gram45_run (by decide +kernel)

def box30597_1_gram43 : Tree 12 := .split 5 0x817585a781a5a675a751 1 2 (165292896348225) box30597_1_gram44 box30597_1_gram45
private theorem box30597_1_gram43_checked : box30597_1_gram43.checkToFrom row30597Orientation.signs (fun _ => false) box30597_1_gram39_right = true :=
  Tree.checkToFrom_split_eq box30597_1_gram43_run box30597_1_gram43_left_eq box30597_1_gram43_right_eq box30597_1_gram44_checked box30597_1_gram45_checked

def box30597_1_gram39 : Tree 12 := .split 4 0x85a7a75131207152 1 10 (143190072228919) box30597_1_gram40 box30597_1_gram43
private theorem box30597_1_gram39_checked : box30597_1_gram39.checkToFrom row30597Orientation.signs (fun _ => false) box30597_1_gram29_right = true :=
  Tree.checkToFrom_split_eq box30597_1_gram39_run box30597_1_gram39_left_eq box30597_1_gram39_right_eq box30597_1_gram40_checked box30597_1_gram43_checked

def box30597_1_gram29 : Tree 12 := .split 0 0x0 1 2 (148155624345367) box30597_1_gram30 box30597_1_gram39
private theorem box30597_1_gram29_checked : box30597_1_gram29.checkToFrom row30597Orientation.signs (fun _ => false) box30597_1_gram28_left = true :=
  Tree.checkToFrom_split_eq box30597_1_gram29_run box30597_1_gram29_left_eq box30597_1_gram29_right_eq box30597_1_gram30_checked box30597_1_gram39_checked

private theorem box30597_1_gram46_run : box30597_1_gram28_right.bind (run row30597Orientation.signs 0 0x0) = box30597_1_gram28_right :=
  run_from_zero row30597Orientation.signs 0 box30597_1_gram28_right

private def box30597_1_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_1_gram28_right 0 0 1 2 (148155624345367) false).map Grid.toRows)
private def box30597_1_gram46_left : Option (Grid 12) := box30597_1_gram46_leftRows.map Grid.ofRows
private theorem box30597_1_gram46_left_eq : splitChild? row30597Orientation.signs box30597_1_gram28_right 0 0 1 2 (148155624345367) false = box30597_1_gram46_left := by decide +kernel

private def box30597_1_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_1_gram28_right 0 0 1 2 (148155624345367) true).map Grid.toRows)
private def box30597_1_gram46_right : Option (Grid 12) := box30597_1_gram46_rightRows.map Grid.ofRows
private theorem box30597_1_gram46_right_eq : splitChild? row30597Orientation.signs box30597_1_gram28_right 0 0 1 2 (148155624345367) true = box30597_1_gram46_right := by decide +kernel

private def box30597_1_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_1_gram46_left.bind (run row30597Orientation.signs 3 0x5471b0627152))).map Grid.toRows)
private def box30597_1_gram47_run0 : Option (Grid 12) := box30597_1_gram47_run0Rows.map Grid.ofRows
private theorem box30597_1_gram47_run0_eq : (box30597_1_gram46_left.bind (run row30597Orientation.signs 3 0x5471b0627152)) = box30597_1_gram47_run0 := by decide +kernel

private theorem box30597_1_gram47_run : box30597_1_gram46_left.bind (run row30597Orientation.signs 3 0x5471b0627152) = box30597_1_gram47_run0 :=
  box30597_1_gram47_run0_eq

private def box30597_1_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_1_gram47_run0 0 0 1 10 (184081194044559) false).map Grid.toRows)
private def box30597_1_gram47_left : Option (Grid 12) := box30597_1_gram47_leftRows.map Grid.ofRows
private theorem box30597_1_gram47_left_eq : splitChild? row30597Orientation.signs box30597_1_gram47_run0 0 0 1 10 (184081194044559) false = box30597_1_gram47_left := by decide +kernel

private def box30597_1_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_1_gram47_run0 0 0 1 10 (184081194044559) true).map Grid.toRows)
private def box30597_1_gram47_right : Option (Grid 12) := box30597_1_gram47_rightRows.map Grid.ofRows
private theorem box30597_1_gram47_right_eq : splitChild? row30597Orientation.signs box30597_1_gram47_run0 0 0 1 10 (184081194044559) true = box30597_1_gram47_right := by decide +kernel

private theorem box30597_1_gram48_run : box30597_1_gram47_left.bind (run row30597Orientation.signs 0 0x0) = box30597_1_gram47_left :=
  run_from_zero row30597Orientation.signs 0 box30597_1_gram47_left

private def box30597_1_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_1_gram47_left 0 0 1 2 (131018352342509) false).map Grid.toRows)
private def box30597_1_gram48_left : Option (Grid 12) := box30597_1_gram48_leftRows.map Grid.ofRows
private theorem box30597_1_gram48_left_eq : splitChild? row30597Orientation.signs box30597_1_gram47_left 0 0 1 2 (131018352342509) false = box30597_1_gram48_left := by decide +kernel

private def box30597_1_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_1_gram47_left 0 0 1 2 (131018352342509) true).map Grid.toRows)
private def box30597_1_gram48_right : Option (Grid 12) := box30597_1_gram48_rightRows.map Grid.ofRows
private theorem box30597_1_gram48_right_eq : splitChild? row30597Orientation.signs box30597_1_gram47_left 0 0 1 2 (131018352342509) true = box30597_1_gram48_right := by decide +kernel

private def box30597_1_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_1_gram48_left.bind (run row30597Orientation.signs 29 0xb760b73073a8b0939041b370a37073a891b79764b321a320312064755471b761b061a751327064104075b1a27152615270526052a251a0515021))).map Grid.toRows)
private def box30597_1_gram49_run0 : Option (Grid 12) := box30597_1_gram49_run0Rows.map Grid.ofRows
private theorem box30597_1_gram49_run0_eq : (box30597_1_gram48_left.bind (run row30597Orientation.signs 29 0xb760b73073a8b0939041b370a37073a891b79764b321a320312064755471b761b061a751327064104075b1a27152615270526052a251a0515021)) = box30597_1_gram49_run0 := by decide +kernel

private theorem box30597_1_gram49_run : box30597_1_gram48_left.bind (run row30597Orientation.signs 29 0xb760b73073a8b0939041b370a37073a891b79764b321a320312064755471b761b061a751327064104075b1a27152615270526052a251a0515021) = box30597_1_gram49_run0 :=
  box30597_1_gram49_run0_eq

def box30597_1_gram49 : Tree 12 := .close 29 0xb760b73073a8b0939041b370a37073a891b79764b321a320312064755471b761b061a751327064104075b1a27152615270526052a251a0515021
private theorem box30597_1_gram49_checked : box30597_1_gram49.checkToFrom row30597Orientation.signs (fun _ => false) box30597_1_gram48_left = true :=
  Tree.checkToFrom_close_eq box30597_1_gram49_run (by decide +kernel)

private def box30597_1_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_1_gram48_right.bind (run row30597Orientation.signs 24 0xa18781a571a5a7858175857185ba81a781a5b861816085a780a7b576b761a751b1a27152615270526052a251a0515021))).map Grid.toRows)
private def box30597_1_gram50_run0 : Option (Grid 12) := box30597_1_gram50_run0Rows.map Grid.ofRows
private theorem box30597_1_gram50_run0_eq : (box30597_1_gram48_right.bind (run row30597Orientation.signs 24 0xa18781a571a5a7858175857185ba81a781a5b861816085a780a7b576b761a751b1a27152615270526052a251a0515021)) = box30597_1_gram50_run0 := by decide +kernel

private theorem box30597_1_gram50_run : box30597_1_gram48_right.bind (run row30597Orientation.signs 24 0xa18781a571a5a7858175857185ba81a781a5b861816085a780a7b576b761a751b1a27152615270526052a251a0515021) = box30597_1_gram50_run0 :=
  box30597_1_gram50_run0_eq

def box30597_1_gram50 : Tree 12 := .close 24 0xa18781a571a5a7858175857185ba81a781a5b861816085a780a7b576b761a751b1a27152615270526052a251a0515021
private theorem box30597_1_gram50_checked : box30597_1_gram50.checkToFrom row30597Orientation.signs (fun _ => false) box30597_1_gram48_right = true :=
  Tree.checkToFrom_close_eq box30597_1_gram50_run (by decide +kernel)

def box30597_1_gram48 : Tree 12 := .split 0 0x0 1 2 (131018352342509) box30597_1_gram49 box30597_1_gram50
private theorem box30597_1_gram48_checked : box30597_1_gram48.checkToFrom row30597Orientation.signs (fun _ => false) box30597_1_gram47_left = true :=
  Tree.checkToFrom_split_eq box30597_1_gram48_run box30597_1_gram48_left_eq box30597_1_gram48_right_eq box30597_1_gram49_checked box30597_1_gram50_checked

private def box30597_1_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_1_gram47_right.bind (run row30597Orientation.signs 4 0x81a585a7a751a451))).map Grid.toRows)
private def box30597_1_gram51_run0 : Option (Grid 12) := box30597_1_gram51_run0Rows.map Grid.ofRows
private theorem box30597_1_gram51_run0_eq : (box30597_1_gram47_right.bind (run row30597Orientation.signs 4 0x81a585a7a751a451)) = box30597_1_gram51_run0 := by decide +kernel

private theorem box30597_1_gram51_run : box30597_1_gram47_right.bind (run row30597Orientation.signs 4 0x81a585a7a751a451) = box30597_1_gram51_run0 :=
  box30597_1_gram51_run0_eq

private def box30597_1_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_1_gram51_run0 0 0 1 2 (131018352342509) false).map Grid.toRows)
private def box30597_1_gram51_left : Option (Grid 12) := box30597_1_gram51_leftRows.map Grid.ofRows
private theorem box30597_1_gram51_left_eq : splitChild? row30597Orientation.signs box30597_1_gram51_run0 0 0 1 2 (131018352342509) false = box30597_1_gram51_left := by decide +kernel

private def box30597_1_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_1_gram51_run0 0 0 1 2 (131018352342509) true).map Grid.toRows)
private def box30597_1_gram51_right : Option (Grid 12) := box30597_1_gram51_rightRows.map Grid.ofRows
private theorem box30597_1_gram51_right_eq : splitChild? row30597Orientation.signs box30597_1_gram51_run0 0 0 1 2 (131018352342509) true = box30597_1_gram51_right := by decide +kernel

private def box30597_1_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_1_gram51_left.bind (run row30597Orientation.signs 32 0x714343b973a871a5a78543858475b370a3705370317073a885a7a785b475a320312085bab5765471b861b761b061a7513270816080a7b4a2b1a2b0a27152615270526052a251a0515021))).map Grid.toRows)
private def box30597_1_gram52_run0 : Option (Grid 12) := box30597_1_gram52_run0Rows.map Grid.ofRows
private theorem box30597_1_gram52_run0_eq : (box30597_1_gram51_left.bind (run row30597Orientation.signs 32 0x714343b973a871a5a78543858475b370a3705370317073a885a7a785b475a320312085bab5765471b861b761b061a7513270816080a7b4a2b1a2b0a27152615270526052a251a0515021)) = box30597_1_gram52_run0 := by decide +kernel

private def box30597_1_gram52_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_1_gram52_run0.bind (run row30597Orientation.signs 5 0x714343b973a871a5a785))).map Grid.toRows)
private def box30597_1_gram52_run32 : Option (Grid 12) := box30597_1_gram52_run32Rows.map Grid.ofRows
private theorem box30597_1_gram52_run32_eq : (box30597_1_gram52_run0.bind (run row30597Orientation.signs 5 0x714343b973a871a5a785)) = box30597_1_gram52_run32 := by decide +kernel

private theorem box30597_1_gram52_run : box30597_1_gram51_left.bind (run row30597Orientation.signs 37 0x714343b973a871a5a78543858475b370a3705370317073a885a7a785b475a320312085bab5765471b861b761b061a7513270816080a7b4a2b1a2b0a27152615270526052a251a0515021) = box30597_1_gram52_run32 :=
  run_from_eq row30597Orientation.signs 32 5 0x714343b973a871a5a78543858475b370a3705370317073a885a7a785b475a320312085bab5765471b861b761b061a7513270816080a7b4a2b1a2b0a27152615270526052a251a0515021 box30597_1_gram52_run0_eq (box30597_1_gram52_run32_eq)

def box30597_1_gram52 : Tree 12 := .close 37 0x714343b973a871a5a78543858475b370a3705370317073a885a7a785b475a320312085bab5765471b861b761b061a7513270816080a7b4a2b1a2b0a27152615270526052a251a0515021
private theorem box30597_1_gram52_checked : box30597_1_gram52.checkToFrom row30597Orientation.signs (fun _ => false) box30597_1_gram51_left = true :=
  Tree.checkToFrom_close_eq box30597_1_gram52_run (by decide +kernel)

private def box30597_1_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_1_gram51_right.bind (run row30597Orientation.signs 21 0xa18781a5a78581758571816085ba80a7b576b861b761a7518175b1a27152615270526052a251a0515021))).map Grid.toRows)
private def box30597_1_gram53_run0 : Option (Grid 12) := box30597_1_gram53_run0Rows.map Grid.ofRows
private theorem box30597_1_gram53_run0_eq : (box30597_1_gram51_right.bind (run row30597Orientation.signs 21 0xa18781a5a78581758571816085ba80a7b576b861b761a7518175b1a27152615270526052a251a0515021)) = box30597_1_gram53_run0 := by decide +kernel

private theorem box30597_1_gram53_run : box30597_1_gram51_right.bind (run row30597Orientation.signs 21 0xa18781a5a78581758571816085ba80a7b576b861b761a7518175b1a27152615270526052a251a0515021) = box30597_1_gram53_run0 :=
  box30597_1_gram53_run0_eq

def box30597_1_gram53 : Tree 12 := .close 21 0xa18781a5a78581758571816085ba80a7b576b861b761a7518175b1a27152615270526052a251a0515021
private theorem box30597_1_gram53_checked : box30597_1_gram53.checkToFrom row30597Orientation.signs (fun _ => false) box30597_1_gram51_right = true :=
  Tree.checkToFrom_close_eq box30597_1_gram53_run (by decide +kernel)

def box30597_1_gram51 : Tree 12 := .split 4 0x81a585a7a751a451 1 2 (131018352342509) box30597_1_gram52 box30597_1_gram53
private theorem box30597_1_gram51_checked : box30597_1_gram51.checkToFrom row30597Orientation.signs (fun _ => false) box30597_1_gram47_right = true :=
  Tree.checkToFrom_split_eq box30597_1_gram51_run box30597_1_gram51_left_eq box30597_1_gram51_right_eq box30597_1_gram52_checked box30597_1_gram53_checked

def box30597_1_gram47 : Tree 12 := .split 3 0x5471b0627152 1 10 (184081194044559) box30597_1_gram48 box30597_1_gram51
private theorem box30597_1_gram47_checked : box30597_1_gram47.checkToFrom row30597Orientation.signs (fun _ => false) box30597_1_gram46_left = true :=
  Tree.checkToFrom_split_eq box30597_1_gram47_run box30597_1_gram47_left_eq box30597_1_gram47_right_eq box30597_1_gram48_checked box30597_1_gram51_checked

private def box30597_1_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_1_gram46_right.bind (run row30597Orientation.signs 7 0x75a8857181a5817585a7a7517152))).map Grid.toRows)
private def box30597_1_gram54_run0 : Option (Grid 12) := box30597_1_gram54_run0Rows.map Grid.ofRows
private theorem box30597_1_gram54_run0_eq : (box30597_1_gram46_right.bind (run row30597Orientation.signs 7 0x75a8857181a5817585a7a7517152)) = box30597_1_gram54_run0 := by decide +kernel

private theorem box30597_1_gram54_run : box30597_1_gram46_right.bind (run row30597Orientation.signs 7 0x75a8857181a5817585a7a7517152) = box30597_1_gram54_run0 :=
  box30597_1_gram54_run0_eq

def box30597_1_gram54 : Tree 12 := .close 7 0x75a8857181a5817585a7a7517152
private theorem box30597_1_gram54_checked : box30597_1_gram54.checkToFrom row30597Orientation.signs (fun _ => false) box30597_1_gram46_right = true :=
  Tree.checkToFrom_close_eq box30597_1_gram54_run (by decide +kernel)

def box30597_1_gram46 : Tree 12 := .split 0 0x0 1 2 (148155624345367) box30597_1_gram47 box30597_1_gram54
private theorem box30597_1_gram46_checked : box30597_1_gram46.checkToFrom row30597Orientation.signs (fun _ => false) box30597_1_gram28_right = true :=
  Tree.checkToFrom_split_eq box30597_1_gram46_run box30597_1_gram46_left_eq box30597_1_gram46_right_eq box30597_1_gram47_checked box30597_1_gram54_checked

def box30597_1_gram28 : Tree 12 := .split 1 0x3210 1 10 (163635633136739) box30597_1_gram29 box30597_1_gram46
private theorem box30597_1_gram28_checked : box30597_1_gram28.checkToFrom row30597Orientation.signs (fun _ => false) box30597_1_gram26_right = true :=
  Tree.checkToFrom_split_eq box30597_1_gram28_run box30597_1_gram28_left_eq box30597_1_gram28_right_eq box30597_1_gram29_checked box30597_1_gram46_checked

def box30597_1_gram26 : Tree 12 := .split 2 0xb1a581a5 1 2 (113881080339652) box30597_1_gram27 box30597_1_gram28
theorem box30597_1_gram26_checked : box30597_1_gram26.checkToFrom row30597Orientation.signs (fun _ => false) box30597_1_gram0_right = true :=
  Tree.checkToFrom_split_eq box30597_1_gram26_run box30597_1_gram26_left_eq box30597_1_gram26_right_eq box30597_1_gram27_checked box30597_1_gram28_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
