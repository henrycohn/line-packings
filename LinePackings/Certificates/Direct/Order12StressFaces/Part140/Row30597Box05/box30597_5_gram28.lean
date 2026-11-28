module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30597Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30597Box05.Bounds

/-! # Gram checks for row 30597 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30597_5_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_5_gram0_right.bind (run row30597Orientation.signs 2 0xb1a581a5))).map Grid.toRows)
private def box30597_5_gram28_run0 : Option (Grid 12) := box30597_5_gram28_run0Rows.map Grid.ofRows
private theorem box30597_5_gram28_run0_eq : (box30597_5_gram0_right.bind (run row30597Orientation.signs 2 0xb1a581a5)) = box30597_5_gram28_run0 := by decide +kernel

private theorem box30597_5_gram28_run : box30597_5_gram0_right.bind (run row30597Orientation.signs 2 0xb1a581a5) = box30597_5_gram28_run0 :=
  box30597_5_gram28_run0_eq

private def box30597_5_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_5_gram28_run0 0 0 1 2 (113458409744342) false).map Grid.toRows)
private def box30597_5_gram28_left : Option (Grid 12) := box30597_5_gram28_leftRows.map Grid.ofRows
private theorem box30597_5_gram28_left_eq : splitChild? row30597Orientation.signs box30597_5_gram28_run0 0 0 1 2 (113458409744342) false = box30597_5_gram28_left := by decide +kernel

private def box30597_5_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_5_gram28_run0 0 0 1 2 (113458409744342) true).map Grid.toRows)
private def box30597_5_gram28_right : Option (Grid 12) := box30597_5_gram28_rightRows.map Grid.ofRows
private theorem box30597_5_gram28_right_eq : splitChild? row30597Orientation.signs box30597_5_gram28_run0 0 0 1 2 (113458409744342) true = box30597_5_gram28_right := by decide +kernel

private def box30597_5_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_5_gram28_left.bind (run row30597Orientation.signs 32 0x85ba73b963b943b995b792b791b790b7b597b097b4759754925471549054b093a4b2b1a2b5727152615270525471b861b761b361b16081603160954095b7b597b19795b6b57642758175217596749764975496547154b09360525471b3616321502140213270b170b7603160954090b764754275217597647154b093b1a2b0a2715261527052605296715471b761b361a051405195416321502140216370327031609140321090b7647542752175917497647154b093b1a2b0a2715261527052605296715471b761b361a0514051904163215021402163703270316091403210647542752175907595749274917497647154b1a2715261527052605254714051954150214021637064754275217596747154715270526052547150216350532032104076647521757154715260525471502132702175715471527052547121757154b062715254215021217571545471217661757154645254717152))).map Grid.toRows)
private def box30597_5_gram29_run0 : Option (Grid 12) := box30597_5_gram29_run0Rows.map Grid.ofRows
private theorem box30597_5_gram29_run0_eq : (box30597_5_gram28_left.bind (run row30597Orientation.signs 32 0x85ba73b963b943b995b792b791b790b7b597b097b4759754925471549054b093a4b2b1a2b5727152615270525471b861b761b361b16081603160954095b7b597b19795b6b57642758175217596749764975496547154b09360525471b3616321502140213270b170b7603160954090b764754275217597647154b093b1a2b0a2715261527052605296715471b761b361a051405195416321502140216370327031609140321090b7647542752175917497647154b093b1a2b0a2715261527052605296715471b761b361a0514051904163215021402163703270316091403210647542752175907595749274917497647154b1a2715261527052605254714051954150214021637064754275217596747154715270526052547150216350532032104076647521757154715260525471502132702175715471527052547121757154b062715254215021217571545471217661757154645254717152)) = box30597_5_gram29_run0 := by decide +kernel

private def box30597_5_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_5_gram29_run0.bind (run row30597Orientation.signs 32 0x85ba73b963b943b995b792b791b790b7b597b097b4759754925471549054b093a4b2b1a2b5727152615270525471b861b761b361b16081603160954095b7b597b19795b6b57642758175217596749764975496547154b09360525471b3616321502140213270b170b7603160954090b764754275217597647154b093b1a2b0a2715261527052605296715471b761b361a051405195416321502140216370327031609140321090b7647542752175917497647154b093b1a2b0a2715261527052605296715471b761b361a0514051904163215021402163703270316091403210647542752175907595749274917497647154b1a271526152705260525471405195415021402163706475427521759674715471527052605254715021))).map Grid.toRows)
private def box30597_5_gram29_run32 : Option (Grid 12) := box30597_5_gram29_run32Rows.map Grid.ofRows
private theorem box30597_5_gram29_run32_eq : (box30597_5_gram29_run0.bind (run row30597Orientation.signs 32 0x85ba73b963b943b995b792b791b790b7b597b097b4759754925471549054b093a4b2b1a2b5727152615270525471b861b761b361b16081603160954095b7b597b19795b6b57642758175217596749764975496547154b09360525471b3616321502140213270b170b7603160954090b764754275217597647154b093b1a2b0a2715261527052605296715471b761b361a051405195416321502140216370327031609140321090b7647542752175917497647154b093b1a2b0a2715261527052605296715471b761b361a0514051904163215021402163703270316091403210647542752175907595749274917497647154b1a271526152705260525471405195415021402163706475427521759674715471527052605254715021)) = box30597_5_gram29_run32 := by decide +kernel

private def box30597_5_gram29_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_5_gram29_run32.bind (run row30597Orientation.signs 32 0x85ba73b963b943b995b792b791b790b7b597b097b4759754925471549054b093a4b2b1a2b5727152615270525471b861b761b361b16081603160954095b7b597b19795b6b57642758175217596749764975496547154b09360525471b3616321502140213270b170b7603160954090b764754275217597647154b093b1a2b0a2715261527052605296715471b761b361a051405195416321502140216370327031609140321090b7647542752175917497647154b093b1a2b0a2715261527052605296715471b761b361a05140519041632150214021637032703160))).map Grid.toRows)
private def box30597_5_gram29_run64 : Option (Grid 12) := box30597_5_gram29_run64Rows.map Grid.ofRows
private theorem box30597_5_gram29_run64_eq : (box30597_5_gram29_run32.bind (run row30597Orientation.signs 32 0x85ba73b963b943b995b792b791b790b7b597b097b4759754925471549054b093a4b2b1a2b5727152615270525471b861b761b361b16081603160954095b7b597b19795b6b57642758175217596749764975496547154b09360525471b3616321502140213270b170b7603160954090b764754275217597647154b093b1a2b0a2715261527052605296715471b761b361a051405195416321502140216370327031609140321090b7647542752175917497647154b093b1a2b0a2715261527052605296715471b761b361a05140519041632150214021637032703160)) = box30597_5_gram29_run64 := by decide +kernel

private def box30597_5_gram29_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_5_gram29_run64.bind (run row30597Orientation.signs 32 0x85ba73b963b943b995b792b791b790b7b597b097b4759754925471549054b093a4b2b1a2b5727152615270525471b861b761b361b16081603160954095b7b597b19795b6b57642758175217596749764975496547154b09360525471b3616321502140213270b170b7603160954090b764754275217597647154b093b1a2b0a2715261527052605296715471b761b361a05140519541632150214021))).map Grid.toRows)
private def box30597_5_gram29_run96 : Option (Grid 12) := box30597_5_gram29_run96Rows.map Grid.ofRows
private theorem box30597_5_gram29_run96_eq : (box30597_5_gram29_run64.bind (run row30597Orientation.signs 32 0x85ba73b963b943b995b792b791b790b7b597b097b4759754925471549054b093a4b2b1a2b5727152615270525471b861b761b361b16081603160954095b7b597b19795b6b57642758175217596749764975496547154b09360525471b3616321502140213270b170b7603160954090b764754275217597647154b093b1a2b0a2715261527052605296715471b761b361a05140519541632150214021)) = box30597_5_gram29_run96 := by decide +kernel

private def box30597_5_gram29_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_5_gram29_run96.bind (run row30597Orientation.signs 32 0x85ba73b963b943b995b792b791b790b7b597b097b4759754925471549054b093a4b2b1a2b5727152615270525471b861b761b361b16081603160954095b7b597b19795b6b57642758175217596749764975496547154b09360525471))).map Grid.toRows)
private def box30597_5_gram29_run128 : Option (Grid 12) := box30597_5_gram29_run128Rows.map Grid.ofRows
private theorem box30597_5_gram29_run128_eq : (box30597_5_gram29_run96.bind (run row30597Orientation.signs 32 0x85ba73b963b943b995b792b791b790b7b597b097b4759754925471549054b093a4b2b1a2b5727152615270525471b861b761b361b16081603160954095b7b597b19795b6b57642758175217596749764975496547154b09360525471)) = box30597_5_gram29_run128 := by decide +kernel

private def box30597_5_gram29_run160Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_5_gram29_run128.bind (run row30597Orientation.signs 14 0x85ba73b963b943b995b792b791b790b7b597b097b475975492547154))).map Grid.toRows)
private def box30597_5_gram29_run160 : Option (Grid 12) := box30597_5_gram29_run160Rows.map Grid.ofRows
private theorem box30597_5_gram29_run160_eq : (box30597_5_gram29_run128.bind (run row30597Orientation.signs 14 0x85ba73b963b943b995b792b791b790b7b597b097b475975492547154)) = box30597_5_gram29_run160 := by decide +kernel

private theorem box30597_5_gram29_run : box30597_5_gram28_left.bind (run row30597Orientation.signs 174 0x85ba73b963b943b995b792b791b790b7b597b097b4759754925471549054b093a4b2b1a2b5727152615270525471b861b761b361b16081603160954095b7b597b19795b6b57642758175217596749764975496547154b09360525471b3616321502140213270b170b7603160954090b764754275217597647154b093b1a2b0a2715261527052605296715471b761b361a051405195416321502140216370327031609140321090b7647542752175917497647154b093b1a2b0a2715261527052605296715471b761b361a0514051904163215021402163703270316091403210647542752175907595749274917497647154b1a2715261527052605254714051954150214021637064754275217596747154715270526052547150216350532032104076647521757154715260525471502132702175715471527052547121757154b062715254215021217571545471217661757154645254717152) = box30597_5_gram29_run160 :=
  run_from_eq row30597Orientation.signs 32 142 0x85ba73b963b943b995b792b791b790b7b597b097b4759754925471549054b093a4b2b1a2b5727152615270525471b861b761b361b16081603160954095b7b597b19795b6b57642758175217596749764975496547154b09360525471b3616321502140213270b170b7603160954090b764754275217597647154b093b1a2b0a2715261527052605296715471b761b361a051405195416321502140216370327031609140321090b7647542752175917497647154b093b1a2b0a2715261527052605296715471b761b361a0514051904163215021402163703270316091403210647542752175907595749274917497647154b1a2715261527052605254714051954150214021637064754275217596747154715270526052547150216350532032104076647521757154715260525471502132702175715471527052547121757154b062715254215021217571545471217661757154645254717152 box30597_5_gram29_run0_eq (run_from_eq row30597Orientation.signs 32 110 0x85ba73b963b943b995b792b791b790b7b597b097b4759754925471549054b093a4b2b1a2b5727152615270525471b861b761b361b16081603160954095b7b597b19795b6b57642758175217596749764975496547154b09360525471b3616321502140213270b170b7603160954090b764754275217597647154b093b1a2b0a2715261527052605296715471b761b361a051405195416321502140216370327031609140321090b7647542752175917497647154b093b1a2b0a2715261527052605296715471b761b361a0514051904163215021402163703270316091403210647542752175907595749274917497647154b1a271526152705260525471405195415021402163706475427521759674715471527052605254715021 box30597_5_gram29_run32_eq (run_from_eq row30597Orientation.signs 32 78 0x85ba73b963b943b995b792b791b790b7b597b097b4759754925471549054b093a4b2b1a2b5727152615270525471b861b761b361b16081603160954095b7b597b19795b6b57642758175217596749764975496547154b09360525471b3616321502140213270b170b7603160954090b764754275217597647154b093b1a2b0a2715261527052605296715471b761b361a051405195416321502140216370327031609140321090b7647542752175917497647154b093b1a2b0a2715261527052605296715471b761b361a05140519041632150214021637032703160 box30597_5_gram29_run64_eq (run_from_eq row30597Orientation.signs 32 46 0x85ba73b963b943b995b792b791b790b7b597b097b4759754925471549054b093a4b2b1a2b5727152615270525471b861b761b361b16081603160954095b7b597b19795b6b57642758175217596749764975496547154b09360525471b3616321502140213270b170b7603160954090b764754275217597647154b093b1a2b0a2715261527052605296715471b761b361a05140519541632150214021 box30597_5_gram29_run96_eq (run_from_eq row30597Orientation.signs 32 14 0x85ba73b963b943b995b792b791b790b7b597b097b4759754925471549054b093a4b2b1a2b5727152615270525471b861b761b361b16081603160954095b7b597b19795b6b57642758175217596749764975496547154b09360525471 box30597_5_gram29_run128_eq (box30597_5_gram29_run160_eq)))))

private def box30597_5_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_5_gram29_run160 0 0 1 10 (167648147272734) false).map Grid.toRows)
private def box30597_5_gram29_left : Option (Grid 12) := box30597_5_gram29_leftRows.map Grid.ofRows
private theorem box30597_5_gram29_left_eq : splitChild? row30597Orientation.signs box30597_5_gram29_run160 0 0 1 10 (167648147272734) false = box30597_5_gram29_left := by decide +kernel

private def box30597_5_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_5_gram29_run160 0 0 1 10 (167648147272734) true).map Grid.toRows)
private def box30597_5_gram29_right : Option (Grid 12) := box30597_5_gram29_rightRows.map Grid.ofRows
private theorem box30597_5_gram29_right_eq : splitChild? row30597Orientation.signs box30597_5_gram29_run160 0 0 1 10 (167648147272734) true = box30597_5_gram29_right := by decide +kernel

private def box30597_5_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_5_gram29_left.bind (run row30597Orientation.signs 4 0xb1a2b162b2a1b160))).map Grid.toRows)
private def box30597_5_gram30_run0 : Option (Grid 12) := box30597_5_gram30_run0Rows.map Grid.ofRows
private theorem box30597_5_gram30_run0_eq : (box30597_5_gram29_left.bind (run row30597Orientation.signs 4 0xb1a2b162b2a1b160)) = box30597_5_gram30_run0 := by decide +kernel

private theorem box30597_5_gram30_run : box30597_5_gram29_left.bind (run row30597Orientation.signs 4 0xb1a2b162b2a1b160) = box30597_5_gram30_run0 :=
  box30597_5_gram30_run0_eq

def box30597_5_gram30 : Tree 12 := .close 4 0xb1a2b162b2a1b160
private theorem box30597_5_gram30_checked : box30597_5_gram30.checkToFrom row30597Orientation.signs (fun _ => false) box30597_5_gram29_left = true :=
  Tree.checkToFrom_close_eq box30597_5_gram30_run (by decide +kernel)

private def box30597_5_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_5_gram29_right.bind (run row30597Orientation.signs 32 0xa78585a48574a7548453a4b2b4a2b4925471b261a261a421a6b092a05370b160421085ba73b943b940b973a890b7b0978475427521759754a354a2547154a9b2b4a2b1a270526052a9425471b861b761b261b061a751a451a251a051a421b321502140215370b16031609540534092103210))).map Grid.toRows)
private def box30597_5_gram31_run0 : Option (Grid 12) := box30597_5_gram31_run0Rows.map Grid.ofRows
private theorem box30597_5_gram31_run0_eq : (box30597_5_gram29_right.bind (run row30597Orientation.signs 32 0xa78585a48574a7548453a4b2b4a2b4925471b261a261a421a6b092a05370b160421085ba73b943b940b973a890b7b0978475427521759754a354a2547154a9b2b4a2b1a270526052a9425471b861b761b261b061a751a451a251a051a421b321502140215370b16031609540534092103210)) = box30597_5_gram31_run0 := by decide +kernel

private def box30597_5_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_5_gram31_run0.bind (run row30597Orientation.signs 25 0xa78585a48574a7548453a4b2b4a2b4925471b261a261a421a6b092a05370b160421085ba73b943b940b973a890b7b0978475))).map Grid.toRows)
private def box30597_5_gram31_run32 : Option (Grid 12) := box30597_5_gram31_run32Rows.map Grid.ofRows
private theorem box30597_5_gram31_run32_eq : (box30597_5_gram31_run0.bind (run row30597Orientation.signs 25 0xa78585a48574a7548453a4b2b4a2b4925471b261a261a421a6b092a05370b160421085ba73b943b940b973a890b7b0978475)) = box30597_5_gram31_run32 := by decide +kernel

private theorem box30597_5_gram31_run : box30597_5_gram29_right.bind (run row30597Orientation.signs 57 0xa78585a48574a7548453a4b2b4a2b4925471b261a261a421a6b092a05370b160421085ba73b943b940b973a890b7b0978475427521759754a354a2547154a9b2b4a2b1a270526052a9425471b861b761b261b061a751a451a251a051a421b321502140215370b16031609540534092103210) = box30597_5_gram31_run32 :=
  run_from_eq row30597Orientation.signs 32 25 0xa78585a48574a7548453a4b2b4a2b4925471b261a261a421a6b092a05370b160421085ba73b943b940b973a890b7b0978475427521759754a354a2547154a9b2b4a2b1a270526052a9425471b861b761b261b061a751a451a251a051a421b321502140215370b16031609540534092103210 box30597_5_gram31_run0_eq (box30597_5_gram31_run32_eq)

def box30597_5_gram31 : Tree 12 := .close 57 0xa78585a48574a7548453a4b2b4a2b4925471b261a261a421a6b092a05370b160421085ba73b943b940b973a890b7b0978475427521759754a354a2547154a9b2b4a2b1a270526052a9425471b861b761b261b061a751a451a251a051a421b321502140215370b16031609540534092103210
private theorem box30597_5_gram31_checked : box30597_5_gram31.checkToFrom row30597Orientation.signs (fun _ => false) box30597_5_gram29_right = true :=
  Tree.checkToFrom_close_eq box30597_5_gram31_run (by decide +kernel)

def box30597_5_gram29 : Tree 12 := .split 174 0x85ba73b963b943b995b792b791b790b7b597b097b4759754925471549054b093a4b2b1a2b5727152615270525471b861b761b361b16081603160954095b7b597b19795b6b57642758175217596749764975496547154b09360525471b3616321502140213270b170b7603160954090b764754275217597647154b093b1a2b0a2715261527052605296715471b761b361a051405195416321502140216370327031609140321090b7647542752175917497647154b093b1a2b0a2715261527052605296715471b761b361a0514051904163215021402163703270316091403210647542752175907595749274917497647154b1a2715261527052605254714051954150214021637064754275217596747154715270526052547150216350532032104076647521757154715260525471502132702175715471527052547121757154b062715254215021217571545471217661757154645254717152 1 10 (167648147272734) box30597_5_gram30 box30597_5_gram31
private theorem box30597_5_gram29_checked : box30597_5_gram29.checkToFrom row30597Orientation.signs (fun _ => false) box30597_5_gram28_left = true :=
  Tree.checkToFrom_split_eq box30597_5_gram29_run box30597_5_gram29_left_eq box30597_5_gram29_right_eq box30597_5_gram30_checked box30597_5_gram31_checked

private def box30597_5_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_5_gram28_right.bind (run row30597Orientation.signs 1 0x3210))).map Grid.toRows)
private def box30597_5_gram32_run0 : Option (Grid 12) := box30597_5_gram32_run0Rows.map Grid.ofRows
private theorem box30597_5_gram32_run0_eq : (box30597_5_gram28_right.bind (run row30597Orientation.signs 1 0x3210)) = box30597_5_gram32_run0 := by decide +kernel

private theorem box30597_5_gram32_run : box30597_5_gram28_right.bind (run row30597Orientation.signs 1 0x3210) = box30597_5_gram32_run0 :=
  box30597_5_gram32_run0_eq

private def box30597_5_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_5_gram32_run0 0 0 1 10 (167648147272734) false).map Grid.toRows)
private def box30597_5_gram32_left : Option (Grid 12) := box30597_5_gram32_leftRows.map Grid.ofRows
private theorem box30597_5_gram32_left_eq : splitChild? row30597Orientation.signs box30597_5_gram32_run0 0 0 1 10 (167648147272734) false = box30597_5_gram32_left := by decide +kernel

private def box30597_5_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_5_gram32_run0 0 0 1 10 (167648147272734) true).map Grid.toRows)
private def box30597_5_gram32_right : Option (Grid 12) := box30597_5_gram32_rightRows.map Grid.ofRows
private theorem box30597_5_gram32_right_eq : splitChild? row30597Orientation.signs box30597_5_gram32_run0 0 0 1 10 (167648147272734) true = box30597_5_gram32_right := by decide +kernel

private theorem box30597_5_gram33_run : box30597_5_gram32_left.bind (run row30597Orientation.signs 0 0x0) = box30597_5_gram32_left :=
  run_from_zero row30597Orientation.signs 0 box30597_5_gram32_left

private def box30597_5_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_5_gram32_left 0 0 1 2 (145730302608768) false).map Grid.toRows)
private def box30597_5_gram33_left : Option (Grid 12) := box30597_5_gram33_leftRows.map Grid.ofRows
private theorem box30597_5_gram33_left_eq : splitChild? row30597Orientation.signs box30597_5_gram32_left 0 0 1 2 (145730302608768) false = box30597_5_gram33_left := by decide +kernel

private def box30597_5_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_5_gram32_left 0 0 1 2 (145730302608768) true).map Grid.toRows)
private def box30597_5_gram33_right : Option (Grid 12) := box30597_5_gram33_rightRows.map Grid.ofRows
private theorem box30597_5_gram33_right_eq : splitChild? row30597Orientation.signs box30597_5_gram32_left 0 0 1 2 (145730302608768) true = box30597_5_gram33_right := by decide +kernel

private def box30597_5_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_5_gram33_left.bind (run row30597Orientation.signs 4 0x64525471b0627152))).map Grid.toRows)
private def box30597_5_gram34_run0 : Option (Grid 12) := box30597_5_gram34_run0Rows.map Grid.ofRows
private theorem box30597_5_gram34_run0_eq : (box30597_5_gram33_left.bind (run row30597Orientation.signs 4 0x64525471b0627152)) = box30597_5_gram34_run0 := by decide +kernel

private theorem box30597_5_gram34_run : box30597_5_gram33_left.bind (run row30597Orientation.signs 4 0x64525471b0627152) = box30597_5_gram34_run0 :=
  box30597_5_gram34_run0_eq

private def box30597_5_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_5_gram34_run0 0 0 1 10 (148469971619046) false).map Grid.toRows)
private def box30597_5_gram34_left : Option (Grid 12) := box30597_5_gram34_leftRows.map Grid.ofRows
private theorem box30597_5_gram34_left_eq : splitChild? row30597Orientation.signs box30597_5_gram34_run0 0 0 1 10 (148469971619046) false = box30597_5_gram34_left := by decide +kernel

private def box30597_5_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_5_gram34_run0 0 0 1 10 (148469971619046) true).map Grid.toRows)
private def box30597_5_gram34_right : Option (Grid 12) := box30597_5_gram34_rightRows.map Grid.ofRows
private theorem box30597_5_gram34_right_eq : splitChild? row30597Orientation.signs box30597_5_gram34_run0 0 0 1 10 (148469971619046) true = box30597_5_gram34_right := by decide +kernel

private theorem box30597_5_gram35_run : box30597_5_gram34_left.bind (run row30597Orientation.signs 0 0x0) = box30597_5_gram34_left :=
  run_from_zero row30597Orientation.signs 0 box30597_5_gram34_left

private def box30597_5_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_5_gram34_left 0 0 1 2 (129594356176555) false).map Grid.toRows)
private def box30597_5_gram35_left : Option (Grid 12) := box30597_5_gram35_leftRows.map Grid.ofRows
private theorem box30597_5_gram35_left_eq : splitChild? row30597Orientation.signs box30597_5_gram34_left 0 0 1 2 (129594356176555) false = box30597_5_gram35_left := by decide +kernel

private def box30597_5_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_5_gram34_left 0 0 1 2 (129594356176555) true).map Grid.toRows)
private def box30597_5_gram35_right : Option (Grid 12) := box30597_5_gram35_rightRows.map Grid.ofRows
private theorem box30597_5_gram35_right_eq : splitChild? row30597Orientation.signs box30597_5_gram34_left 0 0 1 2 (129594356176555) true = box30597_5_gram35_right := by decide +kernel

private def box30597_5_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_5_gram35_left.bind (run row30597Orientation.signs 27 0xb093b061b370b760b160b093904173a891b79764b321a3213120407664755471b761b061a7513270b1a27152615270526052a2515021))).map Grid.toRows)
private def box30597_5_gram36_run0 : Option (Grid 12) := box30597_5_gram36_run0Rows.map Grid.ofRows
private theorem box30597_5_gram36_run0_eq : (box30597_5_gram35_left.bind (run row30597Orientation.signs 27 0xb093b061b370b760b160b093904173a891b79764b321a3213120407664755471b761b061a7513270b1a27152615270526052a2515021)) = box30597_5_gram36_run0 := by decide +kernel

private theorem box30597_5_gram36_run : box30597_5_gram35_left.bind (run row30597Orientation.signs 27 0xb093b061b370b760b160b093904173a891b79764b321a3213120407664755471b761b061a7513270b1a27152615270526052a2515021) = box30597_5_gram36_run0 :=
  box30597_5_gram36_run0_eq

def box30597_5_gram36 : Tree 12 := .close 27 0xb093b061b370b760b160b093904173a891b79764b321a3213120407664755471b761b061a7513270b1a27152615270526052a2515021
private theorem box30597_5_gram36_checked : box30597_5_gram36.checkToFrom row30597Orientation.signs (fun _ => false) box30597_5_gram35_left = true :=
  Tree.checkToFrom_close_eq box30597_5_gram36_run (by decide +kernel)

private def box30597_5_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_5_gram35_right.bind (run row30597Orientation.signs 32 0xa0b6b093b370b76073a8b0939041b321a370317073a891b79764a3213120647554714071b761b061a75132704075b1a27152615270526052a251a051a62150213210))).map Grid.toRows)
private def box30597_5_gram37_run0 : Option (Grid 12) := box30597_5_gram37_run0Rows.map Grid.ofRows
private theorem box30597_5_gram37_run0_eq : (box30597_5_gram35_right.bind (run row30597Orientation.signs 32 0xa0b6b093b370b76073a8b0939041b321a370317073a891b79764a3213120647554714071b761b061a75132704075b1a27152615270526052a251a051a62150213210)) = box30597_5_gram37_run0 := by decide +kernel

private def box30597_5_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_5_gram37_run0.bind (run row30597Orientation.signs 1 0xa0b6))).map Grid.toRows)
private def box30597_5_gram37_run32 : Option (Grid 12) := box30597_5_gram37_run32Rows.map Grid.ofRows
private theorem box30597_5_gram37_run32_eq : (box30597_5_gram37_run0.bind (run row30597Orientation.signs 1 0xa0b6)) = box30597_5_gram37_run32 := by decide +kernel

private theorem box30597_5_gram37_run : box30597_5_gram35_right.bind (run row30597Orientation.signs 33 0xa0b6b093b370b76073a8b0939041b321a370317073a891b79764a3213120647554714071b761b061a75132704075b1a27152615270526052a251a051a62150213210) = box30597_5_gram37_run32 :=
  run_from_eq row30597Orientation.signs 32 1 0xa0b6b093b370b76073a8b0939041b321a370317073a891b79764a3213120647554714071b761b061a75132704075b1a27152615270526052a251a051a62150213210 box30597_5_gram37_run0_eq (box30597_5_gram37_run32_eq)

def box30597_5_gram37 : Tree 12 := .close 33 0xa0b6b093b370b76073a8b0939041b321a370317073a891b79764a3213120647554714071b761b061a75132704075b1a27152615270526052a251a051a62150213210
private theorem box30597_5_gram37_checked : box30597_5_gram37.checkToFrom row30597Orientation.signs (fun _ => false) box30597_5_gram35_right = true :=
  Tree.checkToFrom_close_eq box30597_5_gram37_run (by decide +kernel)

def box30597_5_gram35 : Tree 12 := .split 0 0x0 1 2 (129594356176555) box30597_5_gram36 box30597_5_gram37
private theorem box30597_5_gram35_checked : box30597_5_gram35.checkToFrom row30597Orientation.signs (fun _ => false) box30597_5_gram34_left = true :=
  Tree.checkToFrom_split_eq box30597_5_gram35_run box30597_5_gram35_left_eq box30597_5_gram35_right_eq box30597_5_gram36_checked box30597_5_gram37_checked

private theorem box30597_5_gram38_run : box30597_5_gram34_right.bind (run row30597Orientation.signs 0 0x0) = box30597_5_gram34_right :=
  run_from_zero row30597Orientation.signs 0 box30597_5_gram34_right

private def box30597_5_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_5_gram34_right 0 0 1 2 (129594356176555) false).map Grid.toRows)
private def box30597_5_gram38_left : Option (Grid 12) := box30597_5_gram38_leftRows.map Grid.ofRows
private theorem box30597_5_gram38_left_eq : splitChild? row30597Orientation.signs box30597_5_gram34_right 0 0 1 2 (129594356176555) false = box30597_5_gram38_left := by decide +kernel

private def box30597_5_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_5_gram34_right 0 0 1 2 (129594356176555) true).map Grid.toRows)
private def box30597_5_gram38_right : Option (Grid 12) := box30597_5_gram38_rightRows.map Grid.ofRows
private theorem box30597_5_gram38_right_eq : splitChild? row30597Orientation.signs box30597_5_gram34_right 0 0 1 2 (129594356176555) true = box30597_5_gram38_right := by decide +kernel

private def box30597_5_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_5_gram38_left.bind (run row30597Orientation.signs 30 0xb093b061b370b16073a890b7b0939041a37073a891b79764b321a3203120407664755471b761b061a7513270b1a27152615270526052a251a0515021))).map Grid.toRows)
private def box30597_5_gram39_run0 : Option (Grid 12) := box30597_5_gram39_run0Rows.map Grid.ofRows
private theorem box30597_5_gram39_run0_eq : (box30597_5_gram38_left.bind (run row30597Orientation.signs 30 0xb093b061b370b16073a890b7b0939041a37073a891b79764b321a3203120407664755471b761b061a7513270b1a27152615270526052a251a0515021)) = box30597_5_gram39_run0 := by decide +kernel

private theorem box30597_5_gram39_run : box30597_5_gram38_left.bind (run row30597Orientation.signs 30 0xb093b061b370b16073a890b7b0939041a37073a891b79764b321a3203120407664755471b761b061a7513270b1a27152615270526052a251a0515021) = box30597_5_gram39_run0 :=
  box30597_5_gram39_run0_eq

def box30597_5_gram39 : Tree 12 := .close 30 0xb093b061b370b16073a890b7b0939041a37073a891b79764b321a3203120407664755471b761b061a7513270b1a27152615270526052a251a0515021
private theorem box30597_5_gram39_checked : box30597_5_gram39.checkToFrom row30597Orientation.signs (fun _ => false) box30597_5_gram38_left = true :=
  Tree.checkToFrom_close_eq box30597_5_gram39_run (by decide +kernel)

private def box30597_5_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_5_gram38_right.bind (run row30597Orientation.signs 32 0xb760b73073a8b093b370a37073a890b7b0939041a37073a891b79764b321a3213120407664755471b761b061a7513270b1a27152615270526052a251a05150213210))).map Grid.toRows)
private def box30597_5_gram40_run0 : Option (Grid 12) := box30597_5_gram40_run0Rows.map Grid.ofRows
private theorem box30597_5_gram40_run0_eq : (box30597_5_gram38_right.bind (run row30597Orientation.signs 32 0xb760b73073a8b093b370a37073a890b7b0939041a37073a891b79764b321a3213120407664755471b761b061a7513270b1a27152615270526052a251a05150213210)) = box30597_5_gram40_run0 := by decide +kernel

private def box30597_5_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_5_gram40_run0.bind (run row30597Orientation.signs 1 0xb760))).map Grid.toRows)
private def box30597_5_gram40_run32 : Option (Grid 12) := box30597_5_gram40_run32Rows.map Grid.ofRows
private theorem box30597_5_gram40_run32_eq : (box30597_5_gram40_run0.bind (run row30597Orientation.signs 1 0xb760)) = box30597_5_gram40_run32 := by decide +kernel

private theorem box30597_5_gram40_run : box30597_5_gram38_right.bind (run row30597Orientation.signs 33 0xb760b73073a8b093b370a37073a890b7b0939041a37073a891b79764b321a3213120407664755471b761b061a7513270b1a27152615270526052a251a05150213210) = box30597_5_gram40_run32 :=
  run_from_eq row30597Orientation.signs 32 1 0xb760b73073a8b093b370a37073a890b7b0939041a37073a891b79764b321a3213120407664755471b761b061a7513270b1a27152615270526052a251a05150213210 box30597_5_gram40_run0_eq (box30597_5_gram40_run32_eq)

def box30597_5_gram40 : Tree 12 := .close 33 0xb760b73073a8b093b370a37073a890b7b0939041a37073a891b79764b321a3213120407664755471b761b061a7513270b1a27152615270526052a251a05150213210
private theorem box30597_5_gram40_checked : box30597_5_gram40.checkToFrom row30597Orientation.signs (fun _ => false) box30597_5_gram38_right = true :=
  Tree.checkToFrom_close_eq box30597_5_gram40_run (by decide +kernel)

def box30597_5_gram38 : Tree 12 := .split 0 0x0 1 2 (129594356176555) box30597_5_gram39 box30597_5_gram40
private theorem box30597_5_gram38_checked : box30597_5_gram38.checkToFrom row30597Orientation.signs (fun _ => false) box30597_5_gram34_right = true :=
  Tree.checkToFrom_split_eq box30597_5_gram38_run box30597_5_gram38_left_eq box30597_5_gram38_right_eq box30597_5_gram39_checked box30597_5_gram40_checked

def box30597_5_gram34 : Tree 12 := .split 4 0x64525471b0627152 1 10 (148469971619046) box30597_5_gram35 box30597_5_gram38
private theorem box30597_5_gram34_checked : box30597_5_gram34.checkToFrom row30597Orientation.signs (fun _ => false) box30597_5_gram33_left = true :=
  Tree.checkToFrom_split_eq box30597_5_gram34_run box30597_5_gram34_left_eq box30597_5_gram34_right_eq box30597_5_gram35_checked box30597_5_gram38_checked

private def box30597_5_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_5_gram33_right.bind (run row30597Orientation.signs 3 0xb06271523120))).map Grid.toRows)
private def box30597_5_gram41_run0 : Option (Grid 12) := box30597_5_gram41_run0Rows.map Grid.ofRows
private theorem box30597_5_gram41_run0_eq : (box30597_5_gram33_right.bind (run row30597Orientation.signs 3 0xb06271523120)) = box30597_5_gram41_run0 := by decide +kernel

private theorem box30597_5_gram41_run : box30597_5_gram33_right.bind (run row30597Orientation.signs 3 0xb06271523120) = box30597_5_gram41_run0 :=
  box30597_5_gram41_run0_eq

private def box30597_5_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_5_gram41_run0 0 0 1 10 (148469971619046) false).map Grid.toRows)
private def box30597_5_gram41_left : Option (Grid 12) := box30597_5_gram41_leftRows.map Grid.ofRows
private theorem box30597_5_gram41_left_eq : splitChild? row30597Orientation.signs box30597_5_gram41_run0 0 0 1 10 (148469971619046) false = box30597_5_gram41_left := by decide +kernel

private def box30597_5_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_5_gram41_run0 0 0 1 10 (148469971619046) true).map Grid.toRows)
private def box30597_5_gram41_right : Option (Grid 12) := box30597_5_gram41_rightRows.map Grid.ofRows
private theorem box30597_5_gram41_right_eq : splitChild? row30597Orientation.signs box30597_5_gram41_run0 0 0 1 10 (148469971619046) true = box30597_5_gram41_right := by decide +kernel

private theorem box30597_5_gram42_run : box30597_5_gram41_left.bind (run row30597Orientation.signs 0 0x0) = box30597_5_gram41_left :=
  run_from_zero row30597Orientation.signs 0 box30597_5_gram41_left

private def box30597_5_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_5_gram41_left 0 0 1 2 (161866249040981) false).map Grid.toRows)
private def box30597_5_gram42_left : Option (Grid 12) := box30597_5_gram42_leftRows.map Grid.ofRows
private theorem box30597_5_gram42_left_eq : splitChild? row30597Orientation.signs box30597_5_gram41_left 0 0 1 2 (161866249040981) false = box30597_5_gram42_left := by decide +kernel

private def box30597_5_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_5_gram41_left 0 0 1 2 (161866249040981) true).map Grid.toRows)
private def box30597_5_gram42_right : Option (Grid 12) := box30597_5_gram42_rightRows.map Grid.ofRows
private theorem box30597_5_gram42_right_eq : splitChild? row30597Orientation.signs box30597_5_gram41_left 0 0 1 2 (161866249040981) true = box30597_5_gram42_right := by decide +kernel

private def box30597_5_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_5_gram42_left.bind (run row30597Orientation.signs 32 0xa0b6b083b371317073a8a675a370a7857354537085ba7354b871537081a780a7817580757354a061537085a7b5765471b761a751a6515310b1a27152615270526052a251a0515021))).map Grid.toRows)
private def box30597_5_gram43_run0 : Option (Grid 12) := box30597_5_gram43_run0Rows.map Grid.ofRows
private theorem box30597_5_gram43_run0_eq : (box30597_5_gram42_left.bind (run row30597Orientation.signs 32 0xa0b6b083b371317073a8a675a370a7857354537085ba7354b871537081a780a7817580757354a061537085a7b5765471b761a751a6515310b1a27152615270526052a251a0515021)) = box30597_5_gram43_run0 := by decide +kernel

private def box30597_5_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_5_gram43_run0.bind (run row30597Orientation.signs 4 0xa0b6b083b3713170))).map Grid.toRows)
private def box30597_5_gram43_run32 : Option (Grid 12) := box30597_5_gram43_run32Rows.map Grid.ofRows
private theorem box30597_5_gram43_run32_eq : (box30597_5_gram43_run0.bind (run row30597Orientation.signs 4 0xa0b6b083b3713170)) = box30597_5_gram43_run32 := by decide +kernel

private theorem box30597_5_gram43_run : box30597_5_gram42_left.bind (run row30597Orientation.signs 36 0xa0b6b083b371317073a8a675a370a7857354537085ba7354b871537081a780a7817580757354a061537085a7b5765471b761a751a6515310b1a27152615270526052a251a0515021) = box30597_5_gram43_run32 :=
  run_from_eq row30597Orientation.signs 32 4 0xa0b6b083b371317073a8a675a370a7857354537085ba7354b871537081a780a7817580757354a061537085a7b5765471b761a751a6515310b1a27152615270526052a251a0515021 box30597_5_gram43_run0_eq (box30597_5_gram43_run32_eq)

def box30597_5_gram43 : Tree 12 := .close 36 0xa0b6b083b371317073a8a675a370a7857354537085ba7354b871537081a780a7817580757354a061537085a7b5765471b761a751a6515310b1a27152615270526052a251a0515021
private theorem box30597_5_gram43_checked : box30597_5_gram43.checkToFrom row30597Orientation.signs (fun _ => false) box30597_5_gram42_left = true :=
  Tree.checkToFrom_close_eq box30597_5_gram43_run (by decide +kernel)

private def box30597_5_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_5_gram42_right.bind (run row30597Orientation.signs 8 0xa18781a5857181a7817585a7a7517152))).map Grid.toRows)
private def box30597_5_gram44_run0 : Option (Grid 12) := box30597_5_gram44_run0Rows.map Grid.ofRows
private theorem box30597_5_gram44_run0_eq : (box30597_5_gram42_right.bind (run row30597Orientation.signs 8 0xa18781a5857181a7817585a7a7517152)) = box30597_5_gram44_run0 := by decide +kernel

private theorem box30597_5_gram44_run : box30597_5_gram42_right.bind (run row30597Orientation.signs 8 0xa18781a5857181a7817585a7a7517152) = box30597_5_gram44_run0 :=
  box30597_5_gram44_run0_eq

def box30597_5_gram44 : Tree 12 := .close 8 0xa18781a5857181a7817585a7a7517152
private theorem box30597_5_gram44_checked : box30597_5_gram44.checkToFrom row30597Orientation.signs (fun _ => false) box30597_5_gram42_right = true :=
  Tree.checkToFrom_close_eq box30597_5_gram44_run (by decide +kernel)

def box30597_5_gram42 : Tree 12 := .split 0 0x0 1 2 (161866249040981) box30597_5_gram43 box30597_5_gram44
private theorem box30597_5_gram42_checked : box30597_5_gram42.checkToFrom row30597Orientation.signs (fun _ => false) box30597_5_gram41_left = true :=
  Tree.checkToFrom_split_eq box30597_5_gram42_run box30597_5_gram42_left_eq box30597_5_gram42_right_eq box30597_5_gram43_checked box30597_5_gram44_checked

private def box30597_5_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_5_gram41_right.bind (run row30597Orientation.signs 3 0x85a781a5a751))).map Grid.toRows)
private def box30597_5_gram45_run0 : Option (Grid 12) := box30597_5_gram45_run0Rows.map Grid.ofRows
private theorem box30597_5_gram45_run0_eq : (box30597_5_gram41_right.bind (run row30597Orientation.signs 3 0x85a781a5a751)) = box30597_5_gram45_run0 := by decide +kernel

private theorem box30597_5_gram45_run : box30597_5_gram41_right.bind (run row30597Orientation.signs 3 0x85a781a5a751) = box30597_5_gram45_run0 :=
  box30597_5_gram45_run0_eq

private def box30597_5_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_5_gram45_run0 0 0 1 2 (161866249040981) false).map Grid.toRows)
private def box30597_5_gram45_left : Option (Grid 12) := box30597_5_gram45_leftRows.map Grid.ofRows
private theorem box30597_5_gram45_left_eq : splitChild? row30597Orientation.signs box30597_5_gram45_run0 0 0 1 2 (161866249040981) false = box30597_5_gram45_left := by decide +kernel

private def box30597_5_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_5_gram45_run0 0 0 1 2 (161866249040981) true).map Grid.toRows)
private def box30597_5_gram45_right : Option (Grid 12) := box30597_5_gram45_rightRows.map Grid.ofRows
private theorem box30597_5_gram45_right_eq : splitChild? row30597Orientation.signs box30597_5_gram45_run0 0 0 1 2 (161866249040981) true = box30597_5_gram45_right := by decide +kernel

private def box30597_5_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_5_gram45_left.bind (run row30597Orientation.signs 11 0xa18781a5857181a781a6817585a7a675a75171526152))).map Grid.toRows)
private def box30597_5_gram46_run0 : Option (Grid 12) := box30597_5_gram46_run0Rows.map Grid.ofRows
private theorem box30597_5_gram46_run0_eq : (box30597_5_gram45_left.bind (run row30597Orientation.signs 11 0xa18781a5857181a781a6817585a7a675a75171526152)) = box30597_5_gram46_run0 := by decide +kernel

private theorem box30597_5_gram46_run : box30597_5_gram45_left.bind (run row30597Orientation.signs 11 0xa18781a5857181a781a6817585a7a675a75171526152) = box30597_5_gram46_run0 :=
  box30597_5_gram46_run0_eq

def box30597_5_gram46 : Tree 12 := .close 11 0xa18781a5857181a781a6817585a7a675a75171526152
private theorem box30597_5_gram46_checked : box30597_5_gram46.checkToFrom row30597Orientation.signs (fun _ => false) box30597_5_gram45_left = true :=
  Tree.checkToFrom_close_eq box30597_5_gram46_run (by decide +kernel)

private def box30597_5_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_5_gram45_right.bind (run row30597Orientation.signs 8 0xa18781a681a5a6758571a75181757152))).map Grid.toRows)
private def box30597_5_gram47_run0 : Option (Grid 12) := box30597_5_gram47_run0Rows.map Grid.ofRows
private theorem box30597_5_gram47_run0_eq : (box30597_5_gram45_right.bind (run row30597Orientation.signs 8 0xa18781a681a5a6758571a75181757152)) = box30597_5_gram47_run0 := by decide +kernel

private theorem box30597_5_gram47_run : box30597_5_gram45_right.bind (run row30597Orientation.signs 8 0xa18781a681a5a6758571a75181757152) = box30597_5_gram47_run0 :=
  box30597_5_gram47_run0_eq

def box30597_5_gram47 : Tree 12 := .close 8 0xa18781a681a5a6758571a75181757152
private theorem box30597_5_gram47_checked : box30597_5_gram47.checkToFrom row30597Orientation.signs (fun _ => false) box30597_5_gram45_right = true :=
  Tree.checkToFrom_close_eq box30597_5_gram47_run (by decide +kernel)

def box30597_5_gram45 : Tree 12 := .split 3 0x85a781a5a751 1 2 (161866249040981) box30597_5_gram46 box30597_5_gram47
private theorem box30597_5_gram45_checked : box30597_5_gram45.checkToFrom row30597Orientation.signs (fun _ => false) box30597_5_gram41_right = true :=
  Tree.checkToFrom_split_eq box30597_5_gram45_run box30597_5_gram45_left_eq box30597_5_gram45_right_eq box30597_5_gram46_checked box30597_5_gram47_checked

def box30597_5_gram41 : Tree 12 := .split 3 0xb06271523120 1 10 (148469971619046) box30597_5_gram42 box30597_5_gram45
private theorem box30597_5_gram41_checked : box30597_5_gram41.checkToFrom row30597Orientation.signs (fun _ => false) box30597_5_gram33_right = true :=
  Tree.checkToFrom_split_eq box30597_5_gram41_run box30597_5_gram41_left_eq box30597_5_gram41_right_eq box30597_5_gram42_checked box30597_5_gram45_checked

def box30597_5_gram33 : Tree 12 := .split 0 0x0 1 2 (145730302608768) box30597_5_gram34 box30597_5_gram41
private theorem box30597_5_gram33_checked : box30597_5_gram33.checkToFrom row30597Orientation.signs (fun _ => false) box30597_5_gram32_left = true :=
  Tree.checkToFrom_split_eq box30597_5_gram33_run box30597_5_gram33_left_eq box30597_5_gram33_right_eq box30597_5_gram34_checked box30597_5_gram41_checked

private theorem box30597_5_gram48_run : box30597_5_gram32_right.bind (run row30597Orientation.signs 0 0x0) = box30597_5_gram32_right :=
  run_from_zero row30597Orientation.signs 0 box30597_5_gram32_right

private def box30597_5_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_5_gram32_right 0 0 1 2 (145730302608768) false).map Grid.toRows)
private def box30597_5_gram48_left : Option (Grid 12) := box30597_5_gram48_leftRows.map Grid.ofRows
private theorem box30597_5_gram48_left_eq : splitChild? row30597Orientation.signs box30597_5_gram32_right 0 0 1 2 (145730302608768) false = box30597_5_gram48_left := by decide +kernel

private def box30597_5_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_5_gram32_right 0 0 1 2 (145730302608768) true).map Grid.toRows)
private def box30597_5_gram48_right : Option (Grid 12) := box30597_5_gram48_rightRows.map Grid.ofRows
private theorem box30597_5_gram48_right_eq : splitChild? row30597Orientation.signs box30597_5_gram32_right 0 0 1 2 (145730302608768) true = box30597_5_gram48_right := by decide +kernel

private def box30597_5_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_5_gram48_left.bind (run row30597Orientation.signs 4 0x5471b06271526152))).map Grid.toRows)
private def box30597_5_gram49_run0 : Option (Grid 12) := box30597_5_gram49_run0Rows.map Grid.ofRows
private theorem box30597_5_gram49_run0_eq : (box30597_5_gram48_left.bind (run row30597Orientation.signs 4 0x5471b06271526152)) = box30597_5_gram49_run0 := by decide +kernel

private theorem box30597_5_gram49_run : box30597_5_gram48_left.bind (run row30597Orientation.signs 4 0x5471b06271526152) = box30597_5_gram49_run0 :=
  box30597_5_gram49_run0_eq

private def box30597_5_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_5_gram49_run0 0 0 1 10 (186826322926422) false).map Grid.toRows)
private def box30597_5_gram49_left : Option (Grid 12) := box30597_5_gram49_leftRows.map Grid.ofRows
private theorem box30597_5_gram49_left_eq : splitChild? row30597Orientation.signs box30597_5_gram49_run0 0 0 1 10 (186826322926422) false = box30597_5_gram49_left := by decide +kernel

private def box30597_5_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_5_gram49_run0 0 0 1 10 (186826322926422) true).map Grid.toRows)
private def box30597_5_gram49_right : Option (Grid 12) := box30597_5_gram49_rightRows.map Grid.ofRows
private theorem box30597_5_gram49_right_eq : splitChild? row30597Orientation.signs box30597_5_gram49_run0 0 0 1 10 (186826322926422) true = box30597_5_gram49_right := by decide +kernel

private theorem box30597_5_gram50_run : box30597_5_gram49_left.bind (run row30597Orientation.signs 0 0x0) = box30597_5_gram49_left :=
  run_from_zero row30597Orientation.signs 0 box30597_5_gram49_left

private def box30597_5_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_5_gram49_left 0 0 1 2 (129594356176555) false).map Grid.toRows)
private def box30597_5_gram50_left : Option (Grid 12) := box30597_5_gram50_leftRows.map Grid.ofRows
private theorem box30597_5_gram50_left_eq : splitChild? row30597Orientation.signs box30597_5_gram49_left 0 0 1 2 (129594356176555) false = box30597_5_gram50_left := by decide +kernel

private def box30597_5_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_5_gram49_left 0 0 1 2 (129594356176555) true).map Grid.toRows)
private def box30597_5_gram50_right : Option (Grid 12) := box30597_5_gram50_rightRows.map Grid.ofRows
private theorem box30597_5_gram50_right_eq : splitChild? row30597Orientation.signs box30597_5_gram49_left 0 0 1 2 (129594356176555) true = box30597_5_gram50_right := by decide +kernel

private def box30597_5_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_5_gram50_left.bind (run row30597Orientation.signs 32 0xb760b73073a8b093b061b370a370b16073a890b7b0939041b370a37073a891b79764b321a3203120407664755471b761b061a75132706410b1a271526152705260524052a251a0515021))).map Grid.toRows)
private def box30597_5_gram51_run0 : Option (Grid 12) := box30597_5_gram51_run0Rows.map Grid.ofRows
private theorem box30597_5_gram51_run0_eq : (box30597_5_gram50_left.bind (run row30597Orientation.signs 32 0xb760b73073a8b093b061b370a370b16073a890b7b0939041b370a37073a891b79764b321a3203120407664755471b761b061a75132706410b1a271526152705260524052a251a0515021)) = box30597_5_gram51_run0 := by decide +kernel

private def box30597_5_gram51_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_5_gram51_run0.bind (run row30597Orientation.signs 5 0xb760b73073a8b093b061))).map Grid.toRows)
private def box30597_5_gram51_run32 : Option (Grid 12) := box30597_5_gram51_run32Rows.map Grid.ofRows
private theorem box30597_5_gram51_run32_eq : (box30597_5_gram51_run0.bind (run row30597Orientation.signs 5 0xb760b73073a8b093b061)) = box30597_5_gram51_run32 := by decide +kernel

private theorem box30597_5_gram51_run : box30597_5_gram50_left.bind (run row30597Orientation.signs 37 0xb760b73073a8b093b061b370a370b16073a890b7b0939041b370a37073a891b79764b321a3203120407664755471b761b061a75132706410b1a271526152705260524052a251a0515021) = box30597_5_gram51_run32 :=
  run_from_eq row30597Orientation.signs 32 5 0xb760b73073a8b093b061b370a370b16073a890b7b0939041b370a37073a891b79764b321a3203120407664755471b761b061a75132706410b1a271526152705260524052a251a0515021 box30597_5_gram51_run0_eq (box30597_5_gram51_run32_eq)

def box30597_5_gram51 : Tree 12 := .close 37 0xb760b73073a8b093b061b370a370b16073a890b7b0939041b370a37073a891b79764b321a3203120407664755471b761b061a75132706410b1a271526152705260524052a251a0515021
private theorem box30597_5_gram51_checked : box30597_5_gram51.checkToFrom row30597Orientation.signs (fun _ => false) box30597_5_gram50_left = true :=
  Tree.checkToFrom_close_eq box30597_5_gram51_run (by decide +kernel)

private def box30597_5_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_5_gram50_right.bind (run row30597Orientation.signs 32 0x806363b186718061b3706370b160312032b773858175b083b86180616351b370537073a885a781a781a5a785a37085ba7354b861b32153708160312080a7b57673545471b761b061a751537032705310b1a2b0a27152615270526052a251a05150213120))).map Grid.toRows)
private def box30597_5_gram52_run0 : Option (Grid 12) := box30597_5_gram52_run0Rows.map Grid.ofRows
private theorem box30597_5_gram52_run0_eq : (box30597_5_gram50_right.bind (run row30597Orientation.signs 32 0x806363b186718061b3706370b160312032b773858175b083b86180616351b370537073a885a781a781a5a785a37085ba7354b861b32153708160312080a7b57673545471b761b061a751537032705310b1a2b0a27152615270526052a251a05150213120)) = box30597_5_gram52_run0 := by decide +kernel

private def box30597_5_gram52_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_5_gram52_run0.bind (run row30597Orientation.signs 18 0x806363b186718061b3706370b160312032b773858175b083b86180616351b370537073a8))).map Grid.toRows)
private def box30597_5_gram52_run32 : Option (Grid 12) := box30597_5_gram52_run32Rows.map Grid.ofRows
private theorem box30597_5_gram52_run32_eq : (box30597_5_gram52_run0.bind (run row30597Orientation.signs 18 0x806363b186718061b3706370b160312032b773858175b083b86180616351b370537073a8)) = box30597_5_gram52_run32 := by decide +kernel

private theorem box30597_5_gram52_run : box30597_5_gram50_right.bind (run row30597Orientation.signs 50 0x806363b186718061b3706370b160312032b773858175b083b86180616351b370537073a885a781a781a5a785a37085ba7354b861b32153708160312080a7b57673545471b761b061a751537032705310b1a2b0a27152615270526052a251a05150213120) = box30597_5_gram52_run32 :=
  run_from_eq row30597Orientation.signs 32 18 0x806363b186718061b3706370b160312032b773858175b083b86180616351b370537073a885a781a781a5a785a37085ba7354b861b32153708160312080a7b57673545471b761b061a751537032705310b1a2b0a27152615270526052a251a05150213120 box30597_5_gram52_run0_eq (box30597_5_gram52_run32_eq)

def box30597_5_gram52 : Tree 12 := .close 50 0x806363b186718061b3706370b160312032b773858175b083b86180616351b370537073a885a781a781a5a785a37085ba7354b861b32153708160312080a7b57673545471b761b061a751537032705310b1a2b0a27152615270526052a251a05150213120
private theorem box30597_5_gram52_checked : box30597_5_gram52.checkToFrom row30597Orientation.signs (fun _ => false) box30597_5_gram50_right = true :=
  Tree.checkToFrom_close_eq box30597_5_gram52_run (by decide +kernel)

def box30597_5_gram50 : Tree 12 := .split 0 0x0 1 2 (129594356176555) box30597_5_gram51 box30597_5_gram52
private theorem box30597_5_gram50_checked : box30597_5_gram50.checkToFrom row30597Orientation.signs (fun _ => false) box30597_5_gram49_left = true :=
  Tree.checkToFrom_split_eq box30597_5_gram50_run box30597_5_gram50_left_eq box30597_5_gram50_right_eq box30597_5_gram51_checked box30597_5_gram52_checked

private def box30597_5_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_5_gram49_right.bind (run row30597Orientation.signs 3 0xb576b761b1a2))).map Grid.toRows)
private def box30597_5_gram53_run0 : Option (Grid 12) := box30597_5_gram53_run0Rows.map Grid.ofRows
private theorem box30597_5_gram53_run0_eq : (box30597_5_gram49_right.bind (run row30597Orientation.signs 3 0xb576b761b1a2)) = box30597_5_gram53_run0 := by decide +kernel

private theorem box30597_5_gram53_run : box30597_5_gram49_right.bind (run row30597Orientation.signs 3 0xb576b761b1a2) = box30597_5_gram53_run0 :=
  box30597_5_gram53_run0_eq

private def box30597_5_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_5_gram53_run0 0 0 1 2 (129594356176555) false).map Grid.toRows)
private def box30597_5_gram53_left : Option (Grid 12) := box30597_5_gram53_leftRows.map Grid.ofRows
private theorem box30597_5_gram53_left_eq : splitChild? row30597Orientation.signs box30597_5_gram53_run0 0 0 1 2 (129594356176555) false = box30597_5_gram53_left := by decide +kernel

private def box30597_5_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_5_gram53_run0 0 0 1 2 (129594356176555) true).map Grid.toRows)
private def box30597_5_gram53_right : Option (Grid 12) := box30597_5_gram53_rightRows.map Grid.ofRows
private theorem box30597_5_gram53_right_eq : splitChild? row30597Orientation.signs box30597_5_gram53_run0 0 0 1 2 (129594356176555) true = box30597_5_gram53_right := by decide +kernel

private def box30597_5_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_5_gram53_left.bind (run row30597Orientation.signs 32 0xb07670b3b07373b0b760b73073a8b073b370a37073a8a785a37085ba73a8a785b8618160a32085ba80a7b576b861b761b061a75132708160b1a2b0a27152615270526052a251a0515021))).map Grid.toRows)
private def box30597_5_gram54_run0 : Option (Grid 12) := box30597_5_gram54_run0Rows.map Grid.ofRows
private theorem box30597_5_gram54_run0_eq : (box30597_5_gram53_left.bind (run row30597Orientation.signs 32 0xb07670b3b07373b0b760b73073a8b073b370a37073a8a785a37085ba73a8a785b8618160a32085ba80a7b576b861b761b061a75132708160b1a2b0a27152615270526052a251a0515021)) = box30597_5_gram54_run0 := by decide +kernel

private def box30597_5_gram54_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_5_gram54_run0.bind (run row30597Orientation.signs 5 0xb07670b3b07373b0b760))).map Grid.toRows)
private def box30597_5_gram54_run32 : Option (Grid 12) := box30597_5_gram54_run32Rows.map Grid.ofRows
private theorem box30597_5_gram54_run32_eq : (box30597_5_gram54_run0.bind (run row30597Orientation.signs 5 0xb07670b3b07373b0b760)) = box30597_5_gram54_run32 := by decide +kernel

private theorem box30597_5_gram54_run : box30597_5_gram53_left.bind (run row30597Orientation.signs 37 0xb07670b3b07373b0b760b73073a8b073b370a37073a8a785a37085ba73a8a785b8618160a32085ba80a7b576b861b761b061a75132708160b1a2b0a27152615270526052a251a0515021) = box30597_5_gram54_run32 :=
  run_from_eq row30597Orientation.signs 32 5 0xb07670b3b07373b0b760b73073a8b073b370a37073a8a785a37085ba73a8a785b8618160a32085ba80a7b576b861b761b061a75132708160b1a2b0a27152615270526052a251a0515021 box30597_5_gram54_run0_eq (box30597_5_gram54_run32_eq)

def box30597_5_gram54 : Tree 12 := .close 37 0xb07670b3b07373b0b760b73073a8b073b370a37073a8a785a37085ba73a8a785b8618160a32085ba80a7b576b861b761b061a75132708160b1a2b0a27152615270526052a251a0515021
private theorem box30597_5_gram54_checked : box30597_5_gram54.checkToFrom row30597Orientation.signs (fun _ => false) box30597_5_gram53_left = true :=
  Tree.checkToFrom_close_eq box30597_5_gram54_run (by decide +kernel)

private def box30597_5_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_5_gram53_right.bind (run row30597Orientation.signs 25 0xa1858175857185ba81a781a5a785b861816085ba80a7b571b861b761a7518160b175b1a27152615270526052a251a0515021))).map Grid.toRows)
private def box30597_5_gram55_run0 : Option (Grid 12) := box30597_5_gram55_run0Rows.map Grid.ofRows
private theorem box30597_5_gram55_run0_eq : (box30597_5_gram53_right.bind (run row30597Orientation.signs 25 0xa1858175857185ba81a781a5a785b861816085ba80a7b571b861b761a7518160b175b1a27152615270526052a251a0515021)) = box30597_5_gram55_run0 := by decide +kernel

private theorem box30597_5_gram55_run : box30597_5_gram53_right.bind (run row30597Orientation.signs 25 0xa1858175857185ba81a781a5a785b861816085ba80a7b571b861b761a7518160b175b1a27152615270526052a251a0515021) = box30597_5_gram55_run0 :=
  box30597_5_gram55_run0_eq

def box30597_5_gram55 : Tree 12 := .close 25 0xa1858175857185ba81a781a5a785b861816085ba80a7b571b861b761a7518160b175b1a27152615270526052a251a0515021
private theorem box30597_5_gram55_checked : box30597_5_gram55.checkToFrom row30597Orientation.signs (fun _ => false) box30597_5_gram53_right = true :=
  Tree.checkToFrom_close_eq box30597_5_gram55_run (by decide +kernel)

def box30597_5_gram53 : Tree 12 := .split 3 0xb576b761b1a2 1 2 (129594356176555) box30597_5_gram54 box30597_5_gram55
private theorem box30597_5_gram53_checked : box30597_5_gram53.checkToFrom row30597Orientation.signs (fun _ => false) box30597_5_gram49_right = true :=
  Tree.checkToFrom_split_eq box30597_5_gram53_run box30597_5_gram53_left_eq box30597_5_gram53_right_eq box30597_5_gram54_checked box30597_5_gram55_checked

def box30597_5_gram49 : Tree 12 := .split 4 0x5471b06271526152 1 10 (186826322926422) box30597_5_gram50 box30597_5_gram53
private theorem box30597_5_gram49_checked : box30597_5_gram49.checkToFrom row30597Orientation.signs (fun _ => false) box30597_5_gram48_left = true :=
  Tree.checkToFrom_split_eq box30597_5_gram49_run box30597_5_gram49_left_eq box30597_5_gram49_right_eq box30597_5_gram50_checked box30597_5_gram53_checked

private def box30597_5_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_5_gram48_right.bind (run row30597Orientation.signs 5 0x81a5817585a7a7517152))).map Grid.toRows)
private def box30597_5_gram56_run0 : Option (Grid 12) := box30597_5_gram56_run0Rows.map Grid.ofRows
private theorem box30597_5_gram56_run0_eq : (box30597_5_gram48_right.bind (run row30597Orientation.signs 5 0x81a5817585a7a7517152)) = box30597_5_gram56_run0 := by decide +kernel

private theorem box30597_5_gram56_run : box30597_5_gram48_right.bind (run row30597Orientation.signs 5 0x81a5817585a7a7517152) = box30597_5_gram56_run0 :=
  box30597_5_gram56_run0_eq

private def box30597_5_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_5_gram56_run0 0 0 1 10 (186826322926422) false).map Grid.toRows)
private def box30597_5_gram56_left : Option (Grid 12) := box30597_5_gram56_leftRows.map Grid.ofRows
private theorem box30597_5_gram56_left_eq : splitChild? row30597Orientation.signs box30597_5_gram56_run0 0 0 1 10 (186826322926422) false = box30597_5_gram56_left := by decide +kernel

private def box30597_5_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_5_gram56_run0 0 0 1 10 (186826322926422) true).map Grid.toRows)
private def box30597_5_gram56_right : Option (Grid 12) := box30597_5_gram56_rightRows.map Grid.ofRows
private theorem box30597_5_gram56_right_eq : splitChild? row30597Orientation.signs box30597_5_gram56_run0 0 0 1 10 (186826322926422) true = box30597_5_gram56_right := by decide +kernel

private def box30597_5_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_5_gram56_left.bind (run row30597Orientation.signs 13 0x71a881a5857171a881a681a5a6758175a75171a885a7a6b2a751))).map Grid.toRows)
private def box30597_5_gram57_run0 : Option (Grid 12) := box30597_5_gram57_run0Rows.map Grid.ofRows
private theorem box30597_5_gram57_run0_eq : (box30597_5_gram56_left.bind (run row30597Orientation.signs 13 0x71a881a5857171a881a681a5a6758175a75171a885a7a6b2a751)) = box30597_5_gram57_run0 := by decide +kernel

private theorem box30597_5_gram57_run : box30597_5_gram56_left.bind (run row30597Orientation.signs 13 0x71a881a5857171a881a681a5a6758175a75171a885a7a6b2a751) = box30597_5_gram57_run0 :=
  box30597_5_gram57_run0_eq

def box30597_5_gram57 : Tree 12 := .close 13 0x71a881a5857171a881a681a5a6758175a75171a885a7a6b2a751
private theorem box30597_5_gram57_checked : box30597_5_gram57.checkToFrom row30597Orientation.signs (fun _ => false) box30597_5_gram56_left = true :=
  Tree.checkToFrom_close_eq box30597_5_gram57_run (by decide +kernel)

private def box30597_5_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_5_gram56_right.bind (run row30597Orientation.signs 5 0x71a881a58571a75181a5))).map Grid.toRows)
private def box30597_5_gram58_run0 : Option (Grid 12) := box30597_5_gram58_run0Rows.map Grid.ofRows
private theorem box30597_5_gram58_run0_eq : (box30597_5_gram56_right.bind (run row30597Orientation.signs 5 0x71a881a58571a75181a5)) = box30597_5_gram58_run0 := by decide +kernel

private theorem box30597_5_gram58_run : box30597_5_gram56_right.bind (run row30597Orientation.signs 5 0x71a881a58571a75181a5) = box30597_5_gram58_run0 :=
  box30597_5_gram58_run0_eq

def box30597_5_gram58 : Tree 12 := .close 5 0x71a881a58571a75181a5
private theorem box30597_5_gram58_checked : box30597_5_gram58.checkToFrom row30597Orientation.signs (fun _ => false) box30597_5_gram56_right = true :=
  Tree.checkToFrom_close_eq box30597_5_gram58_run (by decide +kernel)

def box30597_5_gram56 : Tree 12 := .split 5 0x81a5817585a7a7517152 1 10 (186826322926422) box30597_5_gram57 box30597_5_gram58
private theorem box30597_5_gram56_checked : box30597_5_gram56.checkToFrom row30597Orientation.signs (fun _ => false) box30597_5_gram48_right = true :=
  Tree.checkToFrom_split_eq box30597_5_gram56_run box30597_5_gram56_left_eq box30597_5_gram56_right_eq box30597_5_gram57_checked box30597_5_gram58_checked

def box30597_5_gram48 : Tree 12 := .split 0 0x0 1 2 (145730302608768) box30597_5_gram49 box30597_5_gram56
private theorem box30597_5_gram48_checked : box30597_5_gram48.checkToFrom row30597Orientation.signs (fun _ => false) box30597_5_gram32_right = true :=
  Tree.checkToFrom_split_eq box30597_5_gram48_run box30597_5_gram48_left_eq box30597_5_gram48_right_eq box30597_5_gram49_checked box30597_5_gram56_checked

def box30597_5_gram32 : Tree 12 := .split 1 0x3210 1 10 (167648147272734) box30597_5_gram33 box30597_5_gram48
private theorem box30597_5_gram32_checked : box30597_5_gram32.checkToFrom row30597Orientation.signs (fun _ => false) box30597_5_gram28_right = true :=
  Tree.checkToFrom_split_eq box30597_5_gram32_run box30597_5_gram32_left_eq box30597_5_gram32_right_eq box30597_5_gram33_checked box30597_5_gram48_checked

def box30597_5_gram28 : Tree 12 := .split 2 0xb1a581a5 1 2 (113458409744342) box30597_5_gram29 box30597_5_gram32
theorem box30597_5_gram28_checked : box30597_5_gram28.checkToFrom row30597Orientation.signs (fun _ => false) box30597_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box30597_5_gram28_run box30597_5_gram28_left_eq box30597_5_gram28_right_eq box30597_5_gram29_checked box30597_5_gram32_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
