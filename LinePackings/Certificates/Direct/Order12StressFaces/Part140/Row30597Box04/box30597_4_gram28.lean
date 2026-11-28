module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30597Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30597Box04.Bounds

/-! # Gram checks for row 30597 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30597_4_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_4_gram0_right.bind (run row30597Orientation.signs 2 0xb1a581a5))).map Grid.toRows)
private def box30597_4_gram28_run0 : Option (Grid 12) := box30597_4_gram28_run0Rows.map Grid.ofRows
private theorem box30597_4_gram28_run0_eq : (box30597_4_gram0_right.bind (run row30597Orientation.signs 2 0xb1a581a5)) = box30597_4_gram28_run0 := by decide +kernel

private theorem box30597_4_gram28_run : box30597_4_gram0_right.bind (run row30597Orientation.signs 2 0xb1a581a5) = box30597_4_gram28_run0 :=
  box30597_4_gram28_run0_eq

private def box30597_4_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_4_gram28_run0 0 0 1 2 (113570759183359) false).map Grid.toRows)
private def box30597_4_gram28_left : Option (Grid 12) := box30597_4_gram28_leftRows.map Grid.ofRows
private theorem box30597_4_gram28_left_eq : splitChild? row30597Orientation.signs box30597_4_gram28_run0 0 0 1 2 (113570759183359) false = box30597_4_gram28_left := by decide +kernel

private def box30597_4_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_4_gram28_run0 0 0 1 2 (113570759183359) true).map Grid.toRows)
private def box30597_4_gram28_right : Option (Grid 12) := box30597_4_gram28_rightRows.map Grid.ofRows
private theorem box30597_4_gram28_right_eq : splitChild? row30597Orientation.signs box30597_4_gram28_run0 0 0 1 2 (113570759183359) true = box30597_4_gram28_right := by decide +kernel

private def box30597_4_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_4_gram28_left.bind (run row30597Orientation.signs 32 0x40b991b790b7b097a08780a6b47542752175a765975471548063a7b2a0b261527052605263b15471b761b261b061a051a62150214021a6b0b560b160316063b995b7b597b09796754275217590759754b761b361b061b1603160954063b995b7b597b19795b6b576967491749764975496547154b093b1a271526152705260525471b36163215021402163703270b7603160954090b764754275217597647154b093b1a2b0a2715261527052605296715471b761b361a0514051954190416321502140216370327031609140321064754275217590759574917497647154b1a27152615270526052547140515021402163706475427521759674715471527052605254719541b32150216350532031203210647521757154b1a2b0627152605254715021327021754075715471527052547121757154715254215021217571545471217661757154645254717152))).map Grid.toRows)
private def box30597_4_gram29_run0 : Option (Grid 12) := box30597_4_gram29_run0Rows.map Grid.ofRows
private theorem box30597_4_gram29_run0_eq : (box30597_4_gram28_left.bind (run row30597Orientation.signs 32 0x40b991b790b7b097a08780a6b47542752175a765975471548063a7b2a0b261527052605263b15471b761b261b061a051a62150214021a6b0b560b160316063b995b7b597b09796754275217590759754b761b361b061b1603160954063b995b7b597b19795b6b576967491749764975496547154b093b1a271526152705260525471b36163215021402163703270b7603160954090b764754275217597647154b093b1a2b0a2715261527052605296715471b761b361a0514051954190416321502140216370327031609140321064754275217590759574917497647154b1a27152615270526052547140515021402163706475427521759674715471527052605254719541b32150216350532031203210647521757154b1a2b0627152605254715021327021754075715471527052547121757154715254215021217571545471217661757154645254717152)) = box30597_4_gram29_run0 := by decide +kernel

private def box30597_4_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_4_gram29_run0.bind (run row30597Orientation.signs 32 0x40b991b790b7b097a08780a6b47542752175a765975471548063a7b2a0b261527052605263b15471b761b261b061a051a62150214021a6b0b560b160316063b995b7b597b09796754275217590759754b761b361b061b1603160954063b995b7b597b19795b6b576967491749764975496547154b093b1a271526152705260525471b36163215021402163703270b7603160954090b764754275217597647154b093b1a2b0a2715261527052605296715471b761b361a0514051954190416321502140216370327031609140321064754275217590759574917497647154b1a27152615270526052547140515021402163706475427521759674715471527052605254719541b321502163505320))).map Grid.toRows)
private def box30597_4_gram29_run32 : Option (Grid 12) := box30597_4_gram29_run32Rows.map Grid.ofRows
private theorem box30597_4_gram29_run32_eq : (box30597_4_gram29_run0.bind (run row30597Orientation.signs 32 0x40b991b790b7b097a08780a6b47542752175a765975471548063a7b2a0b261527052605263b15471b761b261b061a051a62150214021a6b0b560b160316063b995b7b597b09796754275217590759754b761b361b061b1603160954063b995b7b597b19795b6b576967491749764975496547154b093b1a271526152705260525471b36163215021402163703270b7603160954090b764754275217597647154b093b1a2b0a2715261527052605296715471b761b361a0514051954190416321502140216370327031609140321064754275217590759574917497647154b1a27152615270526052547140515021402163706475427521759674715471527052605254719541b321502163505320)) = box30597_4_gram29_run32 := by decide +kernel

private def box30597_4_gram29_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_4_gram29_run32.bind (run row30597Orientation.signs 32 0x40b991b790b7b097a08780a6b47542752175a765975471548063a7b2a0b261527052605263b15471b761b261b061a051a62150214021a6b0b560b160316063b995b7b597b09796754275217590759754b761b361b061b1603160954063b995b7b597b19795b6b576967491749764975496547154b093b1a271526152705260525471b36163215021402163703270b7603160954090b764754275217597647154b093b1a2b0a2715261527052605296715471b761b361a05140519541904163215021402163703270316091403210))).map Grid.toRows)
private def box30597_4_gram29_run64 : Option (Grid 12) := box30597_4_gram29_run64Rows.map Grid.ofRows
private theorem box30597_4_gram29_run64_eq : (box30597_4_gram29_run32.bind (run row30597Orientation.signs 32 0x40b991b790b7b097a08780a6b47542752175a765975471548063a7b2a0b261527052605263b15471b761b261b061a051a62150214021a6b0b560b160316063b995b7b597b09796754275217590759754b761b361b061b1603160954063b995b7b597b19795b6b576967491749764975496547154b093b1a271526152705260525471b36163215021402163703270b7603160954090b764754275217597647154b093b1a2b0a2715261527052605296715471b761b361a05140519541904163215021402163703270316091403210)) = box30597_4_gram29_run64 := by decide +kernel

private def box30597_4_gram29_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_4_gram29_run64.bind (run row30597Orientation.signs 32 0x40b991b790b7b097a08780a6b47542752175a765975471548063a7b2a0b261527052605263b15471b761b261b061a051a62150214021a6b0b560b160316063b995b7b597b09796754275217590759754b761b361b061b1603160954063b995b7b597b19795b6b576967491749764975496547154b093b1a271526152705260525471b36163215021402163703270))).map Grid.toRows)
private def box30597_4_gram29_run96 : Option (Grid 12) := box30597_4_gram29_run96Rows.map Grid.ofRows
private theorem box30597_4_gram29_run96_eq : (box30597_4_gram29_run64.bind (run row30597Orientation.signs 32 0x40b991b790b7b097a08780a6b47542752175a765975471548063a7b2a0b261527052605263b15471b761b261b061a051a62150214021a6b0b560b160316063b995b7b597b09796754275217590759754b761b361b061b1603160954063b995b7b597b19795b6b576967491749764975496547154b093b1a271526152705260525471b36163215021402163703270)) = box30597_4_gram29_run96 := by decide +kernel

private def box30597_4_gram29_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_4_gram29_run96.bind (run row30597Orientation.signs 32 0x40b991b790b7b097a08780a6b47542752175a765975471548063a7b2a0b261527052605263b15471b761b261b061a051a62150214021a6b0b560b160316063b995b7b597b0979675427521759075))).map Grid.toRows)
private def box30597_4_gram29_run128 : Option (Grid 12) := box30597_4_gram29_run128Rows.map Grid.ofRows
private theorem box30597_4_gram29_run128_eq : (box30597_4_gram29_run96.bind (run row30597Orientation.signs 32 0x40b991b790b7b097a08780a6b47542752175a765975471548063a7b2a0b261527052605263b15471b761b261b061a051a62150214021a6b0b560b160316063b995b7b597b0979675427521759075)) = box30597_4_gram29_run128 := by decide +kernel

private def box30597_4_gram29_run160Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_4_gram29_run128.bind (run row30597Orientation.signs 7 0x40b991b790b7b097a08780a6b475))).map Grid.toRows)
private def box30597_4_gram29_run160 : Option (Grid 12) := box30597_4_gram29_run160Rows.map Grid.ofRows
private theorem box30597_4_gram29_run160_eq : (box30597_4_gram29_run128.bind (run row30597Orientation.signs 7 0x40b991b790b7b097a08780a6b475)) = box30597_4_gram29_run160 := by decide +kernel

private theorem box30597_4_gram29_run : box30597_4_gram28_left.bind (run row30597Orientation.signs 167 0x40b991b790b7b097a08780a6b47542752175a765975471548063a7b2a0b261527052605263b15471b761b261b061a051a62150214021a6b0b560b160316063b995b7b597b09796754275217590759754b761b361b061b1603160954063b995b7b597b19795b6b576967491749764975496547154b093b1a271526152705260525471b36163215021402163703270b7603160954090b764754275217597647154b093b1a2b0a2715261527052605296715471b761b361a0514051954190416321502140216370327031609140321064754275217590759574917497647154b1a27152615270526052547140515021402163706475427521759674715471527052605254719541b32150216350532031203210647521757154b1a2b0627152605254715021327021754075715471527052547121757154715254215021217571545471217661757154645254717152) = box30597_4_gram29_run160 :=
  run_from_eq row30597Orientation.signs 32 135 0x40b991b790b7b097a08780a6b47542752175a765975471548063a7b2a0b261527052605263b15471b761b261b061a051a62150214021a6b0b560b160316063b995b7b597b09796754275217590759754b761b361b061b1603160954063b995b7b597b19795b6b576967491749764975496547154b093b1a271526152705260525471b36163215021402163703270b7603160954090b764754275217597647154b093b1a2b0a2715261527052605296715471b761b361a0514051954190416321502140216370327031609140321064754275217590759574917497647154b1a27152615270526052547140515021402163706475427521759674715471527052605254719541b32150216350532031203210647521757154b1a2b0627152605254715021327021754075715471527052547121757154715254215021217571545471217661757154645254717152 box30597_4_gram29_run0_eq (run_from_eq row30597Orientation.signs 32 103 0x40b991b790b7b097a08780a6b47542752175a765975471548063a7b2a0b261527052605263b15471b761b261b061a051a62150214021a6b0b560b160316063b995b7b597b09796754275217590759754b761b361b061b1603160954063b995b7b597b19795b6b576967491749764975496547154b093b1a271526152705260525471b36163215021402163703270b7603160954090b764754275217597647154b093b1a2b0a2715261527052605296715471b761b361a0514051954190416321502140216370327031609140321064754275217590759574917497647154b1a27152615270526052547140515021402163706475427521759674715471527052605254719541b321502163505320 box30597_4_gram29_run32_eq (run_from_eq row30597Orientation.signs 32 71 0x40b991b790b7b097a08780a6b47542752175a765975471548063a7b2a0b261527052605263b15471b761b261b061a051a62150214021a6b0b560b160316063b995b7b597b09796754275217590759754b761b361b061b1603160954063b995b7b597b19795b6b576967491749764975496547154b093b1a271526152705260525471b36163215021402163703270b7603160954090b764754275217597647154b093b1a2b0a2715261527052605296715471b761b361a05140519541904163215021402163703270316091403210 box30597_4_gram29_run64_eq (run_from_eq row30597Orientation.signs 32 39 0x40b991b790b7b097a08780a6b47542752175a765975471548063a7b2a0b261527052605263b15471b761b261b061a051a62150214021a6b0b560b160316063b995b7b597b09796754275217590759754b761b361b061b1603160954063b995b7b597b19795b6b576967491749764975496547154b093b1a271526152705260525471b36163215021402163703270 box30597_4_gram29_run96_eq (run_from_eq row30597Orientation.signs 32 7 0x40b991b790b7b097a08780a6b47542752175a765975471548063a7b2a0b261527052605263b15471b761b261b061a051a62150214021a6b0b560b160316063b995b7b597b0979675427521759075 box30597_4_gram29_run128_eq (box30597_4_gram29_run160_eq)))))

private def box30597_4_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_4_gram29_run160 0 0 1 10 (178785642413636) false).map Grid.toRows)
private def box30597_4_gram29_left : Option (Grid 12) := box30597_4_gram29_leftRows.map Grid.ofRows
private theorem box30597_4_gram29_left_eq : splitChild? row30597Orientation.signs box30597_4_gram29_run160 0 0 1 10 (178785642413636) false = box30597_4_gram29_left := by decide +kernel

private def box30597_4_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_4_gram29_run160 0 0 1 10 (178785642413636) true).map Grid.toRows)
private def box30597_4_gram29_right : Option (Grid 12) := box30597_4_gram29_rightRows.map Grid.ofRows
private theorem box30597_4_gram29_right_eq : splitChild? row30597Orientation.signs box30597_4_gram29_run160 0 0 1 10 (178785642413636) true = box30597_4_gram29_right := by decide +kernel

private def box30597_4_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_4_gram29_left.bind (run row30597Orientation.signs 2 0xa621a6b0))).map Grid.toRows)
private def box30597_4_gram30_run0 : Option (Grid 12) := box30597_4_gram30_run0Rows.map Grid.ofRows
private theorem box30597_4_gram30_run0_eq : (box30597_4_gram29_left.bind (run row30597Orientation.signs 2 0xa621a6b0)) = box30597_4_gram30_run0 := by decide +kernel

private theorem box30597_4_gram30_run : box30597_4_gram29_left.bind (run row30597Orientation.signs 2 0xa621a6b0) = box30597_4_gram30_run0 :=
  box30597_4_gram30_run0_eq

def box30597_4_gram30 : Tree 12 := .close 2 0xa621a6b0
private theorem box30597_4_gram30_checked : box30597_4_gram30.checkToFrom row30597Orientation.signs (fun _ => false) box30597_4_gram29_left = true :=
  Tree.checkToFrom_close_eq box30597_4_gram30_run (by decide +kernel)

private def box30597_4_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_4_gram29_right.bind (run row30597Orientation.signs 12 0xb4a2b492a472a762b261a261a6b0a780b160924092104210))).map Grid.toRows)
private def box30597_4_gram31_run0 : Option (Grid 12) := box30597_4_gram31_run0Rows.map Grid.ofRows
private theorem box30597_4_gram31_run0_eq : (box30597_4_gram29_right.bind (run row30597Orientation.signs 12 0xb4a2b492a472a762b261a261a6b0a780b160924092104210)) = box30597_4_gram31_run0 := by decide +kernel

private theorem box30597_4_gram31_run : box30597_4_gram29_right.bind (run row30597Orientation.signs 12 0xb4a2b492a472a762b261a261a6b0a780b160924092104210) = box30597_4_gram31_run0 :=
  box30597_4_gram31_run0_eq

def box30597_4_gram31 : Tree 12 := .close 12 0xb4a2b492a472a762b261a261a6b0a780b160924092104210
private theorem box30597_4_gram31_checked : box30597_4_gram31.checkToFrom row30597Orientation.signs (fun _ => false) box30597_4_gram29_right = true :=
  Tree.checkToFrom_close_eq box30597_4_gram31_run (by decide +kernel)

def box30597_4_gram29 : Tree 12 := .split 167 0x40b991b790b7b097a08780a6b47542752175a765975471548063a7b2a0b261527052605263b15471b761b261b061a051a62150214021a6b0b560b160316063b995b7b597b09796754275217590759754b761b361b061b1603160954063b995b7b597b19795b6b576967491749764975496547154b093b1a271526152705260525471b36163215021402163703270b7603160954090b764754275217597647154b093b1a2b0a2715261527052605296715471b761b361a0514051954190416321502140216370327031609140321064754275217590759574917497647154b1a27152615270526052547140515021402163706475427521759674715471527052605254719541b32150216350532031203210647521757154b1a2b0627152605254715021327021754075715471527052547121757154715254215021217571545471217661757154645254717152 1 10 (178785642413636) box30597_4_gram30 box30597_4_gram31
private theorem box30597_4_gram29_checked : box30597_4_gram29.checkToFrom row30597Orientation.signs (fun _ => false) box30597_4_gram28_left = true :=
  Tree.checkToFrom_split_eq box30597_4_gram29_run box30597_4_gram29_left_eq box30597_4_gram29_right_eq box30597_4_gram30_checked box30597_4_gram31_checked

private def box30597_4_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_4_gram28_right.bind (run row30597Orientation.signs 1 0x3210))).map Grid.toRows)
private def box30597_4_gram32_run0 : Option (Grid 12) := box30597_4_gram32_run0Rows.map Grid.ofRows
private theorem box30597_4_gram32_run0_eq : (box30597_4_gram28_right.bind (run row30597Orientation.signs 1 0x3210)) = box30597_4_gram32_run0 := by decide +kernel

private theorem box30597_4_gram32_run : box30597_4_gram28_right.bind (run row30597Orientation.signs 1 0x3210) = box30597_4_gram32_run0 :=
  box30597_4_gram32_run0_eq

private def box30597_4_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_4_gram32_run0 0 0 1 10 (166619951383497) false).map Grid.toRows)
private def box30597_4_gram32_left : Option (Grid 12) := box30597_4_gram32_leftRows.map Grid.ofRows
private theorem box30597_4_gram32_left_eq : splitChild? row30597Orientation.signs box30597_4_gram32_run0 0 0 1 10 (166619951383497) false = box30597_4_gram32_left := by decide +kernel

private def box30597_4_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_4_gram32_run0 0 0 1 10 (166619951383497) true).map Grid.toRows)
private def box30597_4_gram32_right : Option (Grid 12) := box30597_4_gram32_rightRows.map Grid.ofRows
private theorem box30597_4_gram32_right_eq : splitChild? row30597Orientation.signs box30597_4_gram32_run0 0 0 1 10 (166619951383497) true = box30597_4_gram32_right := by decide +kernel

private theorem box30597_4_gram33_run : box30597_4_gram32_left.bind (run row30597Orientation.signs 0 0x0) = box30597_4_gram32_left :=
  run_from_zero row30597Orientation.signs 0 box30597_4_gram32_left

private def box30597_4_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_4_gram32_left 0 0 1 2 (146347908043829) false).map Grid.toRows)
private def box30597_4_gram33_left : Option (Grid 12) := box30597_4_gram33_leftRows.map Grid.ofRows
private theorem box30597_4_gram33_left_eq : splitChild? row30597Orientation.signs box30597_4_gram32_left 0 0 1 2 (146347908043829) false = box30597_4_gram33_left := by decide +kernel

private def box30597_4_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_4_gram32_left 0 0 1 2 (146347908043829) true).map Grid.toRows)
private def box30597_4_gram33_right : Option (Grid 12) := box30597_4_gram33_rightRows.map Grid.ofRows
private theorem box30597_4_gram33_right_eq : splitChild? row30597Orientation.signs box30597_4_gram32_left 0 0 1 2 (146347908043829) true = box30597_4_gram33_right := by decide +kernel

private def box30597_4_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_4_gram33_left.bind (run row30597Orientation.signs 4 0x64525471b0627152))).map Grid.toRows)
private def box30597_4_gram34_run0 : Option (Grid 12) := box30597_4_gram34_run0Rows.map Grid.ofRows
private theorem box30597_4_gram34_run0_eq : (box30597_4_gram33_left.bind (run row30597Orientation.signs 4 0x64525471b0627152)) = box30597_4_gram34_run0 := by decide +kernel

private theorem box30597_4_gram34_run : box30597_4_gram33_left.bind (run row30597Orientation.signs 4 0x64525471b0627152) = box30597_4_gram34_run0 :=
  box30597_4_gram34_run0_eq

private def box30597_4_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_4_gram34_run0 0 0 1 10 (147112395738657) false).map Grid.toRows)
private def box30597_4_gram34_left : Option (Grid 12) := box30597_4_gram34_leftRows.map Grid.ofRows
private theorem box30597_4_gram34_left_eq : splitChild? row30597Orientation.signs box30597_4_gram34_run0 0 0 1 10 (147112395738657) false = box30597_4_gram34_left := by decide +kernel

private def box30597_4_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_4_gram34_run0 0 0 1 10 (147112395738657) true).map Grid.toRows)
private def box30597_4_gram34_right : Option (Grid 12) := box30597_4_gram34_rightRows.map Grid.ofRows
private theorem box30597_4_gram34_right_eq : splitChild? row30597Orientation.signs box30597_4_gram34_run0 0 0 1 10 (147112395738657) true = box30597_4_gram34_right := by decide +kernel

private theorem box30597_4_gram35_run : box30597_4_gram34_left.bind (run row30597Orientation.signs 0 0x0) = box30597_4_gram34_left :=
  run_from_zero row30597Orientation.signs 0 box30597_4_gram34_left

private def box30597_4_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_4_gram34_left 0 0 1 2 (129959333613594) false).map Grid.toRows)
private def box30597_4_gram35_left : Option (Grid 12) := box30597_4_gram35_leftRows.map Grid.ofRows
private theorem box30597_4_gram35_left_eq : splitChild? row30597Orientation.signs box30597_4_gram34_left 0 0 1 2 (129959333613594) false = box30597_4_gram35_left := by decide +kernel

private def box30597_4_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_4_gram34_left 0 0 1 2 (129959333613594) true).map Grid.toRows)
private def box30597_4_gram35_right : Option (Grid 12) := box30597_4_gram35_rightRows.map Grid.ofRows
private theorem box30597_4_gram35_right_eq : splitChild? row30597Orientation.signs box30597_4_gram34_left 0 0 1 2 (129959333613594) true = box30597_4_gram35_right := by decide +kernel

private def box30597_4_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_4_gram35_left.bind (run row30597Orientation.signs 32 0xb791974197b0b760b160914040b9b0939041b321312091b79764b4a2a42140214076647542755471b761b0613270a475b1a2a7627152615270526052a251a6215021))).map Grid.toRows)
private def box30597_4_gram36_run0 : Option (Grid 12) := box30597_4_gram36_run0Rows.map Grid.ofRows
private theorem box30597_4_gram36_run0_eq : (box30597_4_gram35_left.bind (run row30597Orientation.signs 32 0xb791974197b0b760b160914040b9b0939041b321312091b79764b4a2a42140214076647542755471b761b0613270a475b1a2a7627152615270526052a251a6215021)) = box30597_4_gram36_run0 := by decide +kernel

private def box30597_4_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_4_gram36_run0.bind (run row30597Orientation.signs 1 0xb791))).map Grid.toRows)
private def box30597_4_gram36_run32 : Option (Grid 12) := box30597_4_gram36_run32Rows.map Grid.ofRows
private theorem box30597_4_gram36_run32_eq : (box30597_4_gram36_run0.bind (run row30597Orientation.signs 1 0xb791)) = box30597_4_gram36_run32 := by decide +kernel

private theorem box30597_4_gram36_run : box30597_4_gram35_left.bind (run row30597Orientation.signs 33 0xb791974197b0b760b160914040b9b0939041b321312091b79764b4a2a42140214076647542755471b761b0613270a475b1a2a7627152615270526052a251a6215021) = box30597_4_gram36_run32 :=
  run_from_eq row30597Orientation.signs 32 1 0xb791974197b0b760b160914040b9b0939041b321312091b79764b4a2a42140214076647542755471b761b0613270a475b1a2a7627152615270526052a251a6215021 box30597_4_gram36_run0_eq (box30597_4_gram36_run32_eq)

def box30597_4_gram36 : Tree 12 := .close 33 0xb791974197b0b760b160914040b9b0939041b321312091b79764b4a2a42140214076647542755471b761b0613270a475b1a2a7627152615270526052a251a6215021
private theorem box30597_4_gram36_checked : box30597_4_gram36.checkToFrom row30597Orientation.signs (fun _ => false) box30597_4_gram35_left = true :=
  Tree.checkToFrom_close_eq box30597_4_gram36_run (by decide +kernel)

private def box30597_4_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_4_gram35_right.bind (run row30597Orientation.signs 29 0xa0b6b093b371317073a89041a37073a891b79764a3213120647554714071b761a75132704075b1a27152615270526052a251a051a62150213210))).map Grid.toRows)
private def box30597_4_gram37_run0 : Option (Grid 12) := box30597_4_gram37_run0Rows.map Grid.ofRows
private theorem box30597_4_gram37_run0_eq : (box30597_4_gram35_right.bind (run row30597Orientation.signs 29 0xa0b6b093b371317073a89041a37073a891b79764a3213120647554714071b761a75132704075b1a27152615270526052a251a051a62150213210)) = box30597_4_gram37_run0 := by decide +kernel

private theorem box30597_4_gram37_run : box30597_4_gram35_right.bind (run row30597Orientation.signs 29 0xa0b6b093b371317073a89041a37073a891b79764a3213120647554714071b761a75132704075b1a27152615270526052a251a051a62150213210) = box30597_4_gram37_run0 :=
  box30597_4_gram37_run0_eq

def box30597_4_gram37 : Tree 12 := .close 29 0xa0b6b093b371317073a89041a37073a891b79764a3213120647554714071b761a75132704075b1a27152615270526052a251a051a62150213210
private theorem box30597_4_gram37_checked : box30597_4_gram37.checkToFrom row30597Orientation.signs (fun _ => false) box30597_4_gram35_right = true :=
  Tree.checkToFrom_close_eq box30597_4_gram37_run (by decide +kernel)

def box30597_4_gram35 : Tree 12 := .split 0 0x0 1 2 (129959333613594) box30597_4_gram36 box30597_4_gram37
private theorem box30597_4_gram35_checked : box30597_4_gram35.checkToFrom row30597Orientation.signs (fun _ => false) box30597_4_gram34_left = true :=
  Tree.checkToFrom_split_eq box30597_4_gram35_run box30597_4_gram35_left_eq box30597_4_gram35_right_eq box30597_4_gram36_checked box30597_4_gram37_checked

private theorem box30597_4_gram38_run : box30597_4_gram34_right.bind (run row30597Orientation.signs 0 0x0) = box30597_4_gram34_right :=
  run_from_zero row30597Orientation.signs 0 box30597_4_gram34_right

private def box30597_4_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_4_gram34_right 0 0 1 2 (129959333613594) false).map Grid.toRows)
private def box30597_4_gram38_left : Option (Grid 12) := box30597_4_gram38_leftRows.map Grid.ofRows
private theorem box30597_4_gram38_left_eq : splitChild? row30597Orientation.signs box30597_4_gram34_right 0 0 1 2 (129959333613594) false = box30597_4_gram38_left := by decide +kernel

private def box30597_4_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_4_gram34_right 0 0 1 2 (129959333613594) true).map Grid.toRows)
private def box30597_4_gram38_right : Option (Grid 12) := box30597_4_gram38_rightRows.map Grid.ofRows
private theorem box30597_4_gram38_right_eq : splitChild? row30597Orientation.signs box30597_4_gram34_right 0 0 1 2 (129959333613594) true = box30597_4_gram38_right := by decide +kernel

private def box30597_4_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_4_gram38_left.bind (run row30597Orientation.signs 32 0x706363b131b0b370b760b16073a8b0939041b321a3703270312073a891b7976432b1a3203120407664755471b761b061a7513270b1a27152615270526052a251a0515021))).map Grid.toRows)
private def box30597_4_gram39_run0 : Option (Grid 12) := box30597_4_gram39_run0Rows.map Grid.ofRows
private theorem box30597_4_gram39_run0_eq : (box30597_4_gram38_left.bind (run row30597Orientation.signs 32 0x706363b131b0b370b760b16073a8b0939041b321a3703270312073a891b7976432b1a3203120407664755471b761b061a7513270b1a27152615270526052a251a0515021)) = box30597_4_gram39_run0 := by decide +kernel

private def box30597_4_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_4_gram39_run0.bind (run row30597Orientation.signs 2 0x706363b1))).map Grid.toRows)
private def box30597_4_gram39_run32 : Option (Grid 12) := box30597_4_gram39_run32Rows.map Grid.ofRows
private theorem box30597_4_gram39_run32_eq : (box30597_4_gram39_run0.bind (run row30597Orientation.signs 2 0x706363b1)) = box30597_4_gram39_run32 := by decide +kernel

private theorem box30597_4_gram39_run : box30597_4_gram38_left.bind (run row30597Orientation.signs 34 0x706363b131b0b370b760b16073a8b0939041b321a3703270312073a891b7976432b1a3203120407664755471b761b061a7513270b1a27152615270526052a251a0515021) = box30597_4_gram39_run32 :=
  run_from_eq row30597Orientation.signs 32 2 0x706363b131b0b370b760b16073a8b0939041b321a3703270312073a891b7976432b1a3203120407664755471b761b061a7513270b1a27152615270526052a251a0515021 box30597_4_gram39_run0_eq (box30597_4_gram39_run32_eq)

def box30597_4_gram39 : Tree 12 := .close 34 0x706363b131b0b370b760b16073a8b0939041b321a3703270312073a891b7976432b1a3203120407664755471b761b061a7513270b1a27152615270526052a251a0515021
private theorem box30597_4_gram39_checked : box30597_4_gram39.checkToFrom row30597Orientation.signs (fun _ => false) box30597_4_gram38_left = true :=
  Tree.checkToFrom_close_eq box30597_4_gram39_run (by decide +kernel)

private def box30597_4_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_4_gram38_right.bind (run row30597Orientation.signs 32 0xb73073a8b09373b1b761b061b370a3703170b16073a8b093b370a37090b77354b0939041537091b797647354b321a321537031206475735454714071b761b061a7515370327053104075b1a27152615270526052a251a051502131203210))).map Grid.toRows)
private def box30597_4_gram40_run0 : Option (Grid 12) := box30597_4_gram40_run0Rows.map Grid.ofRows
private theorem box30597_4_gram40_run0_eq : (box30597_4_gram38_right.bind (run row30597Orientation.signs 32 0xb73073a8b09373b1b761b061b370a3703170b16073a8b093b370a37090b77354b0939041537091b797647354b321a321537031206475735454714071b761b061a7515370327053104075b1a27152615270526052a251a051502131203210)) = box30597_4_gram40_run0 := by decide +kernel

private def box30597_4_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_4_gram40_run0.bind (run row30597Orientation.signs 15 0xb73073a8b09373b1b761b061b370a3703170b16073a8b093b370a37090b7))).map Grid.toRows)
private def box30597_4_gram40_run32 : Option (Grid 12) := box30597_4_gram40_run32Rows.map Grid.ofRows
private theorem box30597_4_gram40_run32_eq : (box30597_4_gram40_run0.bind (run row30597Orientation.signs 15 0xb73073a8b09373b1b761b061b370a3703170b16073a8b093b370a37090b7)) = box30597_4_gram40_run32 := by decide +kernel

private theorem box30597_4_gram40_run : box30597_4_gram38_right.bind (run row30597Orientation.signs 47 0xb73073a8b09373b1b761b061b370a3703170b16073a8b093b370a37090b77354b0939041537091b797647354b321a321537031206475735454714071b761b061a7515370327053104075b1a27152615270526052a251a051502131203210) = box30597_4_gram40_run32 :=
  run_from_eq row30597Orientation.signs 32 15 0xb73073a8b09373b1b761b061b370a3703170b16073a8b093b370a37090b77354b0939041537091b797647354b321a321537031206475735454714071b761b061a7515370327053104075b1a27152615270526052a251a051502131203210 box30597_4_gram40_run0_eq (box30597_4_gram40_run32_eq)

def box30597_4_gram40 : Tree 12 := .close 47 0xb73073a8b09373b1b761b061b370a3703170b16073a8b093b370a37090b77354b0939041537091b797647354b321a321537031206475735454714071b761b061a7515370327053104075b1a27152615270526052a251a051502131203210
private theorem box30597_4_gram40_checked : box30597_4_gram40.checkToFrom row30597Orientation.signs (fun _ => false) box30597_4_gram38_right = true :=
  Tree.checkToFrom_close_eq box30597_4_gram40_run (by decide +kernel)

def box30597_4_gram38 : Tree 12 := .split 0 0x0 1 2 (129959333613594) box30597_4_gram39 box30597_4_gram40
private theorem box30597_4_gram38_checked : box30597_4_gram38.checkToFrom row30597Orientation.signs (fun _ => false) box30597_4_gram34_right = true :=
  Tree.checkToFrom_split_eq box30597_4_gram38_run box30597_4_gram38_left_eq box30597_4_gram38_right_eq box30597_4_gram39_checked box30597_4_gram40_checked

def box30597_4_gram34 : Tree 12 := .split 4 0x64525471b0627152 1 10 (147112395738657) box30597_4_gram35 box30597_4_gram38
private theorem box30597_4_gram34_checked : box30597_4_gram34.checkToFrom row30597Orientation.signs (fun _ => false) box30597_4_gram33_left = true :=
  Tree.checkToFrom_split_eq box30597_4_gram34_run box30597_4_gram34_left_eq box30597_4_gram34_right_eq box30597_4_gram35_checked box30597_4_gram38_checked

private def box30597_4_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_4_gram33_right.bind (run row30597Orientation.signs 3 0xb06271523120))).map Grid.toRows)
private def box30597_4_gram41_run0 : Option (Grid 12) := box30597_4_gram41_run0Rows.map Grid.ofRows
private theorem box30597_4_gram41_run0_eq : (box30597_4_gram33_right.bind (run row30597Orientation.signs 3 0xb06271523120)) = box30597_4_gram41_run0 := by decide +kernel

private theorem box30597_4_gram41_run : box30597_4_gram33_right.bind (run row30597Orientation.signs 3 0xb06271523120) = box30597_4_gram41_run0 :=
  box30597_4_gram41_run0_eq

private def box30597_4_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_4_gram41_run0 0 0 1 10 (147112395738657) false).map Grid.toRows)
private def box30597_4_gram41_left : Option (Grid 12) := box30597_4_gram41_leftRows.map Grid.ofRows
private theorem box30597_4_gram41_left_eq : splitChild? row30597Orientation.signs box30597_4_gram41_run0 0 0 1 10 (147112395738657) false = box30597_4_gram41_left := by decide +kernel

private def box30597_4_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_4_gram41_run0 0 0 1 10 (147112395738657) true).map Grid.toRows)
private def box30597_4_gram41_right : Option (Grid 12) := box30597_4_gram41_rightRows.map Grid.ofRows
private theorem box30597_4_gram41_right_eq : splitChild? row30597Orientation.signs box30597_4_gram41_run0 0 0 1 10 (147112395738657) true = box30597_4_gram41_right := by decide +kernel

private theorem box30597_4_gram42_run : box30597_4_gram41_left.bind (run row30597Orientation.signs 0 0x0) = box30597_4_gram41_left :=
  run_from_zero row30597Orientation.signs 0 box30597_4_gram41_left

private def box30597_4_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_4_gram41_left 0 0 1 2 (162736482474064) false).map Grid.toRows)
private def box30597_4_gram42_left : Option (Grid 12) := box30597_4_gram42_leftRows.map Grid.ofRows
private theorem box30597_4_gram42_left_eq : splitChild? row30597Orientation.signs box30597_4_gram41_left 0 0 1 2 (162736482474064) false = box30597_4_gram42_left := by decide +kernel

private def box30597_4_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_4_gram41_left 0 0 1 2 (162736482474064) true).map Grid.toRows)
private def box30597_4_gram42_right : Option (Grid 12) := box30597_4_gram42_rightRows.map Grid.ofRows
private theorem box30597_4_gram42_right_eq : splitChild? row30597Orientation.signs box30597_4_gram41_left 0 0 1 2 (162736482474064) true = box30597_4_gram42_right := by decide +kernel

private def box30597_4_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_4_gram42_left.bind (run row30597Orientation.signs 32 0xa0b6a675b083b371317073a8a370a7857354537085a7a7857354537085ba7354b8718061537081a781757354537085a7b57673545471b761a061a751a651a62153705310b1a27152615270526052a251a0515021))).map Grid.toRows)
private def box30597_4_gram43_run0 : Option (Grid 12) := box30597_4_gram43_run0Rows.map Grid.ofRows
private theorem box30597_4_gram43_run0_eq : (box30597_4_gram42_left.bind (run row30597Orientation.signs 32 0xa0b6a675b083b371317073a8a370a7857354537085a7a7857354537085ba7354b8718061537081a781757354537085a7b57673545471b761a061a751a651a62153705310b1a27152615270526052a251a0515021)) = box30597_4_gram43_run0 := by decide +kernel

private def box30597_4_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_4_gram43_run0.bind (run row30597Orientation.signs 10 0xa0b6a675b083b371317073a8a370a78573545370))).map Grid.toRows)
private def box30597_4_gram43_run32 : Option (Grid 12) := box30597_4_gram43_run32Rows.map Grid.ofRows
private theorem box30597_4_gram43_run32_eq : (box30597_4_gram43_run0.bind (run row30597Orientation.signs 10 0xa0b6a675b083b371317073a8a370a78573545370)) = box30597_4_gram43_run32 := by decide +kernel

private theorem box30597_4_gram43_run : box30597_4_gram42_left.bind (run row30597Orientation.signs 42 0xa0b6a675b083b371317073a8a370a7857354537085a7a7857354537085ba7354b8718061537081a781757354537085a7b57673545471b761a061a751a651a62153705310b1a27152615270526052a251a0515021) = box30597_4_gram43_run32 :=
  run_from_eq row30597Orientation.signs 32 10 0xa0b6a675b083b371317073a8a370a7857354537085a7a7857354537085ba7354b8718061537081a781757354537085a7b57673545471b761a061a751a651a62153705310b1a27152615270526052a251a0515021 box30597_4_gram43_run0_eq (box30597_4_gram43_run32_eq)

def box30597_4_gram43 : Tree 12 := .close 42 0xa0b6a675b083b371317073a8a370a7857354537085a7a7857354537085ba7354b8718061537081a781757354537085a7b57673545471b761a061a751a651a62153705310b1a27152615270526052a251a0515021
private theorem box30597_4_gram43_checked : box30597_4_gram43.checkToFrom row30597Orientation.signs (fun _ => false) box30597_4_gram42_left = true :=
  Tree.checkToFrom_close_eq box30597_4_gram43_run (by decide +kernel)

private def box30597_4_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_4_gram42_right.bind (run row30597Orientation.signs 8 0xa18781a5857181a7817585a7a7517152))).map Grid.toRows)
private def box30597_4_gram44_run0 : Option (Grid 12) := box30597_4_gram44_run0Rows.map Grid.ofRows
private theorem box30597_4_gram44_run0_eq : (box30597_4_gram42_right.bind (run row30597Orientation.signs 8 0xa18781a5857181a7817585a7a7517152)) = box30597_4_gram44_run0 := by decide +kernel

private theorem box30597_4_gram44_run : box30597_4_gram42_right.bind (run row30597Orientation.signs 8 0xa18781a5857181a7817585a7a7517152) = box30597_4_gram44_run0 :=
  box30597_4_gram44_run0_eq

def box30597_4_gram44 : Tree 12 := .close 8 0xa18781a5857181a7817585a7a7517152
private theorem box30597_4_gram44_checked : box30597_4_gram44.checkToFrom row30597Orientation.signs (fun _ => false) box30597_4_gram42_right = true :=
  Tree.checkToFrom_close_eq box30597_4_gram44_run (by decide +kernel)

def box30597_4_gram42 : Tree 12 := .split 0 0x0 1 2 (162736482474064) box30597_4_gram43 box30597_4_gram44
private theorem box30597_4_gram42_checked : box30597_4_gram42.checkToFrom row30597Orientation.signs (fun _ => false) box30597_4_gram41_left = true :=
  Tree.checkToFrom_split_eq box30597_4_gram42_run box30597_4_gram42_left_eq box30597_4_gram42_right_eq box30597_4_gram43_checked box30597_4_gram44_checked

private def box30597_4_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_4_gram41_right.bind (run row30597Orientation.signs 4 0x817585a781a5a751))).map Grid.toRows)
private def box30597_4_gram45_run0 : Option (Grid 12) := box30597_4_gram45_run0Rows.map Grid.ofRows
private theorem box30597_4_gram45_run0_eq : (box30597_4_gram41_right.bind (run row30597Orientation.signs 4 0x817585a781a5a751)) = box30597_4_gram45_run0 := by decide +kernel

private theorem box30597_4_gram45_run : box30597_4_gram41_right.bind (run row30597Orientation.signs 4 0x817585a781a5a751) = box30597_4_gram45_run0 :=
  box30597_4_gram45_run0_eq

private def box30597_4_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_4_gram45_run0 0 0 1 2 (162736482474064) false).map Grid.toRows)
private def box30597_4_gram45_left : Option (Grid 12) := box30597_4_gram45_leftRows.map Grid.ofRows
private theorem box30597_4_gram45_left_eq : splitChild? row30597Orientation.signs box30597_4_gram45_run0 0 0 1 2 (162736482474064) false = box30597_4_gram45_left := by decide +kernel

private def box30597_4_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_4_gram45_run0 0 0 1 2 (162736482474064) true).map Grid.toRows)
private def box30597_4_gram45_right : Option (Grid 12) := box30597_4_gram45_rightRows.map Grid.ofRows
private theorem box30597_4_gram45_right_eq : splitChild? row30597Orientation.signs box30597_4_gram45_run0 0 0 1 2 (162736482474064) true = box30597_4_gram45_right := by decide +kernel

private def box30597_4_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_4_gram45_left.bind (run row30597Orientation.signs 11 0xa18781a5857181a781a6a675a751a6b271526152a251))).map Grid.toRows)
private def box30597_4_gram46_run0 : Option (Grid 12) := box30597_4_gram46_run0Rows.map Grid.ofRows
private theorem box30597_4_gram46_run0_eq : (box30597_4_gram45_left.bind (run row30597Orientation.signs 11 0xa18781a5857181a781a6a675a751a6b271526152a251)) = box30597_4_gram46_run0 := by decide +kernel

private theorem box30597_4_gram46_run : box30597_4_gram45_left.bind (run row30597Orientation.signs 11 0xa18781a5857181a781a6a675a751a6b271526152a251) = box30597_4_gram46_run0 :=
  box30597_4_gram46_run0_eq

def box30597_4_gram46 : Tree 12 := .close 11 0xa18781a5857181a781a6a675a751a6b271526152a251
private theorem box30597_4_gram46_checked : box30597_4_gram46.checkToFrom row30597Orientation.signs (fun _ => false) box30597_4_gram45_left = true :=
  Tree.checkToFrom_close_eq box30597_4_gram46_run (by decide +kernel)

private def box30597_4_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_4_gram45_right.bind (run row30597Orientation.signs 9 0x81a681a5a6758571a75181756175a6b27152))).map Grid.toRows)
private def box30597_4_gram47_run0 : Option (Grid 12) := box30597_4_gram47_run0Rows.map Grid.ofRows
private theorem box30597_4_gram47_run0_eq : (box30597_4_gram45_right.bind (run row30597Orientation.signs 9 0x81a681a5a6758571a75181756175a6b27152)) = box30597_4_gram47_run0 := by decide +kernel

private theorem box30597_4_gram47_run : box30597_4_gram45_right.bind (run row30597Orientation.signs 9 0x81a681a5a6758571a75181756175a6b27152) = box30597_4_gram47_run0 :=
  box30597_4_gram47_run0_eq

def box30597_4_gram47 : Tree 12 := .close 9 0x81a681a5a6758571a75181756175a6b27152
private theorem box30597_4_gram47_checked : box30597_4_gram47.checkToFrom row30597Orientation.signs (fun _ => false) box30597_4_gram45_right = true :=
  Tree.checkToFrom_close_eq box30597_4_gram47_run (by decide +kernel)

def box30597_4_gram45 : Tree 12 := .split 4 0x817585a781a5a751 1 2 (162736482474064) box30597_4_gram46 box30597_4_gram47
private theorem box30597_4_gram45_checked : box30597_4_gram45.checkToFrom row30597Orientation.signs (fun _ => false) box30597_4_gram41_right = true :=
  Tree.checkToFrom_split_eq box30597_4_gram45_run box30597_4_gram45_left_eq box30597_4_gram45_right_eq box30597_4_gram46_checked box30597_4_gram47_checked

def box30597_4_gram41 : Tree 12 := .split 3 0xb06271523120 1 10 (147112395738657) box30597_4_gram42 box30597_4_gram45
private theorem box30597_4_gram41_checked : box30597_4_gram41.checkToFrom row30597Orientation.signs (fun _ => false) box30597_4_gram33_right = true :=
  Tree.checkToFrom_split_eq box30597_4_gram41_run box30597_4_gram41_left_eq box30597_4_gram41_right_eq box30597_4_gram42_checked box30597_4_gram45_checked

def box30597_4_gram33 : Tree 12 := .split 0 0x0 1 2 (146347908043829) box30597_4_gram34 box30597_4_gram41
private theorem box30597_4_gram33_checked : box30597_4_gram33.checkToFrom row30597Orientation.signs (fun _ => false) box30597_4_gram32_left = true :=
  Tree.checkToFrom_split_eq box30597_4_gram33_run box30597_4_gram33_left_eq box30597_4_gram33_right_eq box30597_4_gram34_checked box30597_4_gram41_checked

private theorem box30597_4_gram48_run : box30597_4_gram32_right.bind (run row30597Orientation.signs 0 0x0) = box30597_4_gram32_right :=
  run_from_zero row30597Orientation.signs 0 box30597_4_gram32_right

private def box30597_4_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_4_gram32_right 0 0 1 2 (146347908043829) false).map Grid.toRows)
private def box30597_4_gram48_left : Option (Grid 12) := box30597_4_gram48_leftRows.map Grid.ofRows
private theorem box30597_4_gram48_left_eq : splitChild? row30597Orientation.signs box30597_4_gram32_right 0 0 1 2 (146347908043829) false = box30597_4_gram48_left := by decide +kernel

private def box30597_4_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_4_gram32_right 0 0 1 2 (146347908043829) true).map Grid.toRows)
private def box30597_4_gram48_right : Option (Grid 12) := box30597_4_gram48_rightRows.map Grid.ofRows
private theorem box30597_4_gram48_right_eq : splitChild? row30597Orientation.signs box30597_4_gram32_right 0 0 1 2 (146347908043829) true = box30597_4_gram48_right := by decide +kernel

private def box30597_4_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_4_gram48_left.bind (run row30597Orientation.signs 3 0x5471b0627152))).map Grid.toRows)
private def box30597_4_gram49_run0 : Option (Grid 12) := box30597_4_gram49_run0Rows.map Grid.ofRows
private theorem box30597_4_gram49_run0_eq : (box30597_4_gram48_left.bind (run row30597Orientation.signs 3 0x5471b0627152)) = box30597_4_gram49_run0 := by decide +kernel

private theorem box30597_4_gram49_run : box30597_4_gram48_left.bind (run row30597Orientation.signs 3 0x5471b0627152) = box30597_4_gram49_run0 :=
  box30597_4_gram49_run0_eq

private def box30597_4_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_4_gram49_run0 0 0 1 10 (186127507028337) false).map Grid.toRows)
private def box30597_4_gram49_left : Option (Grid 12) := box30597_4_gram49_leftRows.map Grid.ofRows
private theorem box30597_4_gram49_left_eq : splitChild? row30597Orientation.signs box30597_4_gram49_run0 0 0 1 10 (186127507028337) false = box30597_4_gram49_left := by decide +kernel

private def box30597_4_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_4_gram49_run0 0 0 1 10 (186127507028337) true).map Grid.toRows)
private def box30597_4_gram49_right : Option (Grid 12) := box30597_4_gram49_rightRows.map Grid.ofRows
private theorem box30597_4_gram49_right_eq : splitChild? row30597Orientation.signs box30597_4_gram49_run0 0 0 1 10 (186127507028337) true = box30597_4_gram49_right := by decide +kernel

private theorem box30597_4_gram50_run : box30597_4_gram49_left.bind (run row30597Orientation.signs 0 0x0) = box30597_4_gram49_left :=
  run_from_zero row30597Orientation.signs 0 box30597_4_gram49_left

private def box30597_4_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_4_gram49_left 0 0 1 2 (129959333613594) false).map Grid.toRows)
private def box30597_4_gram50_left : Option (Grid 12) := box30597_4_gram50_leftRows.map Grid.ofRows
private theorem box30597_4_gram50_left_eq : splitChild? row30597Orientation.signs box30597_4_gram49_left 0 0 1 2 (129959333613594) false = box30597_4_gram50_left := by decide +kernel

private def box30597_4_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_4_gram49_left 0 0 1 2 (129959333613594) true).map Grid.toRows)
private def box30597_4_gram50_right : Option (Grid 12) := box30597_4_gram50_rightRows.map Grid.ofRows
private theorem box30597_4_gram50_right_eq : splitChild? row30597Orientation.signs box30597_4_gram49_left 0 0 1 2 (129959333613594) true = box30597_4_gram50_right := by decide +kernel

private def box30597_4_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_4_gram50_left.bind (run row30597Orientation.signs 32 0x60b3b07363b1b761b06173b031b0b37063703170b760b16073a8b09363519041b370a370537073a891b79764b3214021a32031204076647542755471b761b061a75132706410b1a271526152705260524052a251a0515021))).map Grid.toRows)
private def box30597_4_gram51_run0 : Option (Grid 12) := box30597_4_gram51_run0Rows.map Grid.ofRows
private theorem box30597_4_gram51_run0_eq : (box30597_4_gram50_left.bind (run row30597Orientation.signs 32 0x60b3b07363b1b761b06173b031b0b37063703170b760b16073a8b09363519041b370a370537073a891b79764b3214021a32031204076647542755471b761b061a75132706410b1a271526152705260524052a251a0515021)) = box30597_4_gram51_run0 := by decide +kernel

private def box30597_4_gram51_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_4_gram51_run0.bind (run row30597Orientation.signs 12 0x60b3b07363b1b761b06173b031b0b37063703170b760b160))).map Grid.toRows)
private def box30597_4_gram51_run32 : Option (Grid 12) := box30597_4_gram51_run32Rows.map Grid.ofRows
private theorem box30597_4_gram51_run32_eq : (box30597_4_gram51_run0.bind (run row30597Orientation.signs 12 0x60b3b07363b1b761b06173b031b0b37063703170b760b160)) = box30597_4_gram51_run32 := by decide +kernel

private theorem box30597_4_gram51_run : box30597_4_gram50_left.bind (run row30597Orientation.signs 44 0x60b3b07363b1b761b06173b031b0b37063703170b760b16073a8b09363519041b370a370537073a891b79764b3214021a32031204076647542755471b761b061a75132706410b1a271526152705260524052a251a0515021) = box30597_4_gram51_run32 :=
  run_from_eq row30597Orientation.signs 32 12 0x60b3b07363b1b761b06173b031b0b37063703170b760b16073a8b09363519041b370a370537073a891b79764b3214021a32031204076647542755471b761b061a75132706410b1a271526152705260524052a251a0515021 box30597_4_gram51_run0_eq (box30597_4_gram51_run32_eq)

def box30597_4_gram51 : Tree 12 := .close 44 0x60b3b07363b1b761b06173b031b0b37063703170b760b16073a8b09363519041b370a370537073a891b79764b3214021a32031204076647542755471b761b061a75132706410b1a271526152705260524052a251a0515021
private theorem box30597_4_gram51_checked : box30597_4_gram51.checkToFrom row30597Orientation.signs (fun _ => false) box30597_4_gram50_left = true :=
  Tree.checkToFrom_close_eq box30597_4_gram51_run (by decide +kernel)

private def box30597_4_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_4_gram50_right.bind (run row30597Orientation.signs 19 0x75a8857181a781a5a78585bab861816080a7b576b761a751b1a2715261527052a251a0515021))).map Grid.toRows)
private def box30597_4_gram52_run0 : Option (Grid 12) := box30597_4_gram52_run0Rows.map Grid.ofRows
private theorem box30597_4_gram52_run0_eq : (box30597_4_gram50_right.bind (run row30597Orientation.signs 19 0x75a8857181a781a5a78585bab861816080a7b576b761a751b1a2715261527052a251a0515021)) = box30597_4_gram52_run0 := by decide +kernel

private theorem box30597_4_gram52_run : box30597_4_gram50_right.bind (run row30597Orientation.signs 19 0x75a8857181a781a5a78585bab861816080a7b576b761a751b1a2715261527052a251a0515021) = box30597_4_gram52_run0 :=
  box30597_4_gram52_run0_eq

def box30597_4_gram52 : Tree 12 := .close 19 0x75a8857181a781a5a78585bab861816080a7b576b761a751b1a2715261527052a251a0515021
private theorem box30597_4_gram52_checked : box30597_4_gram52.checkToFrom row30597Orientation.signs (fun _ => false) box30597_4_gram50_right = true :=
  Tree.checkToFrom_close_eq box30597_4_gram52_run (by decide +kernel)

def box30597_4_gram50 : Tree 12 := .split 0 0x0 1 2 (129959333613594) box30597_4_gram51 box30597_4_gram52
private theorem box30597_4_gram50_checked : box30597_4_gram50.checkToFrom row30597Orientation.signs (fun _ => false) box30597_4_gram49_left = true :=
  Tree.checkToFrom_split_eq box30597_4_gram50_run box30597_4_gram50_left_eq box30597_4_gram50_right_eq box30597_4_gram51_checked box30597_4_gram52_checked

private def box30597_4_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_4_gram49_right.bind (run row30597Orientation.signs 1 0xa751))).map Grid.toRows)
private def box30597_4_gram53_run0 : Option (Grid 12) := box30597_4_gram53_run0Rows.map Grid.ofRows
private theorem box30597_4_gram53_run0_eq : (box30597_4_gram49_right.bind (run row30597Orientation.signs 1 0xa751)) = box30597_4_gram53_run0 := by decide +kernel

private theorem box30597_4_gram53_run : box30597_4_gram49_right.bind (run row30597Orientation.signs 1 0xa751) = box30597_4_gram53_run0 :=
  box30597_4_gram53_run0_eq

private def box30597_4_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_4_gram53_run0 0 0 1 2 (129959333613594) false).map Grid.toRows)
private def box30597_4_gram53_left : Option (Grid 12) := box30597_4_gram53_leftRows.map Grid.ofRows
private theorem box30597_4_gram53_left_eq : splitChild? row30597Orientation.signs box30597_4_gram53_run0 0 0 1 2 (129959333613594) false = box30597_4_gram53_left := by decide +kernel

private def box30597_4_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_4_gram53_run0 0 0 1 2 (129959333613594) true).map Grid.toRows)
private def box30597_4_gram53_right : Option (Grid 12) := box30597_4_gram53_rightRows.map Grid.ofRows
private theorem box30597_4_gram53_right_eq : splitChild? row30597Orientation.signs box30597_4_gram53_run0 0 0 1 2 (129959333613594) true = box30597_4_gram53_right := by decide +kernel

private def box30597_4_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_4_gram53_left.bind (run row30597Orientation.signs 32 0x854343b953b773854385b47584757354b493b573b370537043b973a885a7a78543858475b083b8618061b370a370537085ba73a881a780a781a5a785b475b4a2b861a4218160a32085ba80a7b5765471b861b761b061a7513270816080a7b1a2b0a27152615270526052a251a0515021))).map Grid.toRows)
private def box30597_4_gram54_run0 : Option (Grid 12) := box30597_4_gram54_run0Rows.map Grid.ofRows
private theorem box30597_4_gram54_run0_eq : (box30597_4_gram53_left.bind (run row30597Orientation.signs 32 0x854343b953b773854385b47584757354b493b573b370537043b973a885a7a78543858475b083b8618061b370a370537085ba73a881a780a781a5a785b475b4a2b861a4218160a32085ba80a7b5765471b861b761b061a7513270816080a7b1a2b0a27152615270526052a251a0515021)) = box30597_4_gram54_run0 := by decide +kernel

private def box30597_4_gram54_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_4_gram54_run0.bind (run row30597Orientation.signs 24 0x854343b953b773854385b47584757354b493b573b370537043b973a885a7a78543858475b083b8618061b370a3705370))).map Grid.toRows)
private def box30597_4_gram54_run32 : Option (Grid 12) := box30597_4_gram54_run32Rows.map Grid.ofRows
private theorem box30597_4_gram54_run32_eq : (box30597_4_gram54_run0.bind (run row30597Orientation.signs 24 0x854343b953b773854385b47584757354b493b573b370537043b973a885a7a78543858475b083b8618061b370a3705370)) = box30597_4_gram54_run32 := by decide +kernel

private theorem box30597_4_gram54_run : box30597_4_gram53_left.bind (run row30597Orientation.signs 56 0x854343b953b773854385b47584757354b493b573b370537043b973a885a7a78543858475b083b8618061b370a370537085ba73a881a780a781a5a785b475b4a2b861a4218160a32085ba80a7b5765471b861b761b061a7513270816080a7b1a2b0a27152615270526052a251a0515021) = box30597_4_gram54_run32 :=
  run_from_eq row30597Orientation.signs 32 24 0x854343b953b773854385b47584757354b493b573b370537043b973a885a7a78543858475b083b8618061b370a370537085ba73a881a780a781a5a785b475b4a2b861a4218160a32085ba80a7b5765471b861b761b061a7513270816080a7b1a2b0a27152615270526052a251a0515021 box30597_4_gram54_run0_eq (box30597_4_gram54_run32_eq)

def box30597_4_gram54 : Tree 12 := .close 56 0x854343b953b773854385b47584757354b493b573b370537043b973a885a7a78543858475b083b8618061b370a370537085ba73a881a780a781a5a785b475b4a2b861a4218160a32085ba80a7b5765471b861b761b061a7513270816080a7b1a2b0a27152615270526052a251a0515021
private theorem box30597_4_gram54_checked : box30597_4_gram54.checkToFrom row30597Orientation.signs (fun _ => false) box30597_4_gram53_left = true :=
  Tree.checkToFrom_close_eq box30597_4_gram54_run (by decide +kernel)

private def box30597_4_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_4_gram53_right.bind (run row30597Orientation.signs 23 0xa1858175857185ba81a7b57681a5a785b861816085a780a7b175b761a751b1a27152615270526052a251a0515021))).map Grid.toRows)
private def box30597_4_gram55_run0 : Option (Grid 12) := box30597_4_gram55_run0Rows.map Grid.ofRows
private theorem box30597_4_gram55_run0_eq : (box30597_4_gram53_right.bind (run row30597Orientation.signs 23 0xa1858175857185ba81a7b57681a5a785b861816085a780a7b175b761a751b1a27152615270526052a251a0515021)) = box30597_4_gram55_run0 := by decide +kernel

private theorem box30597_4_gram55_run : box30597_4_gram53_right.bind (run row30597Orientation.signs 23 0xa1858175857185ba81a7b57681a5a785b861816085a780a7b175b761a751b1a27152615270526052a251a0515021) = box30597_4_gram55_run0 :=
  box30597_4_gram55_run0_eq

def box30597_4_gram55 : Tree 12 := .close 23 0xa1858175857185ba81a7b57681a5a785b861816085a780a7b175b761a751b1a27152615270526052a251a0515021
private theorem box30597_4_gram55_checked : box30597_4_gram55.checkToFrom row30597Orientation.signs (fun _ => false) box30597_4_gram53_right = true :=
  Tree.checkToFrom_close_eq box30597_4_gram55_run (by decide +kernel)

def box30597_4_gram53 : Tree 12 := .split 1 0xa751 1 2 (129959333613594) box30597_4_gram54 box30597_4_gram55
private theorem box30597_4_gram53_checked : box30597_4_gram53.checkToFrom row30597Orientation.signs (fun _ => false) box30597_4_gram49_right = true :=
  Tree.checkToFrom_split_eq box30597_4_gram53_run box30597_4_gram53_left_eq box30597_4_gram53_right_eq box30597_4_gram54_checked box30597_4_gram55_checked

def box30597_4_gram49 : Tree 12 := .split 3 0x5471b0627152 1 10 (186127507028337) box30597_4_gram50 box30597_4_gram53
private theorem box30597_4_gram49_checked : box30597_4_gram49.checkToFrom row30597Orientation.signs (fun _ => false) box30597_4_gram48_left = true :=
  Tree.checkToFrom_split_eq box30597_4_gram49_run box30597_4_gram49_left_eq box30597_4_gram49_right_eq box30597_4_gram50_checked box30597_4_gram53_checked

private def box30597_4_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_4_gram48_right.bind (run row30597Orientation.signs 6 0x81a5817585a7a75161757152))).map Grid.toRows)
private def box30597_4_gram56_run0 : Option (Grid 12) := box30597_4_gram56_run0Rows.map Grid.ofRows
private theorem box30597_4_gram56_run0_eq : (box30597_4_gram48_right.bind (run row30597Orientation.signs 6 0x81a5817585a7a75161757152)) = box30597_4_gram56_run0 := by decide +kernel

private theorem box30597_4_gram56_run : box30597_4_gram48_right.bind (run row30597Orientation.signs 6 0x81a5817585a7a75161757152) = box30597_4_gram56_run0 :=
  box30597_4_gram56_run0_eq

private def box30597_4_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_4_gram56_run0 0 0 1 10 (186127507028337) false).map Grid.toRows)
private def box30597_4_gram56_left : Option (Grid 12) := box30597_4_gram56_leftRows.map Grid.ofRows
private theorem box30597_4_gram56_left_eq : splitChild? row30597Orientation.signs box30597_4_gram56_run0 0 0 1 10 (186127507028337) false = box30597_4_gram56_left := by decide +kernel

private def box30597_4_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_4_gram56_run0 0 0 1 10 (186127507028337) true).map Grid.toRows)
private def box30597_4_gram56_right : Option (Grid 12) := box30597_4_gram56_rightRows.map Grid.ofRows
private theorem box30597_4_gram56_right_eq : splitChild? row30597Orientation.signs box30597_4_gram56_run0 0 0 1 10 (186127507028337) true = box30597_4_gram56_right := by decide +kernel

private def box30597_4_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_4_gram56_left.bind (run row30597Orientation.signs 7 0x71a881a5857181a6a675a6b2a751))).map Grid.toRows)
private def box30597_4_gram57_run0 : Option (Grid 12) := box30597_4_gram57_run0Rows.map Grid.ofRows
private theorem box30597_4_gram57_run0_eq : (box30597_4_gram56_left.bind (run row30597Orientation.signs 7 0x71a881a5857181a6a675a6b2a751)) = box30597_4_gram57_run0 := by decide +kernel

private theorem box30597_4_gram57_run : box30597_4_gram56_left.bind (run row30597Orientation.signs 7 0x71a881a5857181a6a675a6b2a751) = box30597_4_gram57_run0 :=
  box30597_4_gram57_run0_eq

def box30597_4_gram57 : Tree 12 := .close 7 0x71a881a5857181a6a675a6b2a751
private theorem box30597_4_gram57_checked : box30597_4_gram57.checkToFrom row30597Orientation.signs (fun _ => false) box30597_4_gram56_left = true :=
  Tree.checkToFrom_close_eq box30597_4_gram57_run (by decide +kernel)

private def box30597_4_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_4_gram56_right.bind (run row30597Orientation.signs 11 0x81a781a5a7858571a75171a885a781a681a5a675a751))).map Grid.toRows)
private def box30597_4_gram58_run0 : Option (Grid 12) := box30597_4_gram58_run0Rows.map Grid.ofRows
private theorem box30597_4_gram58_run0_eq : (box30597_4_gram56_right.bind (run row30597Orientation.signs 11 0x81a781a5a7858571a75171a885a781a681a5a675a751)) = box30597_4_gram58_run0 := by decide +kernel

private theorem box30597_4_gram58_run : box30597_4_gram56_right.bind (run row30597Orientation.signs 11 0x81a781a5a7858571a75171a885a781a681a5a675a751) = box30597_4_gram58_run0 :=
  box30597_4_gram58_run0_eq

def box30597_4_gram58 : Tree 12 := .close 11 0x81a781a5a7858571a75171a885a781a681a5a675a751
private theorem box30597_4_gram58_checked : box30597_4_gram58.checkToFrom row30597Orientation.signs (fun _ => false) box30597_4_gram56_right = true :=
  Tree.checkToFrom_close_eq box30597_4_gram58_run (by decide +kernel)

def box30597_4_gram56 : Tree 12 := .split 6 0x81a5817585a7a75161757152 1 10 (186127507028337) box30597_4_gram57 box30597_4_gram58
private theorem box30597_4_gram56_checked : box30597_4_gram56.checkToFrom row30597Orientation.signs (fun _ => false) box30597_4_gram48_right = true :=
  Tree.checkToFrom_split_eq box30597_4_gram56_run box30597_4_gram56_left_eq box30597_4_gram56_right_eq box30597_4_gram57_checked box30597_4_gram58_checked

def box30597_4_gram48 : Tree 12 := .split 0 0x0 1 2 (146347908043829) box30597_4_gram49 box30597_4_gram56
private theorem box30597_4_gram48_checked : box30597_4_gram48.checkToFrom row30597Orientation.signs (fun _ => false) box30597_4_gram32_right = true :=
  Tree.checkToFrom_split_eq box30597_4_gram48_run box30597_4_gram48_left_eq box30597_4_gram48_right_eq box30597_4_gram49_checked box30597_4_gram56_checked

def box30597_4_gram32 : Tree 12 := .split 1 0x3210 1 10 (166619951383497) box30597_4_gram33 box30597_4_gram48
private theorem box30597_4_gram32_checked : box30597_4_gram32.checkToFrom row30597Orientation.signs (fun _ => false) box30597_4_gram28_right = true :=
  Tree.checkToFrom_split_eq box30597_4_gram32_run box30597_4_gram32_left_eq box30597_4_gram32_right_eq box30597_4_gram33_checked box30597_4_gram48_checked

def box30597_4_gram28 : Tree 12 := .split 2 0xb1a581a5 1 2 (113570759183359) box30597_4_gram29 box30597_4_gram32
theorem box30597_4_gram28_checked : box30597_4_gram28.checkToFrom row30597Orientation.signs (fun _ => false) box30597_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box30597_4_gram28_run box30597_4_gram28_left_eq box30597_4_gram28_right_eq box30597_4_gram29_checked box30597_4_gram32_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
