module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30597Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30597Box06.Bounds

/-! # Gram checks for row 30597 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30597_6_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_6_gram0_right.bind (run row30597Orientation.signs 2 0xb1a581a5))).map Grid.toRows)
private def box30597_6_gram28_run0 : Option (Grid 12) := box30597_6_gram28_run0Rows.map Grid.ofRows
private theorem box30597_6_gram28_run0_eq : (box30597_6_gram0_right.bind (run row30597Orientation.signs 2 0xb1a581a5)) = box30597_6_gram28_run0 := by decide +kernel

private theorem box30597_6_gram28_run : box30597_6_gram0_right.bind (run row30597Orientation.signs 2 0xb1a581a5) = box30597_6_gram28_run0 :=
  box30597_6_gram28_run0_eq

private def box30597_6_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_6_gram28_run0 0 0 1 2 (113341372850453) false).map Grid.toRows)
private def box30597_6_gram28_left : Option (Grid 12) := box30597_6_gram28_leftRows.map Grid.ofRows
private theorem box30597_6_gram28_left_eq : splitChild? row30597Orientation.signs box30597_6_gram28_run0 0 0 1 2 (113341372850453) false = box30597_6_gram28_left := by decide +kernel

private def box30597_6_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_6_gram28_run0 0 0 1 2 (113341372850453) true).map Grid.toRows)
private def box30597_6_gram28_right : Option (Grid 12) := box30597_6_gram28_rightRows.map Grid.ofRows
private theorem box30597_6_gram28_right_eq : splitChild? row30597Orientation.signs box30597_6_gram28_run0 0 0 1 2 (113341372850453) true = box30597_6_gram28_right := by decide +kernel

private def box30597_6_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_6_gram28_left.bind (run row30597Orientation.signs 32 0xb197647542752175967491749764975496715471b7609540914090b7917497647154b093a4b2715261527052605296715471b36140519541632150214021637031609140321090b7b476647542752175917497647154b093b1a2b0a2715261527052605296715471b761b361a05190416321502140216370327031609140321064754275217590759574917497647154b1a2715261527052605254714051954150214021637064754275217596747154715270525471647521757154715254714051502163505320321021757154b0627152605254715021327021757154715270525471217571547152542150212175715464527152547121766175715454717152))).map Grid.toRows)
private def box30597_6_gram29_run0 : Option (Grid 12) := box30597_6_gram29_run0Rows.map Grid.ofRows
private theorem box30597_6_gram29_run0_eq : (box30597_6_gram28_left.bind (run row30597Orientation.signs 32 0xb197647542752175967491749764975496715471b7609540914090b7917497647154b093a4b2715261527052605296715471b36140519541632150214021637031609140321090b7b476647542752175917497647154b093b1a2b0a2715261527052605296715471b761b361a05190416321502140216370327031609140321064754275217590759574917497647154b1a2715261527052605254714051954150214021637064754275217596747154715270525471647521757154715254714051502163505320321021757154b0627152605254715021327021757154715270525471217571547152542150212175715464527152547121766175715454717152)) = box30597_6_gram29_run0 := by decide +kernel

private def box30597_6_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_6_gram29_run0.bind (run row30597Orientation.signs 32 0xb197647542752175967491749764975496715471b7609540914090b7917497647154b093a4b2715261527052605296715471b36140519541632150214021637031609140321090b7b476647542752175917497647154b093b1a2b0a2715261527052605296715471b761b361a05190416321502140216370327031609140321064754275217590759574917497647154b1a2715261527052605254714051954150214021637064754275217596747154715270525471647521757154715254714051))).map Grid.toRows)
private def box30597_6_gram29_run32 : Option (Grid 12) := box30597_6_gram29_run32Rows.map Grid.ofRows
private theorem box30597_6_gram29_run32_eq : (box30597_6_gram29_run0.bind (run row30597Orientation.signs 32 0xb197647542752175967491749764975496715471b7609540914090b7917497647154b093a4b2715261527052605296715471b36140519541632150214021637031609140321090b7b476647542752175917497647154b093b1a2b0a2715261527052605296715471b761b361a05190416321502140216370327031609140321064754275217590759574917497647154b1a2715261527052605254714051954150214021637064754275217596747154715270525471647521757154715254714051)) = box30597_6_gram29_run32 := by decide +kernel

private def box30597_6_gram29_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_6_gram29_run32.bind (run row30597Orientation.signs 32 0xb197647542752175967491749764975496715471b7609540914090b7917497647154b093a4b2715261527052605296715471b36140519541632150214021637031609140321090b7b476647542752175917497647154b093b1a2b0a2715261527052605296715471b761b361a0519041632150214021637032703160914032106475))).map Grid.toRows)
private def box30597_6_gram29_run64 : Option (Grid 12) := box30597_6_gram29_run64Rows.map Grid.ofRows
private theorem box30597_6_gram29_run64_eq : (box30597_6_gram29_run32.bind (run row30597Orientation.signs 32 0xb197647542752175967491749764975496715471b7609540914090b7917497647154b093a4b2715261527052605296715471b36140519541632150214021637031609140321090b7b476647542752175917497647154b093b1a2b0a2715261527052605296715471b761b361a0519041632150214021637032703160914032106475)) = box30597_6_gram29_run64 := by decide +kernel

private def box30597_6_gram29_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_6_gram29_run64.bind (run row30597Orientation.signs 32 0xb197647542752175967491749764975496715471b7609540914090b7917497647154b093a4b2715261527052605296715471b3614051954163215021402163703160))).map Grid.toRows)
private def box30597_6_gram29_run96 : Option (Grid 12) := box30597_6_gram29_run96Rows.map Grid.ofRows
private theorem box30597_6_gram29_run96_eq : (box30597_6_gram29_run64.bind (run row30597Orientation.signs 32 0xb197647542752175967491749764975496715471b7609540914090b7917497647154b093a4b2715261527052605296715471b3614051954163215021402163703160)) = box30597_6_gram29_run96 := by decide +kernel

private def box30597_6_gram29_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_6_gram29_run96.bind (run row30597Orientation.signs 1 0xb197))).map Grid.toRows)
private def box30597_6_gram29_run128 : Option (Grid 12) := box30597_6_gram29_run128Rows.map Grid.ofRows
private theorem box30597_6_gram29_run128_eq : (box30597_6_gram29_run96.bind (run row30597Orientation.signs 1 0xb197)) = box30597_6_gram29_run128 := by decide +kernel

private theorem box30597_6_gram29_run : box30597_6_gram28_left.bind (run row30597Orientation.signs 129 0xb197647542752175967491749764975496715471b7609540914090b7917497647154b093a4b2715261527052605296715471b36140519541632150214021637031609140321090b7b476647542752175917497647154b093b1a2b0a2715261527052605296715471b761b361a05190416321502140216370327031609140321064754275217590759574917497647154b1a2715261527052605254714051954150214021637064754275217596747154715270525471647521757154715254714051502163505320321021757154b0627152605254715021327021757154715270525471217571547152542150212175715464527152547121766175715454717152) = box30597_6_gram29_run128 :=
  run_from_eq row30597Orientation.signs 32 97 0xb197647542752175967491749764975496715471b7609540914090b7917497647154b093a4b2715261527052605296715471b36140519541632150214021637031609140321090b7b476647542752175917497647154b093b1a2b0a2715261527052605296715471b761b361a05190416321502140216370327031609140321064754275217590759574917497647154b1a2715261527052605254714051954150214021637064754275217596747154715270525471647521757154715254714051502163505320321021757154b0627152605254715021327021757154715270525471217571547152542150212175715464527152547121766175715454717152 box30597_6_gram29_run0_eq (run_from_eq row30597Orientation.signs 32 65 0xb197647542752175967491749764975496715471b7609540914090b7917497647154b093a4b2715261527052605296715471b36140519541632150214021637031609140321090b7b476647542752175917497647154b093b1a2b0a2715261527052605296715471b761b361a05190416321502140216370327031609140321064754275217590759574917497647154b1a2715261527052605254714051954150214021637064754275217596747154715270525471647521757154715254714051 box30597_6_gram29_run32_eq (run_from_eq row30597Orientation.signs 32 33 0xb197647542752175967491749764975496715471b7609540914090b7917497647154b093a4b2715261527052605296715471b36140519541632150214021637031609140321090b7b476647542752175917497647154b093b1a2b0a2715261527052605296715471b761b361a0519041632150214021637032703160914032106475 box30597_6_gram29_run64_eq (run_from_eq row30597Orientation.signs 32 1 0xb197647542752175967491749764975496715471b7609540914090b7917497647154b093a4b2715261527052605296715471b3614051954163215021402163703160 box30597_6_gram29_run96_eq (box30597_6_gram29_run128_eq))))

private def box30597_6_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_6_gram29_run128 0 0 1 10 (168693441207855) false).map Grid.toRows)
private def box30597_6_gram29_left : Option (Grid 12) := box30597_6_gram29_leftRows.map Grid.ofRows
private theorem box30597_6_gram29_left_eq : splitChild? row30597Orientation.signs box30597_6_gram29_run128 0 0 1 10 (168693441207855) false = box30597_6_gram29_left := by decide +kernel

private def box30597_6_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_6_gram29_run128 0 0 1 10 (168693441207855) true).map Grid.toRows)
private def box30597_6_gram29_right : Option (Grid 12) := box30597_6_gram29_rightRows.map Grid.ofRows
private theorem box30597_6_gram29_right_eq : splitChild? row30597Orientation.signs box30597_6_gram29_run128 0 0 1 10 (168693441207855) true = box30597_6_gram29_right := by decide +kernel

private def box30597_6_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_6_gram29_left.bind (run row30597Orientation.signs 32 0x964296b192b1b2619241b16091409610921040b990b791b62175b09496749174976497547154b4a2b1a2b0a27152615270526052b761a251a0514051a421502140219540))).map Grid.toRows)
private def box30597_6_gram30_run0 : Option (Grid 12) := box30597_6_gram30_run0Rows.map Grid.ofRows
private theorem box30597_6_gram30_run0_eq : (box30597_6_gram29_left.bind (run row30597Orientation.signs 32 0x964296b192b1b2619241b16091409610921040b990b791b62175b09496749174976497547154b4a2b1a2b0a27152615270526052b761a251a0514051a421502140219540)) = box30597_6_gram30_run0 := by decide +kernel

private def box30597_6_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_6_gram30_run0.bind (run row30597Orientation.signs 2 0x964296b1))).map Grid.toRows)
private def box30597_6_gram30_run32 : Option (Grid 12) := box30597_6_gram30_run32Rows.map Grid.ofRows
private theorem box30597_6_gram30_run32_eq : (box30597_6_gram30_run0.bind (run row30597Orientation.signs 2 0x964296b1)) = box30597_6_gram30_run32 := by decide +kernel

private theorem box30597_6_gram30_run : box30597_6_gram29_left.bind (run row30597Orientation.signs 34 0x964296b192b1b2619241b16091409610921040b990b791b62175b09496749174976497547154b4a2b1a2b0a27152615270526052b761a251a0514051a421502140219540) = box30597_6_gram30_run32 :=
  run_from_eq row30597Orientation.signs 32 2 0x964296b192b1b2619241b16091409610921040b990b791b62175b09496749174976497547154b4a2b1a2b0a27152615270526052b761a251a0514051a421502140219540 box30597_6_gram30_run0_eq (box30597_6_gram30_run32_eq)

def box30597_6_gram30 : Tree 12 := .close 34 0x964296b192b1b2619241b16091409610921040b990b791b62175b09496749174976497547154b4a2b1a2b0a27152615270526052b761a251a0514051a421502140219540
private theorem box30597_6_gram30_checked : box30597_6_gram30.checkToFrom row30597Orientation.signs (fun _ => false) box30597_6_gram29_left = true :=
  Tree.checkToFrom_close_eq box30597_6_gram30_run (by decide +kernel)

private def box30597_6_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_6_gram29_right.bind (run row30597Orientation.signs 32 0x73b973a8a3877395a7549754a354a4b2b4924371b761b3615370b16031609730921073b963b943b973a895b792b790b7b59791b69754b093b4a2b1a2b761b361b06163709640a320961073a895b790b795b691b6b5769274a254b093b1a2b0a2b761b361a751a451a251a051a421a320))).map Grid.toRows)
private def box30597_6_gram31_run0 : Option (Grid 12) := box30597_6_gram31_run0Rows.map Grid.ofRows
private theorem box30597_6_gram31_run0_eq : (box30597_6_gram29_right.bind (run row30597Orientation.signs 32 0x73b973a8a3877395a7549754a354a4b2b4924371b761b3615370b16031609730921073b963b943b973a895b792b790b7b59791b69754b093b4a2b1a2b761b361b06163709640a320961073a895b790b795b691b6b5769274a254b093b1a2b0a2b761b361a751a451a251a051a421a320)) = box30597_6_gram31_run0 := by decide +kernel

private def box30597_6_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_6_gram31_run0.bind (run row30597Orientation.signs 24 0x73b973a8a3877395a7549754a354a4b2b4924371b761b3615370b16031609730921073b963b943b973a895b792b790b7))).map Grid.toRows)
private def box30597_6_gram31_run32 : Option (Grid 12) := box30597_6_gram31_run32Rows.map Grid.ofRows
private theorem box30597_6_gram31_run32_eq : (box30597_6_gram31_run0.bind (run row30597Orientation.signs 24 0x73b973a8a3877395a7549754a354a4b2b4924371b761b3615370b16031609730921073b963b943b973a895b792b790b7)) = box30597_6_gram31_run32 := by decide +kernel

private theorem box30597_6_gram31_run : box30597_6_gram29_right.bind (run row30597Orientation.signs 56 0x73b973a8a3877395a7549754a354a4b2b4924371b761b3615370b16031609730921073b963b943b973a895b792b790b7b59791b69754b093b4a2b1a2b761b361b06163709640a320961073a895b790b795b691b6b5769274a254b093b1a2b0a2b761b361a751a451a251a051a421a320) = box30597_6_gram31_run32 :=
  run_from_eq row30597Orientation.signs 32 24 0x73b973a8a3877395a7549754a354a4b2b4924371b761b3615370b16031609730921073b963b943b973a895b792b790b7b59791b69754b093b4a2b1a2b761b361b06163709640a320961073a895b790b795b691b6b5769274a254b093b1a2b0a2b761b361a751a451a251a051a421a320 box30597_6_gram31_run0_eq (box30597_6_gram31_run32_eq)

def box30597_6_gram31 : Tree 12 := .close 56 0x73b973a8a3877395a7549754a354a4b2b4924371b761b3615370b16031609730921073b963b943b973a895b792b790b7b59791b69754b093b4a2b1a2b761b361b06163709640a320961073a895b790b795b691b6b5769274a254b093b1a2b0a2b761b361a751a451a251a051a421a320
private theorem box30597_6_gram31_checked : box30597_6_gram31.checkToFrom row30597Orientation.signs (fun _ => false) box30597_6_gram29_right = true :=
  Tree.checkToFrom_close_eq box30597_6_gram31_run (by decide +kernel)

def box30597_6_gram29 : Tree 12 := .split 129 0xb197647542752175967491749764975496715471b7609540914090b7917497647154b093a4b2715261527052605296715471b36140519541632150214021637031609140321090b7b476647542752175917497647154b093b1a2b0a2715261527052605296715471b761b361a05190416321502140216370327031609140321064754275217590759574917497647154b1a2715261527052605254714051954150214021637064754275217596747154715270525471647521757154715254714051502163505320321021757154b0627152605254715021327021757154715270525471217571547152542150212175715464527152547121766175715454717152 1 10 (168693441207855) box30597_6_gram30 box30597_6_gram31
private theorem box30597_6_gram29_checked : box30597_6_gram29.checkToFrom row30597Orientation.signs (fun _ => false) box30597_6_gram28_left = true :=
  Tree.checkToFrom_split_eq box30597_6_gram29_run box30597_6_gram29_left_eq box30597_6_gram29_right_eq box30597_6_gram30_checked box30597_6_gram31_checked

private def box30597_6_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_6_gram28_right.bind (run row30597Orientation.signs 1 0x3210))).map Grid.toRows)
private def box30597_6_gram32_run0 : Option (Grid 12) := box30597_6_gram32_run0Rows.map Grid.ofRows
private theorem box30597_6_gram32_run0_eq : (box30597_6_gram28_right.bind (run row30597Orientation.signs 1 0x3210)) = box30597_6_gram32_run0 := by decide +kernel

private theorem box30597_6_gram32_run : box30597_6_gram28_right.bind (run row30597Orientation.signs 1 0x3210) = box30597_6_gram32_run0 :=
  box30597_6_gram32_run0_eq

private def box30597_6_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_6_gram32_run0 0 0 1 10 (168693441207855) false).map Grid.toRows)
private def box30597_6_gram32_left : Option (Grid 12) := box30597_6_gram32_leftRows.map Grid.ofRows
private theorem box30597_6_gram32_left_eq : splitChild? row30597Orientation.signs box30597_6_gram32_run0 0 0 1 10 (168693441207855) false = box30597_6_gram32_left := by decide +kernel

private def box30597_6_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_6_gram32_run0 0 0 1 10 (168693441207855) true).map Grid.toRows)
private def box30597_6_gram32_right : Option (Grid 12) := box30597_6_gram32_rightRows.map Grid.ofRows
private theorem box30597_6_gram32_right_eq : splitChild? row30597Orientation.signs box30597_6_gram32_run0 0 0 1 10 (168693441207855) true = box30597_6_gram32_right := by decide +kernel

private theorem box30597_6_gram33_run : box30597_6_gram32_left.bind (run row30597Orientation.signs 0 0x0) = box30597_6_gram32_left :=
  run_from_zero row30597Orientation.signs 0 box30597_6_gram32_left

private def box30597_6_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_6_gram32_left 0 0 1 2 (145104824928244) false).map Grid.toRows)
private def box30597_6_gram33_left : Option (Grid 12) := box30597_6_gram33_leftRows.map Grid.ofRows
private theorem box30597_6_gram33_left_eq : splitChild? row30597Orientation.signs box30597_6_gram32_left 0 0 1 2 (145104824928244) false = box30597_6_gram33_left := by decide +kernel

private def box30597_6_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_6_gram32_left 0 0 1 2 (145104824928244) true).map Grid.toRows)
private def box30597_6_gram33_right : Option (Grid 12) := box30597_6_gram33_rightRows.map Grid.ofRows
private theorem box30597_6_gram33_right_eq : splitChild? row30597Orientation.signs box30597_6_gram32_left 0 0 1 2 (145104824928244) true = box30597_6_gram33_right := by decide +kernel

private def box30597_6_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_6_gram33_left.bind (run row30597Orientation.signs 4 0x64525471b0627152))).map Grid.toRows)
private def box30597_6_gram34_run0 : Option (Grid 12) := box30597_6_gram34_run0Rows.map Grid.ofRows
private theorem box30597_6_gram34_run0_eq : (box30597_6_gram33_left.bind (run row30597Orientation.signs 4 0x64525471b0627152)) = box30597_6_gram34_run0 := by decide +kernel

private theorem box30597_6_gram34_run : box30597_6_gram33_left.bind (run row30597Orientation.signs 4 0x64525471b0627152) = box30597_6_gram34_run0 :=
  box30597_6_gram34_run0_eq

private def box30597_6_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_6_gram34_run0 0 0 1 10 (149853194568261) false).map Grid.toRows)
private def box30597_6_gram34_left : Option (Grid 12) := box30597_6_gram34_leftRows.map Grid.ofRows
private theorem box30597_6_gram34_left_eq : splitChild? row30597Orientation.signs box30597_6_gram34_run0 0 0 1 10 (149853194568261) false = box30597_6_gram34_left := by decide +kernel

private def box30597_6_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_6_gram34_run0 0 0 1 10 (149853194568261) true).map Grid.toRows)
private def box30597_6_gram34_right : Option (Grid 12) := box30597_6_gram34_rightRows.map Grid.ofRows
private theorem box30597_6_gram34_right_eq : splitChild? row30597Orientation.signs box30597_6_gram34_run0 0 0 1 10 (149853194568261) true = box30597_6_gram34_right := by decide +kernel

private theorem box30597_6_gram35_run : box30597_6_gram34_left.bind (run row30597Orientation.signs 0 0x0) = box30597_6_gram34_left :=
  run_from_zero row30597Orientation.signs 0 box30597_6_gram34_left

private def box30597_6_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_6_gram34_left 0 0 1 2 (129223098889348) false).map Grid.toRows)
private def box30597_6_gram35_left : Option (Grid 12) := box30597_6_gram35_leftRows.map Grid.ofRows
private theorem box30597_6_gram35_left_eq : splitChild? row30597Orientation.signs box30597_6_gram34_left 0 0 1 2 (129223098889348) false = box30597_6_gram35_left := by decide +kernel

private def box30597_6_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_6_gram34_left 0 0 1 2 (129223098889348) true).map Grid.toRows)
private def box30597_6_gram35_right : Option (Grid 12) := box30597_6_gram35_rightRows.map Grid.ofRows
private theorem box30597_6_gram35_right_eq : splitChild? row30597Orientation.signs box30597_6_gram34_left 0 0 1 2 (129223098889348) true = box30597_6_gram35_right := by decide +kernel

private def box30597_6_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_6_gram35_left.bind (run row30597Orientation.signs 32 0x10b6b093b1a2b261b0619041b321b160314040b9b093904143b991b79764b4a2b321312040766475a4715471b761b0613270a475a765b1a27152615270526052a251a6215021))).map Grid.toRows)
private def box30597_6_gram36_run0 : Option (Grid 12) := box30597_6_gram36_run0Rows.map Grid.ofRows
private theorem box30597_6_gram36_run0_eq : (box30597_6_gram35_left.bind (run row30597Orientation.signs 32 0x10b6b093b1a2b261b0619041b321b160314040b9b093904143b991b79764b4a2b321312040766475a4715471b761b0613270a475a765b1a27152615270526052a251a6215021)) = box30597_6_gram36_run0 := by decide +kernel

private def box30597_6_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_6_gram36_run0.bind (run row30597Orientation.signs 3 0x10b6b093b1a2))).map Grid.toRows)
private def box30597_6_gram36_run32 : Option (Grid 12) := box30597_6_gram36_run32Rows.map Grid.ofRows
private theorem box30597_6_gram36_run32_eq : (box30597_6_gram36_run0.bind (run row30597Orientation.signs 3 0x10b6b093b1a2)) = box30597_6_gram36_run32 := by decide +kernel

private theorem box30597_6_gram36_run : box30597_6_gram35_left.bind (run row30597Orientation.signs 35 0x10b6b093b1a2b261b0619041b321b160314040b9b093904143b991b79764b4a2b321312040766475a4715471b761b0613270a475a765b1a27152615270526052a251a6215021) = box30597_6_gram36_run32 :=
  run_from_eq row30597Orientation.signs 32 3 0x10b6b093b1a2b261b0619041b321b160314040b9b093904143b991b79764b4a2b321312040766475a4715471b761b0613270a475a765b1a27152615270526052a251a6215021 box30597_6_gram36_run0_eq (box30597_6_gram36_run32_eq)

def box30597_6_gram36 : Tree 12 := .close 35 0x10b6b093b1a2b261b0619041b321b160314040b9b093904143b991b79764b4a2b321312040766475a4715471b761b0613270a475a765b1a27152615270526052a251a6215021
private theorem box30597_6_gram36_checked : box30597_6_gram36.checkToFrom row30597Orientation.signs (fun _ => false) box30597_6_gram35_left = true :=
  Tree.checkToFrom_close_eq box30597_6_gram36_run (by decide +kernel)

private def box30597_6_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_6_gram35_right.bind (run row30597Orientation.signs 32 0xb760b73073a8b093b061b370a370b16073a8b0939041b321a370317073a891b79764a3213120647554714071b761b061a75132704075b1a27152615270526052a251a05150213210))).map Grid.toRows)
private def box30597_6_gram37_run0 : Option (Grid 12) := box30597_6_gram37_run0Rows.map Grid.ofRows
private theorem box30597_6_gram37_run0_eq : (box30597_6_gram35_right.bind (run row30597Orientation.signs 32 0xb760b73073a8b093b061b370a370b16073a8b0939041b321a370317073a891b79764a3213120647554714071b761b061a75132704075b1a27152615270526052a251a05150213210)) = box30597_6_gram37_run0 := by decide +kernel

private def box30597_6_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_6_gram37_run0.bind (run row30597Orientation.signs 4 0xb760b73073a8b093))).map Grid.toRows)
private def box30597_6_gram37_run32 : Option (Grid 12) := box30597_6_gram37_run32Rows.map Grid.ofRows
private theorem box30597_6_gram37_run32_eq : (box30597_6_gram37_run0.bind (run row30597Orientation.signs 4 0xb760b73073a8b093)) = box30597_6_gram37_run32 := by decide +kernel

private theorem box30597_6_gram37_run : box30597_6_gram35_right.bind (run row30597Orientation.signs 36 0xb760b73073a8b093b061b370a370b16073a8b0939041b321a370317073a891b79764a3213120647554714071b761b061a75132704075b1a27152615270526052a251a05150213210) = box30597_6_gram37_run32 :=
  run_from_eq row30597Orientation.signs 32 4 0xb760b73073a8b093b061b370a370b16073a8b0939041b321a370317073a891b79764a3213120647554714071b761b061a75132704075b1a27152615270526052a251a05150213210 box30597_6_gram37_run0_eq (box30597_6_gram37_run32_eq)

def box30597_6_gram37 : Tree 12 := .close 36 0xb760b73073a8b093b061b370a370b16073a8b0939041b321a370317073a891b79764a3213120647554714071b761b061a75132704075b1a27152615270526052a251a05150213210
private theorem box30597_6_gram37_checked : box30597_6_gram37.checkToFrom row30597Orientation.signs (fun _ => false) box30597_6_gram35_right = true :=
  Tree.checkToFrom_close_eq box30597_6_gram37_run (by decide +kernel)

def box30597_6_gram35 : Tree 12 := .split 0 0x0 1 2 (129223098889348) box30597_6_gram36 box30597_6_gram37
private theorem box30597_6_gram35_checked : box30597_6_gram35.checkToFrom row30597Orientation.signs (fun _ => false) box30597_6_gram34_left = true :=
  Tree.checkToFrom_split_eq box30597_6_gram35_run box30597_6_gram35_left_eq box30597_6_gram35_right_eq box30597_6_gram36_checked box30597_6_gram37_checked

private theorem box30597_6_gram38_run : box30597_6_gram34_right.bind (run row30597Orientation.signs 0 0x0) = box30597_6_gram34_right :=
  run_from_zero row30597Orientation.signs 0 box30597_6_gram34_right

private def box30597_6_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_6_gram34_right 0 0 1 2 (129223098889348) false).map Grid.toRows)
private def box30597_6_gram38_left : Option (Grid 12) := box30597_6_gram38_leftRows.map Grid.ofRows
private theorem box30597_6_gram38_left_eq : splitChild? row30597Orientation.signs box30597_6_gram34_right 0 0 1 2 (129223098889348) false = box30597_6_gram38_left := by decide +kernel

private def box30597_6_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_6_gram34_right 0 0 1 2 (129223098889348) true).map Grid.toRows)
private def box30597_6_gram38_right : Option (Grid 12) := box30597_6_gram38_rightRows.map Grid.ofRows
private theorem box30597_6_gram38_right_eq : splitChild? row30597Orientation.signs box30597_6_gram34_right 0 0 1 2 (129223098889348) true = box30597_6_gram38_right := by decide +kernel

private def box30597_6_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_6_gram38_left.bind (run row30597Orientation.signs 32 0xa0b6b093b370b76073a890b7b0939041b370a37073a891b79764b321a3203120407664755471b761b061a7513270b1a27152615270526052a251a051a6215021))).map Grid.toRows)
private def box30597_6_gram39_run0 : Option (Grid 12) := box30597_6_gram39_run0Rows.map Grid.ofRows
private theorem box30597_6_gram39_run0_eq : (box30597_6_gram38_left.bind (run row30597Orientation.signs 32 0xa0b6b093b370b76073a890b7b0939041b370a37073a891b79764b321a3203120407664755471b761b061a7513270b1a27152615270526052a251a051a6215021)) = box30597_6_gram39_run0 := by decide +kernel

private theorem box30597_6_gram39_run : box30597_6_gram38_left.bind (run row30597Orientation.signs 32 0xa0b6b093b370b76073a890b7b0939041b370a37073a891b79764b321a3203120407664755471b761b061a7513270b1a27152615270526052a251a051a6215021) = box30597_6_gram39_run0 :=
  box30597_6_gram39_run0_eq

def box30597_6_gram39 : Tree 12 := .close 32 0xa0b6b093b370b76073a890b7b0939041b370a37073a891b79764b321a3203120407664755471b761b061a7513270b1a27152615270526052a251a051a6215021
private theorem box30597_6_gram39_checked : box30597_6_gram39.checkToFrom row30597Orientation.signs (fun _ => false) box30597_6_gram38_left = true :=
  Tree.checkToFrom_close_eq box30597_6_gram39_run (by decide +kernel)

private def box30597_6_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_6_gram38_right.bind (run row30597Orientation.signs 32 0xb761b160b73073a8b093b370a37073a890b7b0939041b321a370317073a891b79764a3213120647554714071b761b061a75132704075b1a27152615270526052a251a05150213210))).map Grid.toRows)
private def box30597_6_gram40_run0 : Option (Grid 12) := box30597_6_gram40_run0Rows.map Grid.ofRows
private theorem box30597_6_gram40_run0_eq : (box30597_6_gram38_right.bind (run row30597Orientation.signs 32 0xb761b160b73073a8b093b370a37073a890b7b0939041b321a370317073a891b79764a3213120647554714071b761b061a75132704075b1a27152615270526052a251a05150213210)) = box30597_6_gram40_run0 := by decide +kernel

private def box30597_6_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_6_gram40_run0.bind (run row30597Orientation.signs 4 0xb761b160b73073a8))).map Grid.toRows)
private def box30597_6_gram40_run32 : Option (Grid 12) := box30597_6_gram40_run32Rows.map Grid.ofRows
private theorem box30597_6_gram40_run32_eq : (box30597_6_gram40_run0.bind (run row30597Orientation.signs 4 0xb761b160b73073a8)) = box30597_6_gram40_run32 := by decide +kernel

private theorem box30597_6_gram40_run : box30597_6_gram38_right.bind (run row30597Orientation.signs 36 0xb761b160b73073a8b093b370a37073a890b7b0939041b321a370317073a891b79764a3213120647554714071b761b061a75132704075b1a27152615270526052a251a05150213210) = box30597_6_gram40_run32 :=
  run_from_eq row30597Orientation.signs 32 4 0xb761b160b73073a8b093b370a37073a890b7b0939041b321a370317073a891b79764a3213120647554714071b761b061a75132704075b1a27152615270526052a251a05150213210 box30597_6_gram40_run0_eq (box30597_6_gram40_run32_eq)

def box30597_6_gram40 : Tree 12 := .close 36 0xb761b160b73073a8b093b370a37073a890b7b0939041b321a370317073a891b79764a3213120647554714071b761b061a75132704075b1a27152615270526052a251a05150213210
private theorem box30597_6_gram40_checked : box30597_6_gram40.checkToFrom row30597Orientation.signs (fun _ => false) box30597_6_gram38_right = true :=
  Tree.checkToFrom_close_eq box30597_6_gram40_run (by decide +kernel)

def box30597_6_gram38 : Tree 12 := .split 0 0x0 1 2 (129223098889348) box30597_6_gram39 box30597_6_gram40
private theorem box30597_6_gram38_checked : box30597_6_gram38.checkToFrom row30597Orientation.signs (fun _ => false) box30597_6_gram34_right = true :=
  Tree.checkToFrom_split_eq box30597_6_gram38_run box30597_6_gram38_left_eq box30597_6_gram38_right_eq box30597_6_gram39_checked box30597_6_gram40_checked

def box30597_6_gram34 : Tree 12 := .split 4 0x64525471b0627152 1 10 (149853194568261) box30597_6_gram35 box30597_6_gram38
private theorem box30597_6_gram34_checked : box30597_6_gram34.checkToFrom row30597Orientation.signs (fun _ => false) box30597_6_gram33_left = true :=
  Tree.checkToFrom_split_eq box30597_6_gram34_run box30597_6_gram34_left_eq box30597_6_gram34_right_eq box30597_6_gram35_checked box30597_6_gram38_checked

private def box30597_6_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_6_gram33_right.bind (run row30597Orientation.signs 3 0xb06271523120))).map Grid.toRows)
private def box30597_6_gram41_run0 : Option (Grid 12) := box30597_6_gram41_run0Rows.map Grid.ofRows
private theorem box30597_6_gram41_run0_eq : (box30597_6_gram33_right.bind (run row30597Orientation.signs 3 0xb06271523120)) = box30597_6_gram41_run0 := by decide +kernel

private theorem box30597_6_gram41_run : box30597_6_gram33_right.bind (run row30597Orientation.signs 3 0xb06271523120) = box30597_6_gram41_run0 :=
  box30597_6_gram41_run0_eq

private def box30597_6_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_6_gram41_run0 0 0 1 10 (149853194568261) false).map Grid.toRows)
private def box30597_6_gram41_left : Option (Grid 12) := box30597_6_gram41_leftRows.map Grid.ofRows
private theorem box30597_6_gram41_left_eq : splitChild? row30597Orientation.signs box30597_6_gram41_run0 0 0 1 10 (149853194568261) false = box30597_6_gram41_left := by decide +kernel

private def box30597_6_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_6_gram41_run0 0 0 1 10 (149853194568261) true).map Grid.toRows)
private def box30597_6_gram41_right : Option (Grid 12) := box30597_6_gram41_rightRows.map Grid.ofRows
private theorem box30597_6_gram41_right_eq : splitChild? row30597Orientation.signs box30597_6_gram41_run0 0 0 1 10 (149853194568261) true = box30597_6_gram41_right := by decide +kernel

private theorem box30597_6_gram42_run : box30597_6_gram41_left.bind (run row30597Orientation.signs 0 0x0) = box30597_6_gram41_left :=
  run_from_zero row30597Orientation.signs 0 box30597_6_gram41_left

private def box30597_6_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_6_gram41_left 0 0 1 2 (160986550967140) false).map Grid.toRows)
private def box30597_6_gram42_left : Option (Grid 12) := box30597_6_gram42_leftRows.map Grid.ofRows
private theorem box30597_6_gram42_left_eq : splitChild? row30597Orientation.signs box30597_6_gram41_left 0 0 1 2 (160986550967140) false = box30597_6_gram42_left := by decide +kernel

private def box30597_6_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_6_gram41_left 0 0 1 2 (160986550967140) true).map Grid.toRows)
private def box30597_6_gram42_right : Option (Grid 12) := box30597_6_gram42_rightRows.map Grid.ofRows
private theorem box30597_6_gram42_right_eq : splitChild? row30597Orientation.signs box30597_6_gram41_left 0 0 1 2 (160986550967140) true = box30597_6_gram42_right := by decide +kernel

private def box30597_6_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_6_gram42_left.bind (run row30597Orientation.signs 32 0xa0b6a675b083b371b861317073a8a785a37085ba7354b8718061537081a781757354a061537085a7b57673545471b761a751a65153705310b1a27152615270526052a251a0515021))).map Grid.toRows)
private def box30597_6_gram43_run0 : Option (Grid 12) := box30597_6_gram43_run0Rows.map Grid.ofRows
private theorem box30597_6_gram43_run0_eq : (box30597_6_gram42_left.bind (run row30597Orientation.signs 32 0xa0b6a675b083b371b861317073a8a785a37085ba7354b8718061537081a781757354a061537085a7b57673545471b761a751a65153705310b1a27152615270526052a251a0515021)) = box30597_6_gram43_run0 := by decide +kernel

private def box30597_6_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_6_gram43_run0.bind (run row30597Orientation.signs 4 0xa0b6a675b083b371))).map Grid.toRows)
private def box30597_6_gram43_run32 : Option (Grid 12) := box30597_6_gram43_run32Rows.map Grid.ofRows
private theorem box30597_6_gram43_run32_eq : (box30597_6_gram43_run0.bind (run row30597Orientation.signs 4 0xa0b6a675b083b371)) = box30597_6_gram43_run32 := by decide +kernel

private theorem box30597_6_gram43_run : box30597_6_gram42_left.bind (run row30597Orientation.signs 36 0xa0b6a675b083b371b861317073a8a785a37085ba7354b8718061537081a781757354a061537085a7b57673545471b761a751a65153705310b1a27152615270526052a251a0515021) = box30597_6_gram43_run32 :=
  run_from_eq row30597Orientation.signs 32 4 0xa0b6a675b083b371b861317073a8a785a37085ba7354b8718061537081a781757354a061537085a7b57673545471b761a751a65153705310b1a27152615270526052a251a0515021 box30597_6_gram43_run0_eq (box30597_6_gram43_run32_eq)

def box30597_6_gram43 : Tree 12 := .close 36 0xa0b6a675b083b371b861317073a8a785a37085ba7354b8718061537081a781757354a061537085a7b57673545471b761a751a65153705310b1a27152615270526052a251a0515021
private theorem box30597_6_gram43_checked : box30597_6_gram43.checkToFrom row30597Orientation.signs (fun _ => false) box30597_6_gram42_left = true :=
  Tree.checkToFrom_close_eq box30597_6_gram43_run (by decide +kernel)

private def box30597_6_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_6_gram42_right.bind (run row30597Orientation.signs 8 0x71a881a5857181a7817585a7a7517152))).map Grid.toRows)
private def box30597_6_gram44_run0 : Option (Grid 12) := box30597_6_gram44_run0Rows.map Grid.ofRows
private theorem box30597_6_gram44_run0_eq : (box30597_6_gram42_right.bind (run row30597Orientation.signs 8 0x71a881a5857181a7817585a7a7517152)) = box30597_6_gram44_run0 := by decide +kernel

private theorem box30597_6_gram44_run : box30597_6_gram42_right.bind (run row30597Orientation.signs 8 0x71a881a5857181a7817585a7a7517152) = box30597_6_gram44_run0 :=
  box30597_6_gram44_run0_eq

def box30597_6_gram44 : Tree 12 := .close 8 0x71a881a5857181a7817585a7a7517152
private theorem box30597_6_gram44_checked : box30597_6_gram44.checkToFrom row30597Orientation.signs (fun _ => false) box30597_6_gram42_right = true :=
  Tree.checkToFrom_close_eq box30597_6_gram44_run (by decide +kernel)

def box30597_6_gram42 : Tree 12 := .split 0 0x0 1 2 (160986550967140) box30597_6_gram43 box30597_6_gram44
private theorem box30597_6_gram42_checked : box30597_6_gram42.checkToFrom row30597Orientation.signs (fun _ => false) box30597_6_gram41_left = true :=
  Tree.checkToFrom_split_eq box30597_6_gram42_run box30597_6_gram42_left_eq box30597_6_gram42_right_eq box30597_6_gram43_checked box30597_6_gram44_checked

private def box30597_6_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_6_gram41_right.bind (run row30597Orientation.signs 4 0x817585a781a5a751))).map Grid.toRows)
private def box30597_6_gram45_run0 : Option (Grid 12) := box30597_6_gram45_run0Rows.map Grid.ofRows
private theorem box30597_6_gram45_run0_eq : (box30597_6_gram41_right.bind (run row30597Orientation.signs 4 0x817585a781a5a751)) = box30597_6_gram45_run0 := by decide +kernel

private theorem box30597_6_gram45_run : box30597_6_gram41_right.bind (run row30597Orientation.signs 4 0x817585a781a5a751) = box30597_6_gram45_run0 :=
  box30597_6_gram45_run0_eq

private def box30597_6_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_6_gram45_run0 0 0 1 2 (160986550967140) false).map Grid.toRows)
private def box30597_6_gram45_left : Option (Grid 12) := box30597_6_gram45_leftRows.map Grid.ofRows
private theorem box30597_6_gram45_left_eq : splitChild? row30597Orientation.signs box30597_6_gram45_run0 0 0 1 2 (160986550967140) false = box30597_6_gram45_left := by decide +kernel

private def box30597_6_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_6_gram45_run0 0 0 1 2 (160986550967140) true).map Grid.toRows)
private def box30597_6_gram45_right : Option (Grid 12) := box30597_6_gram45_rightRows.map Grid.ofRows
private theorem box30597_6_gram45_right_eq : splitChild? row30597Orientation.signs box30597_6_gram45_run0 0 0 1 2 (160986550967140) true = box30597_6_gram45_right := by decide +kernel

private def box30597_6_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_6_gram45_left.bind (run row30597Orientation.signs 23 0x71a881a5857181a7a785812085ba80a780a6b576a675b871b761a7518075b1a27152615270526052a251a0515021))).map Grid.toRows)
private def box30597_6_gram46_run0 : Option (Grid 12) := box30597_6_gram46_run0Rows.map Grid.ofRows
private theorem box30597_6_gram46_run0_eq : (box30597_6_gram45_left.bind (run row30597Orientation.signs 23 0x71a881a5857181a7a785812085ba80a780a6b576a675b871b761a7518075b1a27152615270526052a251a0515021)) = box30597_6_gram46_run0 := by decide +kernel

private theorem box30597_6_gram46_run : box30597_6_gram45_left.bind (run row30597Orientation.signs 23 0x71a881a5857181a7a785812085ba80a780a6b576a675b871b761a7518075b1a27152615270526052a251a0515021) = box30597_6_gram46_run0 :=
  box30597_6_gram46_run0_eq

def box30597_6_gram46 : Tree 12 := .close 23 0x71a881a5857181a7a785812085ba80a780a6b576a675b871b761a7518075b1a27152615270526052a251a0515021
private theorem box30597_6_gram46_checked : box30597_6_gram46.checkToFrom row30597Orientation.signs (fun _ => false) box30597_6_gram45_left = true :=
  Tree.checkToFrom_close_eq box30597_6_gram46_run (by decide +kernel)

private def box30597_6_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_6_gram45_right.bind (run row30597Orientation.signs 8 0xa18781a681a5a6758571a75181757152))).map Grid.toRows)
private def box30597_6_gram47_run0 : Option (Grid 12) := box30597_6_gram47_run0Rows.map Grid.ofRows
private theorem box30597_6_gram47_run0_eq : (box30597_6_gram45_right.bind (run row30597Orientation.signs 8 0xa18781a681a5a6758571a75181757152)) = box30597_6_gram47_run0 := by decide +kernel

private theorem box30597_6_gram47_run : box30597_6_gram45_right.bind (run row30597Orientation.signs 8 0xa18781a681a5a6758571a75181757152) = box30597_6_gram47_run0 :=
  box30597_6_gram47_run0_eq

def box30597_6_gram47 : Tree 12 := .close 8 0xa18781a681a5a6758571a75181757152
private theorem box30597_6_gram47_checked : box30597_6_gram47.checkToFrom row30597Orientation.signs (fun _ => false) box30597_6_gram45_right = true :=
  Tree.checkToFrom_close_eq box30597_6_gram47_run (by decide +kernel)

def box30597_6_gram45 : Tree 12 := .split 4 0x817585a781a5a751 1 2 (160986550967140) box30597_6_gram46 box30597_6_gram47
private theorem box30597_6_gram45_checked : box30597_6_gram45.checkToFrom row30597Orientation.signs (fun _ => false) box30597_6_gram41_right = true :=
  Tree.checkToFrom_split_eq box30597_6_gram45_run box30597_6_gram45_left_eq box30597_6_gram45_right_eq box30597_6_gram46_checked box30597_6_gram47_checked

def box30597_6_gram41 : Tree 12 := .split 3 0xb06271523120 1 10 (149853194568261) box30597_6_gram42 box30597_6_gram45
private theorem box30597_6_gram41_checked : box30597_6_gram41.checkToFrom row30597Orientation.signs (fun _ => false) box30597_6_gram33_right = true :=
  Tree.checkToFrom_split_eq box30597_6_gram41_run box30597_6_gram41_left_eq box30597_6_gram41_right_eq box30597_6_gram42_checked box30597_6_gram45_checked

def box30597_6_gram33 : Tree 12 := .split 0 0x0 1 2 (145104824928244) box30597_6_gram34 box30597_6_gram41
private theorem box30597_6_gram33_checked : box30597_6_gram33.checkToFrom row30597Orientation.signs (fun _ => false) box30597_6_gram32_left = true :=
  Tree.checkToFrom_split_eq box30597_6_gram33_run box30597_6_gram33_left_eq box30597_6_gram33_right_eq box30597_6_gram34_checked box30597_6_gram41_checked

private theorem box30597_6_gram48_run : box30597_6_gram32_right.bind (run row30597Orientation.signs 0 0x0) = box30597_6_gram32_right :=
  run_from_zero row30597Orientation.signs 0 box30597_6_gram32_right

private def box30597_6_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_6_gram32_right 0 0 1 2 (145104824928244) false).map Grid.toRows)
private def box30597_6_gram48_left : Option (Grid 12) := box30597_6_gram48_leftRows.map Grid.ofRows
private theorem box30597_6_gram48_left_eq : splitChild? row30597Orientation.signs box30597_6_gram32_right 0 0 1 2 (145104824928244) false = box30597_6_gram48_left := by decide +kernel

private def box30597_6_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_6_gram32_right 0 0 1 2 (145104824928244) true).map Grid.toRows)
private def box30597_6_gram48_right : Option (Grid 12) := box30597_6_gram48_rightRows.map Grid.ofRows
private theorem box30597_6_gram48_right_eq : splitChild? row30597Orientation.signs box30597_6_gram32_right 0 0 1 2 (145104824928244) true = box30597_6_gram48_right := by decide +kernel

private def box30597_6_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_6_gram48_left.bind (run row30597Orientation.signs 4 0x5471b06271526152))).map Grid.toRows)
private def box30597_6_gram49_run0 : Option (Grid 12) := box30597_6_gram49_run0Rows.map Grid.ofRows
private theorem box30597_6_gram49_run0_eq : (box30597_6_gram48_left.bind (run row30597Orientation.signs 4 0x5471b06271526152)) = box30597_6_gram49_run0 := by decide +kernel

private theorem box30597_6_gram49_run : box30597_6_gram48_left.bind (run row30597Orientation.signs 4 0x5471b06271526152) = box30597_6_gram49_run0 :=
  box30597_6_gram49_run0_eq

private def box30597_6_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_6_gram49_run0 0 0 1 10 (187533687847449) false).map Grid.toRows)
private def box30597_6_gram49_left : Option (Grid 12) := box30597_6_gram49_leftRows.map Grid.ofRows
private theorem box30597_6_gram49_left_eq : splitChild? row30597Orientation.signs box30597_6_gram49_run0 0 0 1 10 (187533687847449) false = box30597_6_gram49_left := by decide +kernel

private def box30597_6_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_6_gram49_run0 0 0 1 10 (187533687847449) true).map Grid.toRows)
private def box30597_6_gram49_right : Option (Grid 12) := box30597_6_gram49_rightRows.map Grid.ofRows
private theorem box30597_6_gram49_right_eq : splitChild? row30597Orientation.signs box30597_6_gram49_run0 0 0 1 10 (187533687847449) true = box30597_6_gram49_right := by decide +kernel

private theorem box30597_6_gram50_run : box30597_6_gram49_left.bind (run row30597Orientation.signs 0 0x0) = box30597_6_gram49_left :=
  run_from_zero row30597Orientation.signs 0 box30597_6_gram49_left

private def box30597_6_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_6_gram49_left 0 0 1 2 (129223098889348) false).map Grid.toRows)
private def box30597_6_gram50_left : Option (Grid 12) := box30597_6_gram50_leftRows.map Grid.ofRows
private theorem box30597_6_gram50_left_eq : splitChild? row30597Orientation.signs box30597_6_gram49_left 0 0 1 2 (129223098889348) false = box30597_6_gram50_left := by decide +kernel

private def box30597_6_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_6_gram49_left 0 0 1 2 (129223098889348) true).map Grid.toRows)
private def box30597_6_gram50_right : Option (Grid 12) := box30597_6_gram50_rightRows.map Grid.ofRows
private theorem box30597_6_gram50_right_eq : splitChild? row30597Orientation.signs box30597_6_gram49_left 0 0 1 2 (129223098889348) true = box30597_6_gram50_right := by decide +kernel

private def box30597_6_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_6_gram50_left.bind (run row30597Orientation.signs 32 0x706360a263b1a261a061a6b0b160316073a8a0b6b09363b1b370a37063703170b16073a890b7b09363519041b370a370537073a891b79764b3214021a3203120647542755471b761b061a751327064104075b1a27152615270526052a251a051a6215021))).map Grid.toRows)
private def box30597_6_gram51_run0 : Option (Grid 12) := box30597_6_gram51_run0Rows.map Grid.ofRows
private theorem box30597_6_gram51_run0_eq : (box30597_6_gram50_left.bind (run row30597Orientation.signs 32 0x706360a263b1a261a061a6b0b160316073a8a0b6b09363b1b370a37063703170b16073a890b7b09363519041b370a370537073a891b79764b3214021a3203120647542755471b761b061a751327064104075b1a27152615270526052a251a051a6215021)) = box30597_6_gram51_run0 := by decide +kernel

private def box30597_6_gram51_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_6_gram51_run0.bind (run row30597Orientation.signs 18 0x706360a263b1a261a061a6b0b160316073a8a0b6b09363b1b370a37063703170b16073a8))).map Grid.toRows)
private def box30597_6_gram51_run32 : Option (Grid 12) := box30597_6_gram51_run32Rows.map Grid.ofRows
private theorem box30597_6_gram51_run32_eq : (box30597_6_gram51_run0.bind (run row30597Orientation.signs 18 0x706360a263b1a261a061a6b0b160316073a8a0b6b09363b1b370a37063703170b16073a8)) = box30597_6_gram51_run32 := by decide +kernel

private theorem box30597_6_gram51_run : box30597_6_gram50_left.bind (run row30597Orientation.signs 50 0x706360a263b1a261a061a6b0b160316073a8a0b6b09363b1b370a37063703170b16073a890b7b09363519041b370a370537073a891b79764b3214021a3203120647542755471b761b061a751327064104075b1a27152615270526052a251a051a6215021) = box30597_6_gram51_run32 :=
  run_from_eq row30597Orientation.signs 32 18 0x706360a263b1a261a061a6b0b160316073a8a0b6b09363b1b370a37063703170b16073a890b7b09363519041b370a370537073a891b79764b3214021a3203120647542755471b761b061a751327064104075b1a27152615270526052a251a051a6215021 box30597_6_gram51_run0_eq (box30597_6_gram51_run32_eq)

def box30597_6_gram51 : Tree 12 := .close 50 0x706360a263b1a261a061a6b0b160316073a8a0b6b09363b1b370a37063703170b16073a890b7b09363519041b370a370537073a891b79764b3214021a3203120647542755471b761b061a751327064104075b1a27152615270526052a251a051a6215021
private theorem box30597_6_gram51_checked : box30597_6_gram51.checkToFrom row30597Orientation.signs (fun _ => false) box30597_6_gram50_left = true :=
  Tree.checkToFrom_close_eq box30597_6_gram51_run (by decide +kernel)

private def box30597_6_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_6_gram50_right.bind (run row30597Orientation.signs 32 0xb083b872b072b861b7618061b370b160b73073a881a7a785b0838671b8618061b370a37073a885a781a781a5a785a37085ba82ba7354b861b32153708160312080a7b57673545471b761b061a751537032705310b1a2b0a27152615270526052a251a05150213120))).map Grid.toRows)
private def box30597_6_gram52_run0 : Option (Grid 12) := box30597_6_gram52_run0Rows.map Grid.ofRows
private theorem box30597_6_gram52_run0_eq : (box30597_6_gram50_right.bind (run row30597Orientation.signs 32 0xb083b872b072b861b7618061b370b160b73073a881a7a785b0838671b8618061b370a37073a885a781a781a5a785a37085ba82ba7354b861b32153708160312080a7b57673545471b761b061a751537032705310b1a2b0a27152615270526052a251a05150213120)) = box30597_6_gram52_run0 := by decide +kernel

private def box30597_6_gram52_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_6_gram52_run0.bind (run row30597Orientation.signs 20 0xb083b872b072b861b7618061b370b160b73073a881a7a785b0838671b8618061b370a37073a885a7))).map Grid.toRows)
private def box30597_6_gram52_run32 : Option (Grid 12) := box30597_6_gram52_run32Rows.map Grid.ofRows
private theorem box30597_6_gram52_run32_eq : (box30597_6_gram52_run0.bind (run row30597Orientation.signs 20 0xb083b872b072b861b7618061b370b160b73073a881a7a785b0838671b8618061b370a37073a885a7)) = box30597_6_gram52_run32 := by decide +kernel

private theorem box30597_6_gram52_run : box30597_6_gram50_right.bind (run row30597Orientation.signs 52 0xb083b872b072b861b7618061b370b160b73073a881a7a785b0838671b8618061b370a37073a885a781a781a5a785a37085ba82ba7354b861b32153708160312080a7b57673545471b761b061a751537032705310b1a2b0a27152615270526052a251a05150213120) = box30597_6_gram52_run32 :=
  run_from_eq row30597Orientation.signs 32 20 0xb083b872b072b861b7618061b370b160b73073a881a7a785b0838671b8618061b370a37073a885a781a781a5a785a37085ba82ba7354b861b32153708160312080a7b57673545471b761b061a751537032705310b1a2b0a27152615270526052a251a05150213120 box30597_6_gram52_run0_eq (box30597_6_gram52_run32_eq)

def box30597_6_gram52 : Tree 12 := .close 52 0xb083b872b072b861b7618061b370b160b73073a881a7a785b0838671b8618061b370a37073a885a781a781a5a785a37085ba82ba7354b861b32153708160312080a7b57673545471b761b061a751537032705310b1a2b0a27152615270526052a251a05150213120
private theorem box30597_6_gram52_checked : box30597_6_gram52.checkToFrom row30597Orientation.signs (fun _ => false) box30597_6_gram50_right = true :=
  Tree.checkToFrom_close_eq box30597_6_gram52_run (by decide +kernel)

def box30597_6_gram50 : Tree 12 := .split 0 0x0 1 2 (129223098889348) box30597_6_gram51 box30597_6_gram52
private theorem box30597_6_gram50_checked : box30597_6_gram50.checkToFrom row30597Orientation.signs (fun _ => false) box30597_6_gram49_left = true :=
  Tree.checkToFrom_split_eq box30597_6_gram50_run box30597_6_gram50_left_eq box30597_6_gram50_right_eq box30597_6_gram51_checked box30597_6_gram52_checked

private def box30597_6_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_6_gram49_right.bind (run row30597Orientation.signs 4 0xb572b761b1a2a451))).map Grid.toRows)
private def box30597_6_gram53_run0 : Option (Grid 12) := box30597_6_gram53_run0Rows.map Grid.ofRows
private theorem box30597_6_gram53_run0_eq : (box30597_6_gram49_right.bind (run row30597Orientation.signs 4 0xb572b761b1a2a451)) = box30597_6_gram53_run0 := by decide +kernel

private theorem box30597_6_gram53_run : box30597_6_gram49_right.bind (run row30597Orientation.signs 4 0xb572b761b1a2a451) = box30597_6_gram53_run0 :=
  box30597_6_gram53_run0_eq

private def box30597_6_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_6_gram53_run0 0 0 1 2 (129223098889348) false).map Grid.toRows)
private def box30597_6_gram53_left : Option (Grid 12) := box30597_6_gram53_leftRows.map Grid.ofRows
private theorem box30597_6_gram53_left_eq : splitChild? row30597Orientation.signs box30597_6_gram53_run0 0 0 1 2 (129223098889348) false = box30597_6_gram53_left := by decide +kernel

private def box30597_6_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_6_gram53_run0 0 0 1 2 (129223098889348) true).map Grid.toRows)
private def box30597_6_gram53_right : Option (Grid 12) := box30597_6_gram53_rightRows.map Grid.ofRows
private theorem box30597_6_gram53_right_eq : splitChild? row30597Orientation.signs box30597_6_gram53_run0 0 0 1 2 (129223098889348) true = box30597_6_gram53_right := by decide +kernel

private def box30597_6_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_6_gram53_left.bind (run row30597Orientation.signs 32 0x875385435372437173b032b0b2a0b3705370b7603160312085ba63b943b973a832b7a387b8a5b4758475967470b3b493b0738453b86173b0b370a37053703270b760b560b160973085ba43b973a890b781a5a785438584758175b093b861b370a37073a890b785a781a7a785907595749764a370537085ba73a896b7a785b4759764b4a2b86195418160a32085ba80a7b57664755471b861b761b061a7513270816064104075b1a2b0a27152615270526052a251a0515021))).map Grid.toRows)
private def box30597_6_gram54_run0 : Option (Grid 12) := box30597_6_gram54_run0Rows.map Grid.ofRows
private theorem box30597_6_gram54_run0_eq : (box30597_6_gram53_left.bind (run row30597Orientation.signs 32 0x875385435372437173b032b0b2a0b3705370b7603160312085ba63b943b973a832b7a387b8a5b4758475967470b3b493b0738453b86173b0b370a37053703270b760b560b160973085ba43b973a890b781a5a785438584758175b093b861b370a37073a890b785a781a7a785907595749764a370537085ba73a896b7a785b4759764b4a2b86195418160a32085ba80a7b57664755471b861b761b061a7513270816064104075b1a2b0a27152615270526052a251a0515021)) = box30597_6_gram54_run0 := by decide +kernel

private def box30597_6_gram54_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_6_gram54_run0.bind (run row30597Orientation.signs 32 0x875385435372437173b032b0b2a0b3705370b7603160312085ba63b943b973a832b7a387b8a5b4758475967470b3b493b0738453b86173b0b370a37053703270b760b560b160973085ba43b973a890b781a5a785438584758175b093b861b370a37073a890b785a781a7a785907595749764a370537085ba))).map Grid.toRows)
private def box30597_6_gram54_run32 : Option (Grid 12) := box30597_6_gram54_run32Rows.map Grid.ofRows
private theorem box30597_6_gram54_run32_eq : (box30597_6_gram54_run0.bind (run row30597Orientation.signs 32 0x875385435372437173b032b0b2a0b3705370b7603160312085ba63b943b973a832b7a387b8a5b4758475967470b3b493b0738453b86173b0b370a37053703270b760b560b160973085ba43b973a890b781a5a785438584758175b093b861b370a37073a890b785a781a7a785907595749764a370537085ba)) = box30597_6_gram54_run32 := by decide +kernel

private def box30597_6_gram54_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_6_gram54_run32.bind (run row30597Orientation.signs 28 0x875385435372437173b032b0b2a0b3705370b7603160312085ba63b943b973a832b7a387b8a5b4758475967470b3b493b0738453b86173b0))).map Grid.toRows)
private def box30597_6_gram54_run64 : Option (Grid 12) := box30597_6_gram54_run64Rows.map Grid.ofRows
private theorem box30597_6_gram54_run64_eq : (box30597_6_gram54_run32.bind (run row30597Orientation.signs 28 0x875385435372437173b032b0b2a0b3705370b7603160312085ba63b943b973a832b7a387b8a5b4758475967470b3b493b0738453b86173b0)) = box30597_6_gram54_run64 := by decide +kernel

private theorem box30597_6_gram54_run : box30597_6_gram53_left.bind (run row30597Orientation.signs 92 0x875385435372437173b032b0b2a0b3705370b7603160312085ba63b943b973a832b7a387b8a5b4758475967470b3b493b0738453b86173b0b370a37053703270b760b560b160973085ba43b973a890b781a5a785438584758175b093b861b370a37073a890b785a781a7a785907595749764a370537085ba73a896b7a785b4759764b4a2b86195418160a32085ba80a7b57664755471b861b761b061a7513270816064104075b1a2b0a27152615270526052a251a0515021) = box30597_6_gram54_run64 :=
  run_from_eq row30597Orientation.signs 32 60 0x875385435372437173b032b0b2a0b3705370b7603160312085ba63b943b973a832b7a387b8a5b4758475967470b3b493b0738453b86173b0b370a37053703270b760b560b160973085ba43b973a890b781a5a785438584758175b093b861b370a37073a890b785a781a7a785907595749764a370537085ba73a896b7a785b4759764b4a2b86195418160a32085ba80a7b57664755471b861b761b061a7513270816064104075b1a2b0a27152615270526052a251a0515021 box30597_6_gram54_run0_eq (run_from_eq row30597Orientation.signs 32 28 0x875385435372437173b032b0b2a0b3705370b7603160312085ba63b943b973a832b7a387b8a5b4758475967470b3b493b0738453b86173b0b370a37053703270b760b560b160973085ba43b973a890b781a5a785438584758175b093b861b370a37073a890b785a781a7a785907595749764a370537085ba box30597_6_gram54_run32_eq (box30597_6_gram54_run64_eq))

def box30597_6_gram54 : Tree 12 := .close 92 0x875385435372437173b032b0b2a0b3705370b7603160312085ba63b943b973a832b7a387b8a5b4758475967470b3b493b0738453b86173b0b370a37053703270b760b560b160973085ba43b973a890b781a5a785438584758175b093b861b370a37073a890b785a781a7a785907595749764a370537085ba73a896b7a785b4759764b4a2b86195418160a32085ba80a7b57664755471b861b761b061a7513270816064104075b1a2b0a27152615270526052a251a0515021
private theorem box30597_6_gram54_checked : box30597_6_gram54.checkToFrom row30597Orientation.signs (fun _ => false) box30597_6_gram53_left = true :=
  Tree.checkToFrom_close_eq box30597_6_gram54_run (by decide +kernel)

private def box30597_6_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_6_gram53_right.bind (run row30597Orientation.signs 25 0x81a58175857185ba81a781a5a785b861816085ba80a7b571b861b761a7518160b175b1a27152615270526052a251a0515021))).map Grid.toRows)
private def box30597_6_gram55_run0 : Option (Grid 12) := box30597_6_gram55_run0Rows.map Grid.ofRows
private theorem box30597_6_gram55_run0_eq : (box30597_6_gram53_right.bind (run row30597Orientation.signs 25 0x81a58175857185ba81a781a5a785b861816085ba80a7b571b861b761a7518160b175b1a27152615270526052a251a0515021)) = box30597_6_gram55_run0 := by decide +kernel

private theorem box30597_6_gram55_run : box30597_6_gram53_right.bind (run row30597Orientation.signs 25 0x81a58175857185ba81a781a5a785b861816085ba80a7b571b861b761a7518160b175b1a27152615270526052a251a0515021) = box30597_6_gram55_run0 :=
  box30597_6_gram55_run0_eq

def box30597_6_gram55 : Tree 12 := .close 25 0x81a58175857185ba81a781a5a785b861816085ba80a7b571b861b761a7518160b175b1a27152615270526052a251a0515021
private theorem box30597_6_gram55_checked : box30597_6_gram55.checkToFrom row30597Orientation.signs (fun _ => false) box30597_6_gram53_right = true :=
  Tree.checkToFrom_close_eq box30597_6_gram55_run (by decide +kernel)

def box30597_6_gram53 : Tree 12 := .split 4 0xb572b761b1a2a451 1 2 (129223098889348) box30597_6_gram54 box30597_6_gram55
private theorem box30597_6_gram53_checked : box30597_6_gram53.checkToFrom row30597Orientation.signs (fun _ => false) box30597_6_gram49_right = true :=
  Tree.checkToFrom_split_eq box30597_6_gram53_run box30597_6_gram53_left_eq box30597_6_gram53_right_eq box30597_6_gram54_checked box30597_6_gram55_checked

def box30597_6_gram49 : Tree 12 := .split 4 0x5471b06271526152 1 10 (187533687847449) box30597_6_gram50 box30597_6_gram53
private theorem box30597_6_gram49_checked : box30597_6_gram49.checkToFrom row30597Orientation.signs (fun _ => false) box30597_6_gram48_left = true :=
  Tree.checkToFrom_split_eq box30597_6_gram49_run box30597_6_gram49_left_eq box30597_6_gram49_right_eq box30597_6_gram50_checked box30597_6_gram53_checked

private def box30597_6_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_6_gram48_right.bind (run row30597Orientation.signs 10 0xb1758175b571b76185a7a7516175b1a2b1627152))).map Grid.toRows)
private def box30597_6_gram56_run0 : Option (Grid 12) := box30597_6_gram56_run0Rows.map Grid.ofRows
private theorem box30597_6_gram56_run0_eq : (box30597_6_gram48_right.bind (run row30597Orientation.signs 10 0xb1758175b571b76185a7a7516175b1a2b1627152)) = box30597_6_gram56_run0 := by decide +kernel

private theorem box30597_6_gram56_run : box30597_6_gram48_right.bind (run row30597Orientation.signs 10 0xb1758175b571b76185a7a7516175b1a2b1627152) = box30597_6_gram56_run0 :=
  box30597_6_gram56_run0_eq

private def box30597_6_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_6_gram56_run0 0 0 1 10 (187533687847449) false).map Grid.toRows)
private def box30597_6_gram56_left : Option (Grid 12) := box30597_6_gram56_leftRows.map Grid.ofRows
private theorem box30597_6_gram56_left_eq : splitChild? row30597Orientation.signs box30597_6_gram56_run0 0 0 1 10 (187533687847449) false = box30597_6_gram56_left := by decide +kernel

private def box30597_6_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_6_gram56_run0 0 0 1 10 (187533687847449) true).map Grid.toRows)
private def box30597_6_gram56_right : Option (Grid 12) := box30597_6_gram56_rightRows.map Grid.ofRows
private theorem box30597_6_gram56_right_eq : splitChild? row30597Orientation.signs box30597_6_gram56_run0 0 0 1 10 (187533687847449) true = box30597_6_gram56_right := by decide +kernel

private def box30597_6_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_6_gram56_left.bind (run row30597Orientation.signs 27 0xa18781a571a5a78585a1857181a781a5a785817585bab571b861817585bab175b571b86181a6b1758175b76185a7a675b1a2a751a251))).map Grid.toRows)
private def box30597_6_gram57_run0 : Option (Grid 12) := box30597_6_gram57_run0Rows.map Grid.ofRows
private theorem box30597_6_gram57_run0_eq : (box30597_6_gram56_left.bind (run row30597Orientation.signs 27 0xa18781a571a5a78585a1857181a781a5a785817585bab571b861817585bab175b571b86181a6b1758175b76185a7a675b1a2a751a251)) = box30597_6_gram57_run0 := by decide +kernel

private theorem box30597_6_gram57_run : box30597_6_gram56_left.bind (run row30597Orientation.signs 27 0xa18781a571a5a78585a1857181a781a5a785817585bab571b861817585bab175b571b86181a6b1758175b76185a7a675b1a2a751a251) = box30597_6_gram57_run0 :=
  box30597_6_gram57_run0_eq

def box30597_6_gram57 : Tree 12 := .close 27 0xa18781a571a5a78585a1857181a781a5a785817585bab571b861817585bab175b571b86181a6b1758175b76185a7a675b1a2a751a251
private theorem box30597_6_gram57_checked : box30597_6_gram57.checkToFrom row30597Orientation.signs (fun _ => false) box30597_6_gram56_left = true :=
  Tree.checkToFrom_close_eq box30597_6_gram57_run (by decide +kernel)

private def box30597_6_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_6_gram56_right.bind (run row30597Orientation.signs 6 0x75a8857181a681a5a675a751))).map Grid.toRows)
private def box30597_6_gram58_run0 : Option (Grid 12) := box30597_6_gram58_run0Rows.map Grid.ofRows
private theorem box30597_6_gram58_run0_eq : (box30597_6_gram56_right.bind (run row30597Orientation.signs 6 0x75a8857181a681a5a675a751)) = box30597_6_gram58_run0 := by decide +kernel

private theorem box30597_6_gram58_run : box30597_6_gram56_right.bind (run row30597Orientation.signs 6 0x75a8857181a681a5a675a751) = box30597_6_gram58_run0 :=
  box30597_6_gram58_run0_eq

def box30597_6_gram58 : Tree 12 := .close 6 0x75a8857181a681a5a675a751
private theorem box30597_6_gram58_checked : box30597_6_gram58.checkToFrom row30597Orientation.signs (fun _ => false) box30597_6_gram56_right = true :=
  Tree.checkToFrom_close_eq box30597_6_gram58_run (by decide +kernel)

def box30597_6_gram56 : Tree 12 := .split 10 0xb1758175b571b76185a7a7516175b1a2b1627152 1 10 (187533687847449) box30597_6_gram57 box30597_6_gram58
private theorem box30597_6_gram56_checked : box30597_6_gram56.checkToFrom row30597Orientation.signs (fun _ => false) box30597_6_gram48_right = true :=
  Tree.checkToFrom_split_eq box30597_6_gram56_run box30597_6_gram56_left_eq box30597_6_gram56_right_eq box30597_6_gram57_checked box30597_6_gram58_checked

def box30597_6_gram48 : Tree 12 := .split 0 0x0 1 2 (145104824928244) box30597_6_gram49 box30597_6_gram56
private theorem box30597_6_gram48_checked : box30597_6_gram48.checkToFrom row30597Orientation.signs (fun _ => false) box30597_6_gram32_right = true :=
  Tree.checkToFrom_split_eq box30597_6_gram48_run box30597_6_gram48_left_eq box30597_6_gram48_right_eq box30597_6_gram49_checked box30597_6_gram56_checked

def box30597_6_gram32 : Tree 12 := .split 1 0x3210 1 10 (168693441207855) box30597_6_gram33 box30597_6_gram48
private theorem box30597_6_gram32_checked : box30597_6_gram32.checkToFrom row30597Orientation.signs (fun _ => false) box30597_6_gram28_right = true :=
  Tree.checkToFrom_split_eq box30597_6_gram32_run box30597_6_gram32_left_eq box30597_6_gram32_right_eq box30597_6_gram33_checked box30597_6_gram48_checked

def box30597_6_gram28 : Tree 12 := .split 2 0xb1a581a5 1 2 (113341372850453) box30597_6_gram29 box30597_6_gram32
theorem box30597_6_gram28_checked : box30597_6_gram28.checkToFrom row30597Orientation.signs (fun _ => false) box30597_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box30597_6_gram28_run box30597_6_gram28_left_eq box30597_6_gram28_right_eq box30597_6_gram29_checked box30597_6_gram32_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
