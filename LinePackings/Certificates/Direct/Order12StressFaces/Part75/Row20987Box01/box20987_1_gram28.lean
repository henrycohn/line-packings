module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row20987Box01.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row20987Box01.Bounds

/-! # Gram checks for row 20987 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box20987_1_gram28_run : box20987_1_gram14_right.bind (run row20987Orientation.signs 0 0x0) = box20987_1_gram14_right :=
  run_from_zero row20987Orientation.signs 0 box20987_1_gram14_right

private def box20987_1_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_1_gram14_right 0 0 0 7 (87636870130597) false).map Grid.toRows)
private def box20987_1_gram28_left : Option (Grid 12) := box20987_1_gram28_leftRows.map Grid.ofRows
private theorem box20987_1_gram28_left_eq : splitChild? row20987Orientation.signs box20987_1_gram14_right 0 0 0 7 (87636870130597) false = box20987_1_gram28_left := by decide +kernel

private def box20987_1_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_1_gram14_right 0 0 0 7 (87636870130597) true).map Grid.toRows)
private def box20987_1_gram28_right : Option (Grid 12) := box20987_1_gram28_rightRows.map Grid.ofRows
private theorem box20987_1_gram28_right_eq : splitChild? row20987Orientation.signs box20987_1_gram14_right 0 0 0 7 (87636870130597) true = box20987_1_gram28_right := by decide +kernel

private def box20987_1_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_1_gram28_left.bind (run row20987Orientation.signs 5 0x75317540734071407130))).map Grid.toRows)
private def box20987_1_gram29_run0 : Option (Grid 12) := box20987_1_gram29_run0Rows.map Grid.ofRows
private theorem box20987_1_gram29_run0_eq : (box20987_1_gram28_left.bind (run row20987Orientation.signs 5 0x75317540734071407130)) = box20987_1_gram29_run0 := by decide +kernel

private theorem box20987_1_gram29_run : box20987_1_gram28_left.bind (run row20987Orientation.signs 5 0x75317540734071407130) = box20987_1_gram29_run0 :=
  box20987_1_gram29_run0_eq

def box20987_1_gram29 : Tree 12 := .close 5 0x75317540734071407130
private theorem box20987_1_gram29_checked : box20987_1_gram29.checkToFrom row20987Orientation.signs (fun _ => false) box20987_1_gram28_left = true :=
  Tree.checkToFrom_close_eq box20987_1_gram29_run (by decide +kernel)

private def box20987_1_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_1_gram28_right.bind (run row20987Orientation.signs 2 0xb3757640))).map Grid.toRows)
private def box20987_1_gram30_run0 : Option (Grid 12) := box20987_1_gram30_run0Rows.map Grid.ofRows
private theorem box20987_1_gram30_run0_eq : (box20987_1_gram28_right.bind (run row20987Orientation.signs 2 0xb3757640)) = box20987_1_gram30_run0 := by decide +kernel

private theorem box20987_1_gram30_run : box20987_1_gram28_right.bind (run row20987Orientation.signs 2 0xb3757640) = box20987_1_gram30_run0 :=
  box20987_1_gram30_run0_eq

private def box20987_1_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_1_gram30_run0 0 0 0 11 (168508470473451) false).map Grid.toRows)
private def box20987_1_gram30_left : Option (Grid 12) := box20987_1_gram30_leftRows.map Grid.ofRows
private theorem box20987_1_gram30_left_eq : splitChild? row20987Orientation.signs box20987_1_gram30_run0 0 0 0 11 (168508470473451) false = box20987_1_gram30_left := by decide +kernel

private def box20987_1_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_1_gram30_run0 0 0 0 11 (168508470473451) true).map Grid.toRows)
private def box20987_1_gram30_right : Option (Grid 12) := box20987_1_gram30_rightRows.map Grid.ofRows
private theorem box20987_1_gram30_right_eq : splitChild? row20987Orientation.signs box20987_1_gram30_run0 0 0 0 11 (168508470473451) true = box20987_1_gram30_right := by decide +kernel

private def box20987_1_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_1_gram30_left.bind (run row20987Orientation.signs 2 0xb672b270))).map Grid.toRows)
private def box20987_1_gram31_run0 : Option (Grid 12) := box20987_1_gram31_run0Rows.map Grid.ofRows
private theorem box20987_1_gram31_run0_eq : (box20987_1_gram30_left.bind (run row20987Orientation.signs 2 0xb672b270)) = box20987_1_gram31_run0 := by decide +kernel

private theorem box20987_1_gram31_run : box20987_1_gram30_left.bind (run row20987Orientation.signs 2 0xb672b270) = box20987_1_gram31_run0 :=
  box20987_1_gram31_run0_eq

private def box20987_1_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_1_gram31_run0 0 0 0 7 (110991689745164) false).map Grid.toRows)
private def box20987_1_gram31_left : Option (Grid 12) := box20987_1_gram31_leftRows.map Grid.ofRows
private theorem box20987_1_gram31_left_eq : splitChild? row20987Orientation.signs box20987_1_gram31_run0 0 0 0 7 (110991689745164) false = box20987_1_gram31_left := by decide +kernel

private def box20987_1_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_1_gram31_run0 0 0 0 7 (110991689745164) true).map Grid.toRows)
private def box20987_1_gram31_right : Option (Grid 12) := box20987_1_gram31_rightRows.map Grid.ofRows
private theorem box20987_1_gram31_right_eq : splitChild? row20987Orientation.signs box20987_1_gram31_run0 0 0 0 7 (110991689745164) true = box20987_1_gram31_right := by decide +kernel

private def box20987_1_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_1_gram31_left.bind (run row20987Orientation.signs 32 0x8753753287b053b880b785a6657473548673857380736543637287b15371876187b05470b370327076406340b14071406140735471547054605286b1b670b5706570b4705470b6407540b1305410b17565745074b47360727532547153717541b37032707640734071407130))).map Grid.toRows)
private def box20987_1_gram32_run0 : Option (Grid 12) := box20987_1_gram32_run0Rows.map Grid.ofRows
private theorem box20987_1_gram32_run0_eq : (box20987_1_gram31_left.bind (run row20987Orientation.signs 32 0x8753753287b053b880b785a6657473548673857380736543637287b15371876187b05470b370327076406340b14071406140735471547054605286b1b670b5706570b4705470b6407540b1305410b17565745074b47360727532547153717541b37032707640734071407130)) = box20987_1_gram32_run0 := by decide +kernel

private def box20987_1_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_1_gram32_run0.bind (run row20987Orientation.signs 22 0x8753753287b053b880b785a6657473548673857380736543637287b15371876187b05470b370327076406340))).map Grid.toRows)
private def box20987_1_gram32_run32 : Option (Grid 12) := box20987_1_gram32_run32Rows.map Grid.ofRows
private theorem box20987_1_gram32_run32_eq : (box20987_1_gram32_run0.bind (run row20987Orientation.signs 22 0x8753753287b053b880b785a6657473548673857380736543637287b15371876187b05470b370327076406340)) = box20987_1_gram32_run32 := by decide +kernel

private theorem box20987_1_gram32_run : box20987_1_gram31_left.bind (run row20987Orientation.signs 54 0x8753753287b053b880b785a6657473548673857380736543637287b15371876187b05470b370327076406340b14071406140735471547054605286b1b670b5706570b4705470b6407540b1305410b17565745074b47360727532547153717541b37032707640734071407130) = box20987_1_gram32_run32 :=
  run_from_eq row20987Orientation.signs 32 22 0x8753753287b053b880b785a6657473548673857380736543637287b15371876187b05470b370327076406340b14071406140735471547054605286b1b670b5706570b4705470b6407540b1305410b17565745074b47360727532547153717541b37032707640734071407130 box20987_1_gram32_run0_eq (box20987_1_gram32_run32_eq)

def box20987_1_gram32 : Tree 12 := .close 54 0x8753753287b053b880b785a6657473548673857380736543637287b15371876187b05470b370327076406340b14071406140735471547054605286b1b670b5706570b4705470b6407540b1305410b17565745074b47360727532547153717541b37032707640734071407130
private theorem box20987_1_gram32_checked : box20987_1_gram32.checkToFrom row20987Orientation.signs (fun _ => false) box20987_1_gram31_left = true :=
  Tree.checkToFrom_close_eq box20987_1_gram32_run (by decide +kernel)

private def box20987_1_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_1_gram31_right.bind (run row20987Orientation.signs 32 0xa386a376a375a7838673a76387b1b130b387a386a375a7647364a7838673a573817387b1a460b1607640b130b387a486a386a375a783a0838673817380737532703287b18061b6703270b16076407140b130b387a386a764a3647364867384738173703287b1b6703270b16076407140b130b387a48673648173703287b186b1b681b6703270b16076407140b130b387736481738463a062703287b186b1b681b6703270b1607640634071406140b1307130b38773646072703287b186b1867187b0b67032707640734063407140b1307130b3758073607275327032b3703270764073407320))).map Grid.toRows)
private def box20987_1_gram33_run0 : Option (Grid 12) := box20987_1_gram33_run0Rows.map Grid.ofRows
private theorem box20987_1_gram33_run0_eq : (box20987_1_gram31_right.bind (run row20987Orientation.signs 32 0xa386a376a375a7838673a76387b1b130b387a386a375a7647364a7838673a573817387b1a460b1607640b130b387a486a386a375a783a0838673817380737532703287b18061b6703270b16076407140b130b387a386a764a3647364867384738173703287b1b6703270b16076407140b130b387a48673648173703287b186b1b681b6703270b16076407140b130b387736481738463a062703287b186b1b681b6703270b1607640634071406140b1307130b38773646072703287b186b1867187b0b67032707640734063407140b1307130b3758073607275327032b3703270764073407320)) = box20987_1_gram33_run0 := by decide +kernel

private def box20987_1_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_1_gram33_run0.bind (run row20987Orientation.signs 32 0xa386a376a375a7838673a76387b1b130b387a386a375a7647364a7838673a573817387b1a460b1607640b130b387a486a386a375a783a0838673817380737532703287b18061b6703270b16076407140b130b387a386a764a3647364867384738173703287b1b6703270b16076407140b130b387a48673648173703287b186b1b681b6703270b16076407140b130b387736481738463a062703287b186b1b681b6703270b160))).map Grid.toRows)
private def box20987_1_gram33_run32 : Option (Grid 12) := box20987_1_gram33_run32Rows.map Grid.ofRows
private theorem box20987_1_gram33_run32_eq : (box20987_1_gram33_run0.bind (run row20987Orientation.signs 32 0xa386a376a375a7838673a76387b1b130b387a386a375a7647364a7838673a573817387b1a460b1607640b130b387a486a386a375a783a0838673817380737532703287b18061b6703270b16076407140b130b387a386a764a3647364867384738173703287b1b6703270b16076407140b130b387a48673648173703287b186b1b681b6703270b16076407140b130b387736481738463a062703287b186b1b681b6703270b160)) = box20987_1_gram33_run32 := by decide +kernel

private def box20987_1_gram33_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_1_gram33_run32.bind (run row20987Orientation.signs 32 0xa386a376a375a7838673a76387b1b130b387a386a375a7647364a7838673a573817387b1a460b1607640b130b387a486a386a375a783a0838673817380737532703287b18061b6703270b16076407140b130b387a386a764a3647364867384738173703287b1))).map Grid.toRows)
private def box20987_1_gram33_run64 : Option (Grid 12) := box20987_1_gram33_run64Rows.map Grid.ofRows
private theorem box20987_1_gram33_run64_eq : (box20987_1_gram33_run32.bind (run row20987Orientation.signs 32 0xa386a376a375a7838673a76387b1b130b387a386a375a7647364a7838673a573817387b1a460b1607640b130b387a486a386a375a783a0838673817380737532703287b18061b6703270b16076407140b130b387a386a764a3647364867384738173703287b1)) = box20987_1_gram33_run64 := by decide +kernel

private def box20987_1_gram33_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_1_gram33_run64.bind (run row20987Orientation.signs 19 0xa386a376a375a7838673a76387b1b130b387a386a375a7647364a7838673a573817387b1a460))).map Grid.toRows)
private def box20987_1_gram33_run96 : Option (Grid 12) := box20987_1_gram33_run96Rows.map Grid.ofRows
private theorem box20987_1_gram33_run96_eq : (box20987_1_gram33_run64.bind (run row20987Orientation.signs 19 0xa386a376a375a7838673a76387b1b130b387a386a375a7647364a7838673a573817387b1a460)) = box20987_1_gram33_run96 := by decide +kernel

private theorem box20987_1_gram33_run : box20987_1_gram31_right.bind (run row20987Orientation.signs 115 0xa386a376a375a7838673a76387b1b130b387a386a375a7647364a7838673a573817387b1a460b1607640b130b387a486a386a375a783a0838673817380737532703287b18061b6703270b16076407140b130b387a386a764a3647364867384738173703287b1b6703270b16076407140b130b387a48673648173703287b186b1b681b6703270b16076407140b130b387736481738463a062703287b186b1b681b6703270b1607640634071406140b1307130b38773646072703287b186b1867187b0b67032707640734063407140b1307130b3758073607275327032b3703270764073407320) = box20987_1_gram33_run96 :=
  run_from_eq row20987Orientation.signs 32 83 0xa386a376a375a7838673a76387b1b130b387a386a375a7647364a7838673a573817387b1a460b1607640b130b387a486a386a375a783a0838673817380737532703287b18061b6703270b16076407140b130b387a386a764a3647364867384738173703287b1b6703270b16076407140b130b387a48673648173703287b186b1b681b6703270b16076407140b130b387736481738463a062703287b186b1b681b6703270b1607640634071406140b1307130b38773646072703287b186b1867187b0b67032707640734063407140b1307130b3758073607275327032b3703270764073407320 box20987_1_gram33_run0_eq (run_from_eq row20987Orientation.signs 32 51 0xa386a376a375a7838673a76387b1b130b387a386a375a7647364a7838673a573817387b1a460b1607640b130b387a486a386a375a783a0838673817380737532703287b18061b6703270b16076407140b130b387a386a764a3647364867384738173703287b1b6703270b16076407140b130b387a48673648173703287b186b1b681b6703270b16076407140b130b387736481738463a062703287b186b1b681b6703270b160 box20987_1_gram33_run32_eq (run_from_eq row20987Orientation.signs 32 19 0xa386a376a375a7838673a76387b1b130b387a386a375a7647364a7838673a573817387b1a460b1607640b130b387a486a386a375a783a0838673817380737532703287b18061b6703270b16076407140b130b387a386a764a3647364867384738173703287b1 box20987_1_gram33_run64_eq (box20987_1_gram33_run96_eq)))

def box20987_1_gram33 : Tree 12 := .close 115 0xa386a376a375a7838673a76387b1b130b387a386a375a7647364a7838673a573817387b1a460b1607640b130b387a486a386a375a783a0838673817380737532703287b18061b6703270b16076407140b130b387a386a764a3647364867384738173703287b1b6703270b16076407140b130b387a48673648173703287b186b1b681b6703270b16076407140b130b387736481738463a062703287b186b1b681b6703270b1607640634071406140b1307130b38773646072703287b186b1867187b0b67032707640734063407140b1307130b3758073607275327032b3703270764073407320
private theorem box20987_1_gram33_checked : box20987_1_gram33.checkToFrom row20987Orientation.signs (fun _ => false) box20987_1_gram31_right = true :=
  Tree.checkToFrom_close_eq box20987_1_gram33_run (by decide +kernel)

def box20987_1_gram31 : Tree 12 := .split 2 0xb672b270 0 7 (110991689745164) box20987_1_gram32 box20987_1_gram33
private theorem box20987_1_gram31_checked : box20987_1_gram31.checkToFrom row20987Orientation.signs (fun _ => false) box20987_1_gram30_left = true :=
  Tree.checkToFrom_split_eq box20987_1_gram31_run box20987_1_gram31_left_eq box20987_1_gram31_right_eq box20987_1_gram32_checked box20987_1_gram33_checked

private theorem box20987_1_gram34_run : box20987_1_gram30_right.bind (run row20987Orientation.signs 0 0x0) = box20987_1_gram30_right :=
  run_from_zero row20987Orientation.signs 0 box20987_1_gram30_right

private def box20987_1_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_1_gram30_right 0 0 0 7 (110991689745164) false).map Grid.toRows)
private def box20987_1_gram34_left : Option (Grid 12) := box20987_1_gram34_leftRows.map Grid.ofRows
private theorem box20987_1_gram34_left_eq : splitChild? row20987Orientation.signs box20987_1_gram30_right 0 0 0 7 (110991689745164) false = box20987_1_gram34_left := by decide +kernel

private def box20987_1_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_1_gram30_right 0 0 0 7 (110991689745164) true).map Grid.toRows)
private def box20987_1_gram34_right : Option (Grid 12) := box20987_1_gram34_rightRows.map Grid.ofRows
private theorem box20987_1_gram34_right_eq : splitChild? row20987Orientation.signs box20987_1_gram30_right 0 0 0 7 (110991689745164) true = box20987_1_gram34_right := by decide +kernel

private def box20987_1_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_1_gram34_left.bind (run row20987Orientation.signs 17 0xb073b387735487b154707540b1305410b175507487b375325371b370734071407130))).map Grid.toRows)
private def box20987_1_gram35_run0 : Option (Grid 12) := box20987_1_gram35_run0Rows.map Grid.ofRows
private theorem box20987_1_gram35_run0_eq : (box20987_1_gram34_left.bind (run row20987Orientation.signs 17 0xb073b387735487b154707540b1305410b175507487b375325371b370734071407130)) = box20987_1_gram35_run0 := by decide +kernel

private theorem box20987_1_gram35_run : box20987_1_gram34_left.bind (run row20987Orientation.signs 17 0xb073b387735487b154707540b1305410b175507487b375325371b370734071407130) = box20987_1_gram35_run0 :=
  box20987_1_gram35_run0_eq

def box20987_1_gram35 : Tree 12 := .close 17 0xb073b387735487b154707540b1305410b175507487b375325371b370734071407130
private theorem box20987_1_gram35_checked : box20987_1_gram35.checkToFrom row20987Orientation.signs (fun _ => false) box20987_1_gram34_left = true :=
  Tree.checkToFrom_close_eq box20987_1_gram35_run (by decide +kernel)

private def box20987_1_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_1_gram34_right.bind (run row20987Orientation.signs 32 0x81a6a195a584a5738573917381739753a14387b186b1b6815471a460b1608430b13085b993b880b7b38793b6a486a386a783a08381738073b672753287b186b1b6819871b571b370b2703270b16076407140b230b13080b7b387a38697b591b59175a764a364736481737532703287b186b1b681b571b670b3703270b16076407140b130b387a48673648463a062703287b186b1b68187b0b670b3703270b1607640634071406140b1307130b375736460727532703286b18061b670b37032707640734063406140b130b6726072b370b27076407320))).map Grid.toRows)
private def box20987_1_gram36_run0 : Option (Grid 12) := box20987_1_gram36_run0Rows.map Grid.ofRows
private theorem box20987_1_gram36_run0_eq : (box20987_1_gram34_right.bind (run row20987Orientation.signs 32 0x81a6a195a584a5738573917381739753a14387b186b1b6815471a460b1608430b13085b993b880b7b38793b6a486a386a783a08381738073b672753287b186b1b6819871b571b370b2703270b16076407140b230b13080b7b387a38697b591b59175a764a364736481737532703287b186b1b681b571b670b3703270b16076407140b130b387a48673648463a062703287b186b1b68187b0b670b3703270b1607640634071406140b1307130b375736460727532703286b18061b670b37032707640734063406140b130b6726072b370b27076407320)) = box20987_1_gram36_run0 := by decide +kernel

private def box20987_1_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_1_gram36_run0.bind (run row20987Orientation.signs 32 0x81a6a195a584a5738573917381739753a14387b186b1b6815471a460b1608430b13085b993b880b7b38793b6a486a386a783a08381738073b672753287b186b1b6819871b571b370b2703270b16076407140b230b13080b7b387a38697b591b59175a764a364736481737532703287b186b1b681b571b670b3703270b16076407140b130b387a48673648463a062703287b186b1b681))).map Grid.toRows)
private def box20987_1_gram36_run32 : Option (Grid 12) := box20987_1_gram36_run32Rows.map Grid.ofRows
private theorem box20987_1_gram36_run32_eq : (box20987_1_gram36_run0.bind (run row20987Orientation.signs 32 0x81a6a195a584a5738573917381739753a14387b186b1b6815471a460b1608430b13085b993b880b7b38793b6a486a386a783a08381738073b672753287b186b1b6819871b571b370b2703270b16076407140b230b13080b7b387a38697b591b59175a764a364736481737532703287b186b1b681b571b670b3703270b16076407140b130b387a48673648463a062703287b186b1b681)) = box20987_1_gram36_run32 := by decide +kernel

private def box20987_1_gram36_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_1_gram36_run32.bind (run row20987Orientation.signs 32 0x81a6a195a584a5738573917381739753a14387b186b1b6815471a460b1608430b13085b993b880b7b38793b6a486a386a783a08381738073b672753287b186b1b6819871b571b370b2703270b16076407140b230b130))).map Grid.toRows)
private def box20987_1_gram36_run64 : Option (Grid 12) := box20987_1_gram36_run64Rows.map Grid.ofRows
private theorem box20987_1_gram36_run64_eq : (box20987_1_gram36_run32.bind (run row20987Orientation.signs 32 0x81a6a195a584a5738573917381739753a14387b186b1b6815471a460b1608430b13085b993b880b7b38793b6a486a386a783a08381738073b672753287b186b1b6819871b571b370b2703270b16076407140b230b130)) = box20987_1_gram36_run64 := by decide +kernel

private def box20987_1_gram36_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_1_gram36_run64.bind (run row20987Orientation.signs 11 0x81a6a195a584a5738573917381739753a14387b186b1))).map Grid.toRows)
private def box20987_1_gram36_run96 : Option (Grid 12) := box20987_1_gram36_run96Rows.map Grid.ofRows
private theorem box20987_1_gram36_run96_eq : (box20987_1_gram36_run64.bind (run row20987Orientation.signs 11 0x81a6a195a584a5738573917381739753a14387b186b1)) = box20987_1_gram36_run96 := by decide +kernel

private theorem box20987_1_gram36_run : box20987_1_gram34_right.bind (run row20987Orientation.signs 107 0x81a6a195a584a5738573917381739753a14387b186b1b6815471a460b1608430b13085b993b880b7b38793b6a486a386a783a08381738073b672753287b186b1b6819871b571b370b2703270b16076407140b230b13080b7b387a38697b591b59175a764a364736481737532703287b186b1b681b571b670b3703270b16076407140b130b387a48673648463a062703287b186b1b68187b0b670b3703270b1607640634071406140b1307130b375736460727532703286b18061b670b37032707640734063406140b130b6726072b370b27076407320) = box20987_1_gram36_run96 :=
  run_from_eq row20987Orientation.signs 32 75 0x81a6a195a584a5738573917381739753a14387b186b1b6815471a460b1608430b13085b993b880b7b38793b6a486a386a783a08381738073b672753287b186b1b6819871b571b370b2703270b16076407140b230b13080b7b387a38697b591b59175a764a364736481737532703287b186b1b681b571b670b3703270b16076407140b130b387a48673648463a062703287b186b1b68187b0b670b3703270b1607640634071406140b1307130b375736460727532703286b18061b670b37032707640734063406140b130b6726072b370b27076407320 box20987_1_gram36_run0_eq (run_from_eq row20987Orientation.signs 32 43 0x81a6a195a584a5738573917381739753a14387b186b1b6815471a460b1608430b13085b993b880b7b38793b6a486a386a783a08381738073b672753287b186b1b6819871b571b370b2703270b16076407140b230b13080b7b387a38697b591b59175a764a364736481737532703287b186b1b681b571b670b3703270b16076407140b130b387a48673648463a062703287b186b1b681 box20987_1_gram36_run32_eq (run_from_eq row20987Orientation.signs 32 11 0x81a6a195a584a5738573917381739753a14387b186b1b6815471a460b1608430b13085b993b880b7b38793b6a486a386a783a08381738073b672753287b186b1b6819871b571b370b2703270b16076407140b230b130 box20987_1_gram36_run64_eq (box20987_1_gram36_run96_eq)))

def box20987_1_gram36 : Tree 12 := .close 107 0x81a6a195a584a5738573917381739753a14387b186b1b6815471a460b1608430b13085b993b880b7b38793b6a486a386a783a08381738073b672753287b186b1b6819871b571b370b2703270b16076407140b230b13080b7b387a38697b591b59175a764a364736481737532703287b186b1b681b571b670b3703270b16076407140b130b387a48673648463a062703287b186b1b68187b0b670b3703270b1607640634071406140b1307130b375736460727532703286b18061b670b37032707640734063406140b130b6726072b370b27076407320
private theorem box20987_1_gram36_checked : box20987_1_gram36.checkToFrom row20987Orientation.signs (fun _ => false) box20987_1_gram34_right = true :=
  Tree.checkToFrom_close_eq box20987_1_gram36_run (by decide +kernel)

def box20987_1_gram34 : Tree 12 := .split 0 0x0 0 7 (110991689745164) box20987_1_gram35 box20987_1_gram36
private theorem box20987_1_gram34_checked : box20987_1_gram34.checkToFrom row20987Orientation.signs (fun _ => false) box20987_1_gram30_right = true :=
  Tree.checkToFrom_split_eq box20987_1_gram34_run box20987_1_gram34_left_eq box20987_1_gram34_right_eq box20987_1_gram35_checked box20987_1_gram36_checked

def box20987_1_gram30 : Tree 12 := .split 2 0xb3757640 0 11 (168508470473451) box20987_1_gram31 box20987_1_gram34
private theorem box20987_1_gram30_checked : box20987_1_gram30.checkToFrom row20987Orientation.signs (fun _ => false) box20987_1_gram28_right = true :=
  Tree.checkToFrom_split_eq box20987_1_gram30_run box20987_1_gram30_left_eq box20987_1_gram30_right_eq box20987_1_gram31_checked box20987_1_gram34_checked

def box20987_1_gram28 : Tree 12 := .split 0 0x0 0 7 (87636870130597) box20987_1_gram29 box20987_1_gram30
theorem box20987_1_gram28_checked : box20987_1_gram28.checkToFrom row20987Orientation.signs (fun _ => false) box20987_1_gram14_right = true :=
  Tree.checkToFrom_split_eq box20987_1_gram28_run box20987_1_gram28_left_eq box20987_1_gram28_right_eq box20987_1_gram29_checked box20987_1_gram30_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
