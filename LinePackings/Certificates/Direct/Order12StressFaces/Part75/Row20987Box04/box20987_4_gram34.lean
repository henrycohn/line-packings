module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row20987Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row20987Box04.Bounds

/-! # Gram checks for row 20987 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box20987_4_gram34_run : box20987_4_gram14_right.bind (run row20987Orientation.signs 0 0x0) = box20987_4_gram14_right :=
  run_from_zero row20987Orientation.signs 0 box20987_4_gram14_right

private def box20987_4_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_4_gram14_right 0 0 0 7 (82698574514024) false).map Grid.toRows)
private def box20987_4_gram34_left : Option (Grid 12) := box20987_4_gram34_leftRows.map Grid.ofRows
private theorem box20987_4_gram34_left_eq : splitChild? row20987Orientation.signs box20987_4_gram14_right 0 0 0 7 (82698574514024) false = box20987_4_gram34_left := by decide +kernel

private def box20987_4_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_4_gram14_right 0 0 0 7 (82698574514024) true).map Grid.toRows)
private def box20987_4_gram34_right : Option (Grid 12) := box20987_4_gram34_rightRows.map Grid.ofRows
private theorem box20987_4_gram34_right_eq : splitChild? row20987Orientation.signs box20987_4_gram14_right 0 0 0 7 (82698574514024) true = box20987_4_gram34_right := by decide +kernel

private def box20987_4_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_4_gram34_left.bind (run row20987Orientation.signs 5 0x75317540734071407130))).map Grid.toRows)
private def box20987_4_gram35_run0 : Option (Grid 12) := box20987_4_gram35_run0Rows.map Grid.ofRows
private theorem box20987_4_gram35_run0_eq : (box20987_4_gram34_left.bind (run row20987Orientation.signs 5 0x75317540734071407130)) = box20987_4_gram35_run0 := by decide +kernel

private theorem box20987_4_gram35_run : box20987_4_gram34_left.bind (run row20987Orientation.signs 5 0x75317540734071407130) = box20987_4_gram35_run0 :=
  box20987_4_gram35_run0_eq

def box20987_4_gram35 : Tree 12 := .close 5 0x75317540734071407130
private theorem box20987_4_gram35_checked : box20987_4_gram35.checkToFrom row20987Orientation.signs (fun _ => false) box20987_4_gram34_left = true :=
  Tree.checkToFrom_close_eq box20987_4_gram35_run (by decide +kernel)

private def box20987_4_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_4_gram34_right.bind (run row20987Orientation.signs 1 0xb375))).map Grid.toRows)
private def box20987_4_gram36_run0 : Option (Grid 12) := box20987_4_gram36_run0Rows.map Grid.ofRows
private theorem box20987_4_gram36_run0_eq : (box20987_4_gram34_right.bind (run row20987Orientation.signs 1 0xb375)) = box20987_4_gram36_run0 := by decide +kernel

private theorem box20987_4_gram36_run : box20987_4_gram34_right.bind (run row20987Orientation.signs 1 0xb375) = box20987_4_gram36_run0 :=
  box20987_4_gram36_run0_eq

private def box20987_4_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_4_gram36_run0 0 0 0 11 (169398636258209) false).map Grid.toRows)
private def box20987_4_gram36_left : Option (Grid 12) := box20987_4_gram36_leftRows.map Grid.ofRows
private theorem box20987_4_gram36_left_eq : splitChild? row20987Orientation.signs box20987_4_gram36_run0 0 0 0 11 (169398636258209) false = box20987_4_gram36_left := by decide +kernel

private def box20987_4_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_4_gram36_run0 0 0 0 11 (169398636258209) true).map Grid.toRows)
private def box20987_4_gram36_right : Option (Grid 12) := box20987_4_gram36_rightRows.map Grid.ofRows
private theorem box20987_4_gram36_right_eq : splitChild? row20987Orientation.signs box20987_4_gram36_run0 0 0 0 11 (169398636258209) true = box20987_4_gram36_right := by decide +kernel

private theorem box20987_4_gram37_run : box20987_4_gram36_left.bind (run row20987Orientation.signs 0 0x0) = box20987_4_gram36_left :=
  run_from_zero row20987Orientation.signs 0 box20987_4_gram36_left

private def box20987_4_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_4_gram36_left 0 0 0 7 (107838212023309) false).map Grid.toRows)
private def box20987_4_gram37_left : Option (Grid 12) := box20987_4_gram37_leftRows.map Grid.ofRows
private theorem box20987_4_gram37_left_eq : splitChild? row20987Orientation.signs box20987_4_gram36_left 0 0 0 7 (107838212023309) false = box20987_4_gram37_left := by decide +kernel

private def box20987_4_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_4_gram36_left 0 0 0 7 (107838212023309) true).map Grid.toRows)
private def box20987_4_gram37_right : Option (Grid 12) := box20987_4_gram37_rightRows.map Grid.ofRows
private theorem box20987_4_gram37_right_eq : splitChild? row20987Orientation.signs box20987_4_gram36_left 0 0 0 7 (107838212023309) true = box20987_4_gram37_right := by decide +kernel

private def box20987_4_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_4_gram37_left.bind (run row20987Orientation.signs 32 0xb854b583b5738453543153b8b38785a665747354867385736543637287b18671537187b0b4705470b3707640b5406340b14073547154705460526570b47054707540b17565745074b473547153717541b3707640734071407130))).map Grid.toRows)
private def box20987_4_gram38_run0 : Option (Grid 12) := box20987_4_gram38_run0Rows.map Grid.ofRows
private theorem box20987_4_gram38_run0_eq : (box20987_4_gram37_left.bind (run row20987Orientation.signs 32 0xb854b583b5738453543153b8b38785a665747354867385736543637287b18671537187b0b4705470b3707640b5406340b14073547154705460526570b47054707540b17565745074b473547153717541b3707640734071407130)) = box20987_4_gram38_run0 := by decide +kernel

private def box20987_4_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_4_gram38_run0.bind (run row20987Orientation.signs 13 0xb854b583b5738453543153b8b38785a665747354867385736543))).map Grid.toRows)
private def box20987_4_gram38_run32 : Option (Grid 12) := box20987_4_gram38_run32Rows.map Grid.ofRows
private theorem box20987_4_gram38_run32_eq : (box20987_4_gram38_run0.bind (run row20987Orientation.signs 13 0xb854b583b5738453543153b8b38785a665747354867385736543)) = box20987_4_gram38_run32 := by decide +kernel

private theorem box20987_4_gram38_run : box20987_4_gram37_left.bind (run row20987Orientation.signs 45 0xb854b583b5738453543153b8b38785a665747354867385736543637287b18671537187b0b4705470b3707640b5406340b14073547154705460526570b47054707540b17565745074b473547153717541b3707640734071407130) = box20987_4_gram38_run32 :=
  run_from_eq row20987Orientation.signs 32 13 0xb854b583b5738453543153b8b38785a665747354867385736543637287b18671537187b0b4705470b3707640b5406340b14073547154705460526570b47054707540b17565745074b473547153717541b3707640734071407130 box20987_4_gram38_run0_eq (box20987_4_gram38_run32_eq)

def box20987_4_gram38 : Tree 12 := .close 45 0xb854b583b5738453543153b8b38785a665747354867385736543637287b18671537187b0b4705470b3707640b5406340b14073547154705460526570b47054707540b17565745074b473547153717541b3707640734071407130
private theorem box20987_4_gram38_checked : box20987_4_gram38.checkToFrom row20987Orientation.signs (fun _ => false) box20987_4_gram37_left = true :=
  Tree.checkToFrom_close_eq box20987_4_gram38_run (by decide +kernel)

private def box20987_4_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_4_gram37_right.bind (run row20987Orientation.signs 32 0xb2707640b387736484636072a062703287b186b13270b1607640634071406140b13071306072703287b0b670b37032707640b375736460727532703232707640734063408073b67260727032b2703270764073407320))).map Grid.toRows)
private def box20987_4_gram39_run0 : Option (Grid 12) := box20987_4_gram39_run0Rows.map Grid.ofRows
private theorem box20987_4_gram39_run0_eq : (box20987_4_gram37_right.bind (run row20987Orientation.signs 32 0xb2707640b387736484636072a062703287b186b13270b1607640634071406140b13071306072703287b0b670b37032707640b375736460727532703232707640734063408073b67260727032b2703270764073407320)) = box20987_4_gram39_run0 := by decide +kernel

private def box20987_4_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_4_gram39_run0.bind (run row20987Orientation.signs 11 0xb2707640b387736484636072a062703287b186b13270))).map Grid.toRows)
private def box20987_4_gram39_run32 : Option (Grid 12) := box20987_4_gram39_run32Rows.map Grid.ofRows
private theorem box20987_4_gram39_run32_eq : (box20987_4_gram39_run0.bind (run row20987Orientation.signs 11 0xb2707640b387736484636072a062703287b186b13270)) = box20987_4_gram39_run32 := by decide +kernel

private theorem box20987_4_gram39_run : box20987_4_gram37_right.bind (run row20987Orientation.signs 43 0xb2707640b387736484636072a062703287b186b13270b1607640634071406140b13071306072703287b0b670b37032707640b375736460727532703232707640734063408073b67260727032b2703270764073407320) = box20987_4_gram39_run32 :=
  run_from_eq row20987Orientation.signs 32 11 0xb2707640b387736484636072a062703287b186b13270b1607640634071406140b13071306072703287b0b670b37032707640b375736460727532703232707640734063408073b67260727032b2703270764073407320 box20987_4_gram39_run0_eq (box20987_4_gram39_run32_eq)

private def box20987_4_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_4_gram39_run32 0 0 0 11 (151280423050725) false).map Grid.toRows)
private def box20987_4_gram39_left : Option (Grid 12) := box20987_4_gram39_leftRows.map Grid.ofRows
private theorem box20987_4_gram39_left_eq : splitChild? row20987Orientation.signs box20987_4_gram39_run32 0 0 0 11 (151280423050725) false = box20987_4_gram39_left := by decide +kernel

private def box20987_4_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_4_gram39_run32 0 0 0 11 (151280423050725) true).map Grid.toRows)
private def box20987_4_gram39_right : Option (Grid 12) := box20987_4_gram39_rightRows.map Grid.ofRows
private theorem box20987_4_gram39_right_eq : splitChild? row20987Orientation.signs box20987_4_gram39_run32 0 0 0 11 (151280423050725) true = box20987_4_gram39_right := by decide +kernel

private def box20987_4_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_4_gram39_left.bind (run row20987Orientation.signs 32 0xb37085b9a7b8b387a486a386a7647364b5738173807398b2b53275327132703287b1806132b0b370b27076407140b1302130b387927573648273817375327132703287b186b1b68132b0b670b370b27076407140b1302130b387a48681737132703287b186b1b68132b0b370b2707140b13071302130b38773648173703287b132b0b370b27076407140b1307130b3878173703287b132b0b130b387817387b1b370b270b1307130))).map Grid.toRows)
private def box20987_4_gram40_run0 : Option (Grid 12) := box20987_4_gram40_run0Rows.map Grid.ofRows
private theorem box20987_4_gram40_run0_eq : (box20987_4_gram39_left.bind (run row20987Orientation.signs 32 0xb37085b9a7b8b387a486a386a7647364b5738173807398b2b53275327132703287b1806132b0b370b27076407140b1302130b387927573648273817375327132703287b186b1b68132b0b670b370b27076407140b1302130b387a48681737132703287b186b1b68132b0b370b2707140b13071302130b38773648173703287b132b0b370b27076407140b1307130b3878173703287b132b0b130b387817387b1b370b270b1307130)) = box20987_4_gram40_run0 := by decide +kernel

private def box20987_4_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_4_gram40_run0.bind (run row20987Orientation.signs 32 0xb37085b9a7b8b387a486a386a7647364b5738173807398b2b53275327132703287b1806132b0b370b27076407140b1302130b387927573648273817375327132703287b186b1b68132b0b670b370b27076407140b1302130b387a48681737132703287b186b1b681))).map Grid.toRows)
private def box20987_4_gram40_run32 : Option (Grid 12) := box20987_4_gram40_run32Rows.map Grid.ofRows
private theorem box20987_4_gram40_run32_eq : (box20987_4_gram40_run0.bind (run row20987Orientation.signs 32 0xb37085b9a7b8b387a486a386a7647364b5738173807398b2b53275327132703287b1806132b0b370b27076407140b1302130b387927573648273817375327132703287b186b1b68132b0b670b370b27076407140b1302130b387a48681737132703287b186b1b681)) = box20987_4_gram40_run32 := by decide +kernel

private def box20987_4_gram40_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_4_gram40_run32.bind (run row20987Orientation.signs 20 0xb37085b9a7b8b387a486a386a7647364b5738173807398b2b53275327132703287b1806132b0b370))).map Grid.toRows)
private def box20987_4_gram40_run64 : Option (Grid 12) := box20987_4_gram40_run64Rows.map Grid.ofRows
private theorem box20987_4_gram40_run64_eq : (box20987_4_gram40_run32.bind (run row20987Orientation.signs 20 0xb37085b9a7b8b387a486a386a7647364b5738173807398b2b53275327132703287b1806132b0b370)) = box20987_4_gram40_run64 := by decide +kernel

private theorem box20987_4_gram40_run : box20987_4_gram39_left.bind (run row20987Orientation.signs 84 0xb37085b9a7b8b387a486a386a7647364b5738173807398b2b53275327132703287b1806132b0b370b27076407140b1302130b387927573648273817375327132703287b186b1b68132b0b670b370b27076407140b1302130b387a48681737132703287b186b1b68132b0b370b2707140b13071302130b38773648173703287b132b0b370b27076407140b1307130b3878173703287b132b0b130b387817387b1b370b270b1307130) = box20987_4_gram40_run64 :=
  run_from_eq row20987Orientation.signs 32 52 0xb37085b9a7b8b387a486a386a7647364b5738173807398b2b53275327132703287b1806132b0b370b27076407140b1302130b387927573648273817375327132703287b186b1b68132b0b670b370b27076407140b1302130b387a48681737132703287b186b1b68132b0b370b2707140b13071302130b38773648173703287b132b0b370b27076407140b1307130b3878173703287b132b0b130b387817387b1b370b270b1307130 box20987_4_gram40_run0_eq (run_from_eq row20987Orientation.signs 32 20 0xb37085b9a7b8b387a486a386a7647364b5738173807398b2b53275327132703287b1806132b0b370b27076407140b1302130b387927573648273817375327132703287b186b1b68132b0b670b370b27076407140b1302130b387a48681737132703287b186b1b681 box20987_4_gram40_run32_eq (box20987_4_gram40_run64_eq))

private def box20987_4_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_4_gram40_run64 0 0 0 7 (119733510056430) false).map Grid.toRows)
private def box20987_4_gram40_left : Option (Grid 12) := box20987_4_gram40_leftRows.map Grid.ofRows
private theorem box20987_4_gram40_left_eq : splitChild? row20987Orientation.signs box20987_4_gram40_run64 0 0 0 7 (119733510056430) false = box20987_4_gram40_left := by decide +kernel

private def box20987_4_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_4_gram40_run64 0 0 0 7 (119733510056430) true).map Grid.toRows)
private def box20987_4_gram40_right : Option (Grid 12) := box20987_4_gram40_rightRows.map Grid.ofRows
private theorem box20987_4_gram40_right_eq : splitChild? row20987Orientation.signs box20987_4_gram40_run64 0 0 0 7 (119733510056430) true = box20987_4_gram40_right := by decide +kernel

private def box20987_4_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_4_gram40_left.bind (run row20987Orientation.signs 21 0x85a6a586a5846574a5738573657386436372753287b15471537184b0b4703270b460764073407140b130))).map Grid.toRows)
private def box20987_4_gram41_run0 : Option (Grid 12) := box20987_4_gram41_run0Rows.map Grid.ofRows
private theorem box20987_4_gram41_run0_eq : (box20987_4_gram40_left.bind (run row20987Orientation.signs 21 0x85a6a586a5846574a5738573657386436372753287b15471537184b0b4703270b460764073407140b130)) = box20987_4_gram41_run0 := by decide +kernel

private theorem box20987_4_gram41_run : box20987_4_gram40_left.bind (run row20987Orientation.signs 21 0x85a6a586a5846574a5738573657386436372753287b15471537184b0b4703270b460764073407140b130) = box20987_4_gram41_run0 :=
  box20987_4_gram41_run0_eq

def box20987_4_gram41 : Tree 12 := .close 21 0x85a6a586a5846574a5738573657386436372753287b15471537184b0b4703270b460764073407140b130
private theorem box20987_4_gram41_checked : box20987_4_gram41.checkToFrom row20987Orientation.signs (fun _ => false) box20987_4_gram40_left = true :=
  Tree.checkToFrom_close_eq box20987_4_gram41_run (by decide +kernel)

private def box20987_4_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_4_gram40_right.bind (run row20987Orientation.signs 32 0x87535382756287b165b182b1b681b58153718251b640764071406140b1302130b32085b9b38785738173217398b26072b5327532703287b1b57182b0b470b370b2703270b460764071407320))).map Grid.toRows)
private def box20987_4_gram42_run0 : Option (Grid 12) := box20987_4_gram42_run0Rows.map Grid.ofRows
private theorem box20987_4_gram42_run0_eq : (box20987_4_gram40_right.bind (run row20987Orientation.signs 32 0x87535382756287b165b182b1b681b58153718251b640764071406140b1302130b32085b9b38785738173217398b26072b5327532703287b1b57182b0b470b370b2703270b460764071407320)) = box20987_4_gram42_run0 := by decide +kernel

private def box20987_4_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_4_gram42_run0.bind (run row20987Orientation.signs 6 0x87535382756287b165b182b1))).map Grid.toRows)
private def box20987_4_gram42_run32 : Option (Grid 12) := box20987_4_gram42_run32Rows.map Grid.ofRows
private theorem box20987_4_gram42_run32_eq : (box20987_4_gram42_run0.bind (run row20987Orientation.signs 6 0x87535382756287b165b182b1)) = box20987_4_gram42_run32 := by decide +kernel

private theorem box20987_4_gram42_run : box20987_4_gram40_right.bind (run row20987Orientation.signs 38 0x87535382756287b165b182b1b681b58153718251b640764071406140b1302130b32085b9b38785738173217398b26072b5327532703287b1b57182b0b470b370b2703270b460764071407320) = box20987_4_gram42_run32 :=
  run_from_eq row20987Orientation.signs 32 6 0x87535382756287b165b182b1b681b58153718251b640764071406140b1302130b32085b9b38785738173217398b26072b5327532703287b1b57182b0b470b370b2703270b460764071407320 box20987_4_gram42_run0_eq (box20987_4_gram42_run32_eq)

def box20987_4_gram42 : Tree 12 := .close 38 0x87535382756287b165b182b1b681b58153718251b640764071406140b1302130b32085b9b38785738173217398b26072b5327532703287b1b57182b0b470b370b2703270b460764071407320
private theorem box20987_4_gram42_checked : box20987_4_gram42.checkToFrom row20987Orientation.signs (fun _ => false) box20987_4_gram40_right = true :=
  Tree.checkToFrom_close_eq box20987_4_gram42_run (by decide +kernel)

def box20987_4_gram40 : Tree 12 := .split 84 0xb37085b9a7b8b387a486a386a7647364b5738173807398b2b53275327132703287b1806132b0b370b27076407140b1302130b387927573648273817375327132703287b186b1b68132b0b670b370b27076407140b1302130b387a48681737132703287b186b1b68132b0b370b2707140b13071302130b38773648173703287b132b0b370b27076407140b1307130b3878173703287b132b0b130b387817387b1b370b270b1307130 0 7 (119733510056430) box20987_4_gram41 box20987_4_gram42
private theorem box20987_4_gram40_checked : box20987_4_gram40.checkToFrom row20987Orientation.signs (fun _ => false) box20987_4_gram39_left = true :=
  Tree.checkToFrom_split_eq box20987_4_gram40_run box20987_4_gram40_left_eq box20987_4_gram40_right_eq box20987_4_gram41_checked box20987_4_gram42_checked

private def box20987_4_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_4_gram39_right.bind (run row20987Orientation.signs 32 0x71a6a176a195a785a783a5738573a143a762753287b132b0b370a260a74076407140b230b13085b991b8b387a38691b5a3759175a084a7647364a783a08384738173807398b2b53275327132703287b186b1b68132b0b670b370b27076407140b230b1307130213080b7b387a486a38692758473827381737532703287b186b1b68132b0b230b130b387817387b186b1b670b370b1307130b320))).map Grid.toRows)
private def box20987_4_gram43_run0 : Option (Grid 12) := box20987_4_gram43_run0Rows.map Grid.ofRows
private theorem box20987_4_gram43_run0_eq : (box20987_4_gram39_right.bind (run row20987Orientation.signs 32 0x71a6a176a195a785a783a5738573a143a762753287b132b0b370a260a74076407140b230b13085b991b8b387a38691b5a3759175a084a7647364a783a08384738173807398b2b53275327132703287b186b1b68132b0b670b370b27076407140b230b1307130213080b7b387a486a38692758473827381737532703287b186b1b68132b0b230b130b387817387b186b1b670b370b1307130b320)) = box20987_4_gram43_run0 := by decide +kernel

private def box20987_4_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_4_gram43_run0.bind (run row20987Orientation.signs 32 0x71a6a176a195a785a783a5738573a143a762753287b132b0b370a260a74076407140b230b13085b991b8b387a38691b5a3759175a084a7647364a783a08384738173807398b2b53275327132703287b186b1b68132b0b670b370))).map Grid.toRows)
private def box20987_4_gram43_run32 : Option (Grid 12) := box20987_4_gram43_run32Rows.map Grid.ofRows
private theorem box20987_4_gram43_run32_eq : (box20987_4_gram43_run0.bind (run row20987Orientation.signs 32 0x71a6a176a195a785a783a5738573a143a762753287b132b0b370a260a74076407140b230b13085b991b8b387a38691b5a3759175a084a7647364a783a08384738173807398b2b53275327132703287b186b1b68132b0b670b370)) = box20987_4_gram43_run32 := by decide +kernel

private def box20987_4_gram43_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_4_gram43_run32.bind (run row20987Orientation.signs 13 0x71a6a176a195a785a783a5738573a143a762753287b132b0b370))).map Grid.toRows)
private def box20987_4_gram43_run64 : Option (Grid 12) := box20987_4_gram43_run64Rows.map Grid.ofRows
private theorem box20987_4_gram43_run64_eq : (box20987_4_gram43_run32.bind (run row20987Orientation.signs 13 0x71a6a176a195a785a783a5738573a143a762753287b132b0b370)) = box20987_4_gram43_run64 := by decide +kernel

private theorem box20987_4_gram43_run : box20987_4_gram39_right.bind (run row20987Orientation.signs 77 0x71a6a176a195a785a783a5738573a143a762753287b132b0b370a260a74076407140b230b13085b991b8b387a38691b5a3759175a084a7647364a783a08384738173807398b2b53275327132703287b186b1b68132b0b670b370b27076407140b230b1307130213080b7b387a486a38692758473827381737532703287b186b1b68132b0b230b130b387817387b186b1b670b370b1307130b320) = box20987_4_gram43_run64 :=
  run_from_eq row20987Orientation.signs 32 45 0x71a6a176a195a785a783a5738573a143a762753287b132b0b370a260a74076407140b230b13085b991b8b387a38691b5a3759175a084a7647364a783a08384738173807398b2b53275327132703287b186b1b68132b0b670b370b27076407140b230b1307130213080b7b387a486a38692758473827381737532703287b186b1b68132b0b230b130b387817387b186b1b670b370b1307130b320 box20987_4_gram43_run0_eq (run_from_eq row20987Orientation.signs 32 13 0x71a6a176a195a785a783a5738573a143a762753287b132b0b370a260a74076407140b230b13085b991b8b387a38691b5a3759175a084a7647364a783a08384738173807398b2b53275327132703287b186b1b68132b0b670b370 box20987_4_gram43_run32_eq (box20987_4_gram43_run64_eq))

def box20987_4_gram43 : Tree 12 := .close 77 0x71a6a176a195a785a783a5738573a143a762753287b132b0b370a260a74076407140b230b13085b991b8b387a38691b5a3759175a084a7647364a783a08384738173807398b2b53275327132703287b186b1b68132b0b670b370b27076407140b230b1307130213080b7b387a486a38692758473827381737532703287b186b1b68132b0b230b130b387817387b186b1b670b370b1307130b320
private theorem box20987_4_gram43_checked : box20987_4_gram43.checkToFrom row20987Orientation.signs (fun _ => false) box20987_4_gram39_right = true :=
  Tree.checkToFrom_close_eq box20987_4_gram43_run (by decide +kernel)

def box20987_4_gram39 : Tree 12 := .split 43 0xb2707640b387736484636072a062703287b186b13270b1607640634071406140b13071306072703287b0b670b37032707640b375736460727532703232707640734063408073b67260727032b2703270764073407320 0 11 (151280423050725) box20987_4_gram40 box20987_4_gram43
private theorem box20987_4_gram39_checked : box20987_4_gram39.checkToFrom row20987Orientation.signs (fun _ => false) box20987_4_gram37_right = true :=
  Tree.checkToFrom_split_eq box20987_4_gram39_run box20987_4_gram39_left_eq box20987_4_gram39_right_eq box20987_4_gram40_checked box20987_4_gram43_checked

def box20987_4_gram37 : Tree 12 := .split 0 0x0 0 7 (107838212023309) box20987_4_gram38 box20987_4_gram39
private theorem box20987_4_gram37_checked : box20987_4_gram37.checkToFrom row20987Orientation.signs (fun _ => false) box20987_4_gram36_left = true :=
  Tree.checkToFrom_split_eq box20987_4_gram37_run box20987_4_gram37_left_eq box20987_4_gram37_right_eq box20987_4_gram38_checked box20987_4_gram39_checked

private theorem box20987_4_gram44_run : box20987_4_gram36_right.bind (run row20987Orientation.signs 0 0x0) = box20987_4_gram36_right :=
  run_from_zero row20987Orientation.signs 0 box20987_4_gram36_right

private def box20987_4_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_4_gram36_right 0 0 0 7 (107838212023309) false).map Grid.toRows)
private def box20987_4_gram44_left : Option (Grid 12) := box20987_4_gram44_leftRows.map Grid.ofRows
private theorem box20987_4_gram44_left_eq : splitChild? row20987Orientation.signs box20987_4_gram36_right 0 0 0 7 (107838212023309) false = box20987_4_gram44_left := by decide +kernel

private def box20987_4_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_4_gram36_right 0 0 0 7 (107838212023309) true).map Grid.toRows)
private def box20987_4_gram44_right : Option (Grid 12) := box20987_4_gram44_rightRows.map Grid.ofRows
private theorem box20987_4_gram44_right_eq : splitChild? row20987Orientation.signs box20987_4_gram36_right 0 0 0 7 (107838212023309) true = box20987_4_gram44_right := by decide +kernel

private def box20987_4_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_4_gram44_left.bind (run row20987Orientation.signs 25 0x87b18740b1408430813080b7b475b17571547054807387b1b571504154707540b1305410b17587b35073b370734071407130))).map Grid.toRows)
private def box20987_4_gram45_run0 : Option (Grid 12) := box20987_4_gram45_run0Rows.map Grid.ofRows
private theorem box20987_4_gram45_run0_eq : (box20987_4_gram44_left.bind (run row20987Orientation.signs 25 0x87b18740b1408430813080b7b475b17571547054807387b1b571504154707540b1305410b17587b35073b370734071407130)) = box20987_4_gram45_run0 := by decide +kernel

private theorem box20987_4_gram45_run : box20987_4_gram44_left.bind (run row20987Orientation.signs 25 0x87b18740b1408430813080b7b475b17571547054807387b1b571504154707540b1305410b17587b35073b370734071407130) = box20987_4_gram45_run0 :=
  box20987_4_gram45_run0_eq

def box20987_4_gram45 : Tree 12 := .close 25 0x87b18740b1408430813080b7b475b17571547054807387b1b571504154707540b1305410b17587b35073b370734071407130
private theorem box20987_4_gram45_checked : box20987_4_gram45.checkToFrom row20987Orientation.signs (fun _ => false) box20987_4_gram44_left = true :=
  Tree.checkToFrom_close_eq box20987_4_gram45_run (by decide +kernel)

private def box20987_4_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_4_gram44_right.bind (run row20987Orientation.signs 32 0x703280615021b370b270327076402130b375736421738463753270323270764063407140614073646072764060727032327076407340b67260727032b2703270764073407320))).map Grid.toRows)
private def box20987_4_gram46_run0 : Option (Grid 12) := box20987_4_gram46_run0Rows.map Grid.ofRows
private theorem box20987_4_gram46_run0_eq : (box20987_4_gram44_right.bind (run row20987Orientation.signs 32 0x703280615021b370b270327076402130b375736421738463753270323270764063407140614073646072764060727032327076407340b67260727032b2703270764073407320)) = box20987_4_gram46_run0 := by decide +kernel

private def box20987_4_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_4_gram46_run0.bind (run row20987Orientation.signs 3 0x703280615021))).map Grid.toRows)
private def box20987_4_gram46_run32 : Option (Grid 12) := box20987_4_gram46_run32Rows.map Grid.ofRows
private theorem box20987_4_gram46_run32_eq : (box20987_4_gram46_run0.bind (run row20987Orientation.signs 3 0x703280615021)) = box20987_4_gram46_run32 := by decide +kernel

private theorem box20987_4_gram46_run : box20987_4_gram44_right.bind (run row20987Orientation.signs 35 0x703280615021b370b270327076402130b375736421738463753270323270764063407140614073646072764060727032327076407340b67260727032b2703270764073407320) = box20987_4_gram46_run32 :=
  run_from_eq row20987Orientation.signs 32 3 0x703280615021b370b270327076402130b375736421738463753270323270764063407140614073646072764060727032327076407340b67260727032b2703270764073407320 box20987_4_gram46_run0_eq (box20987_4_gram46_run32_eq)

private def box20987_4_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_4_gram46_run32 0 0 0 11 (187516849465693) false).map Grid.toRows)
private def box20987_4_gram46_left : Option (Grid 12) := box20987_4_gram46_leftRows.map Grid.ofRows
private theorem box20987_4_gram46_left_eq : splitChild? row20987Orientation.signs box20987_4_gram46_run32 0 0 0 11 (187516849465693) false = box20987_4_gram46_left := by decide +kernel

private def box20987_4_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_4_gram46_run32 0 0 0 11 (187516849465693) true).map Grid.toRows)
private def box20987_4_gram46_right : Option (Grid 12) := box20987_4_gram46_rightRows.map Grid.ofRows
private theorem box20987_4_gram46_right_eq : splitChild? row20987Orientation.signs box20987_4_gram46_run32 0 0 0 11 (187516849465693) true = box20987_4_gram46_right := by decide +kernel

private def box20987_4_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_4_gram46_left.bind (run row20987Orientation.signs 32 0x81a6a195a584a5738573917381739753a1437532713287b186b1b68132b0b3708430b230b130213085b9a7b893b891b880b7b38793b6a486a38697b591b5a764847381738073b672b5327532703287b186b1b681987132b08430b230b13080b7b38797b591b581738073753287b186b187b0b670b370b2703270b1307130b5205410))).map Grid.toRows)
private def box20987_4_gram47_run0 : Option (Grid 12) := box20987_4_gram47_run0Rows.map Grid.ofRows
private theorem box20987_4_gram47_run0_eq : (box20987_4_gram46_left.bind (run row20987Orientation.signs 32 0x81a6a195a584a5738573917381739753a1437532713287b186b1b68132b0b3708430b230b130213085b9a7b893b891b880b7b38793b6a486a38697b591b5a764847381738073b672b5327532703287b186b1b681987132b08430b230b13080b7b38797b591b581738073753287b186b187b0b670b370b2703270b1307130b5205410)) = box20987_4_gram47_run0 := by decide +kernel

private def box20987_4_gram47_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_4_gram47_run0.bind (run row20987Orientation.signs 32 0x81a6a195a584a5738573917381739753a1437532713287b186b1b68132b0b3708430b230b130213085b9a7b893b891b880b7b38793b6a486a38697b591b5a7648473))).map Grid.toRows)
private def box20987_4_gram47_run32 : Option (Grid 12) := box20987_4_gram47_run32Rows.map Grid.ofRows
private theorem box20987_4_gram47_run32_eq : (box20987_4_gram47_run0.bind (run row20987Orientation.signs 32 0x81a6a195a584a5738573917381739753a1437532713287b186b1b68132b0b3708430b230b130213085b9a7b893b891b880b7b38793b6a486a38697b591b5a7648473)) = box20987_4_gram47_run32 := by decide +kernel

private def box20987_4_gram47_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_4_gram47_run32.bind (run row20987Orientation.signs 1 0x81a6))).map Grid.toRows)
private def box20987_4_gram47_run64 : Option (Grid 12) := box20987_4_gram47_run64Rows.map Grid.ofRows
private theorem box20987_4_gram47_run64_eq : (box20987_4_gram47_run32.bind (run row20987Orientation.signs 1 0x81a6)) = box20987_4_gram47_run64 := by decide +kernel

private theorem box20987_4_gram47_run : box20987_4_gram46_left.bind (run row20987Orientation.signs 65 0x81a6a195a584a5738573917381739753a1437532713287b186b1b68132b0b3708430b230b130213085b9a7b893b891b880b7b38793b6a486a38697b591b5a764847381738073b672b5327532703287b186b1b681987132b08430b230b13080b7b38797b591b581738073753287b186b187b0b670b370b2703270b1307130b5205410) = box20987_4_gram47_run64 :=
  run_from_eq row20987Orientation.signs 32 33 0x81a6a195a584a5738573917381739753a1437532713287b186b1b68132b0b3708430b230b130213085b9a7b893b891b880b7b38793b6a486a38697b591b5a764847381738073b672b5327532703287b186b1b681987132b08430b230b13080b7b38797b591b581738073753287b186b187b0b670b370b2703270b1307130b5205410 box20987_4_gram47_run0_eq (run_from_eq row20987Orientation.signs 32 1 0x81a6a195a584a5738573917381739753a1437532713287b186b1b68132b0b3708430b230b130213085b9a7b893b891b880b7b38793b6a486a38697b591b5a7648473 box20987_4_gram47_run32_eq (box20987_4_gram47_run64_eq))

def box20987_4_gram47 : Tree 12 := .close 65 0x81a6a195a584a5738573917381739753a1437532713287b186b1b68132b0b3708430b230b130213085b9a7b893b891b880b7b38793b6a486a38697b591b5a764847381738073b672b5327532703287b186b1b681987132b08430b230b13080b7b38797b591b581738073753287b186b187b0b670b370b2703270b1307130b5205410
private theorem box20987_4_gram47_checked : box20987_4_gram47.checkToFrom row20987Orientation.signs (fun _ => false) box20987_4_gram46_left = true :=
  Tree.checkToFrom_close_eq box20987_4_gram47_run (by decide +kernel)

private def box20987_4_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_4_gram46_right.bind (run row20987Orientation.signs 32 0x81a6a195a584a164a57385739173843085b9a7b893b891b880b7a486a76484738073b53287b186b1b68198718430b230b130a3b893b780b7b387a48697b591b58073b672753287b186b1b68187b0b670b570b370b2703270b230b1307130b3205410))).map Grid.toRows)
private def box20987_4_gram48_run0 : Option (Grid 12) := box20987_4_gram48_run0Rows.map Grid.ofRows
private theorem box20987_4_gram48_run0_eq : (box20987_4_gram46_right.bind (run row20987Orientation.signs 32 0x81a6a195a584a164a57385739173843085b9a7b893b891b880b7a486a76484738073b53287b186b1b68198718430b230b130a3b893b780b7b387a48697b591b58073b672753287b186b1b68187b0b670b570b370b2703270b230b1307130b3205410)) = box20987_4_gram48_run0 := by decide +kernel

private def box20987_4_gram48_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_4_gram48_run0.bind (run row20987Orientation.signs 17 0x81a6a195a584a164a57385739173843085b9a7b893b891b880b7a486a76484738073))).map Grid.toRows)
private def box20987_4_gram48_run32 : Option (Grid 12) := box20987_4_gram48_run32Rows.map Grid.ofRows
private theorem box20987_4_gram48_run32_eq : (box20987_4_gram48_run0.bind (run row20987Orientation.signs 17 0x81a6a195a584a164a57385739173843085b9a7b893b891b880b7a486a76484738073)) = box20987_4_gram48_run32 := by decide +kernel

private theorem box20987_4_gram48_run : box20987_4_gram46_right.bind (run row20987Orientation.signs 49 0x81a6a195a584a164a57385739173843085b9a7b893b891b880b7a486a76484738073b53287b186b1b68198718430b230b130a3b893b780b7b387a48697b591b58073b672753287b186b1b68187b0b670b570b370b2703270b230b1307130b3205410) = box20987_4_gram48_run32 :=
  run_from_eq row20987Orientation.signs 32 17 0x81a6a195a584a164a57385739173843085b9a7b893b891b880b7a486a76484738073b53287b186b1b68198718430b230b130a3b893b780b7b387a48697b591b58073b672753287b186b1b68187b0b670b570b370b2703270b230b1307130b3205410 box20987_4_gram48_run0_eq (box20987_4_gram48_run32_eq)

def box20987_4_gram48 : Tree 12 := .close 49 0x81a6a195a584a164a57385739173843085b9a7b893b891b880b7a486a76484738073b53287b186b1b68198718430b230b130a3b893b780b7b387a48697b591b58073b672753287b186b1b68187b0b670b570b370b2703270b230b1307130b3205410
private theorem box20987_4_gram48_checked : box20987_4_gram48.checkToFrom row20987Orientation.signs (fun _ => false) box20987_4_gram46_right = true :=
  Tree.checkToFrom_close_eq box20987_4_gram48_run (by decide +kernel)

def box20987_4_gram46 : Tree 12 := .split 35 0x703280615021b370b270327076402130b375736421738463753270323270764063407140614073646072764060727032327076407340b67260727032b2703270764073407320 0 11 (187516849465693) box20987_4_gram47 box20987_4_gram48
private theorem box20987_4_gram46_checked : box20987_4_gram46.checkToFrom row20987Orientation.signs (fun _ => false) box20987_4_gram44_right = true :=
  Tree.checkToFrom_split_eq box20987_4_gram46_run box20987_4_gram46_left_eq box20987_4_gram46_right_eq box20987_4_gram47_checked box20987_4_gram48_checked

def box20987_4_gram44 : Tree 12 := .split 0 0x0 0 7 (107838212023309) box20987_4_gram45 box20987_4_gram46
private theorem box20987_4_gram44_checked : box20987_4_gram44.checkToFrom row20987Orientation.signs (fun _ => false) box20987_4_gram36_right = true :=
  Tree.checkToFrom_split_eq box20987_4_gram44_run box20987_4_gram44_left_eq box20987_4_gram44_right_eq box20987_4_gram45_checked box20987_4_gram46_checked

def box20987_4_gram36 : Tree 12 := .split 1 0xb375 0 11 (169398636258209) box20987_4_gram37 box20987_4_gram44
private theorem box20987_4_gram36_checked : box20987_4_gram36.checkToFrom row20987Orientation.signs (fun _ => false) box20987_4_gram34_right = true :=
  Tree.checkToFrom_split_eq box20987_4_gram36_run box20987_4_gram36_left_eq box20987_4_gram36_right_eq box20987_4_gram37_checked box20987_4_gram44_checked

def box20987_4_gram34 : Tree 12 := .split 0 0x0 0 7 (82698574514024) box20987_4_gram35 box20987_4_gram36
theorem box20987_4_gram34_checked : box20987_4_gram34.checkToFrom row20987Orientation.signs (fun _ => false) box20987_4_gram14_right = true :=
  Tree.checkToFrom_split_eq box20987_4_gram34_run box20987_4_gram34_left_eq box20987_4_gram34_right_eq box20987_4_gram35_checked box20987_4_gram36_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
