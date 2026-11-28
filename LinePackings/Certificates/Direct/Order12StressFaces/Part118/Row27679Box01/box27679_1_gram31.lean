module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box01.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box01.Bounds

/-! # Gram checks for row 27679 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27679_1_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_1_gram13_right.bind (run row27679Orientation.signs 3 0xb38473414031))).map Grid.toRows)
private def box27679_1_gram31_run0 : Option (Grid 12) := box27679_1_gram31_run0Rows.map Grid.ofRows
private theorem box27679_1_gram31_run0_eq : (box27679_1_gram13_right.bind (run row27679Orientation.signs 3 0xb38473414031)) = box27679_1_gram31_run0 := by decide +kernel

private theorem box27679_1_gram31_run : box27679_1_gram13_right.bind (run row27679Orientation.signs 3 0xb38473414031) = box27679_1_gram31_run0 :=
  box27679_1_gram31_run0_eq

private def box27679_1_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_1_gram31_run0 0 0 1 7 (-123588787758725) false).map Grid.toRows)
private def box27679_1_gram31_left : Option (Grid 12) := box27679_1_gram31_leftRows.map Grid.ofRows
private theorem box27679_1_gram31_left_eq : splitChild? row27679Orientation.signs box27679_1_gram31_run0 0 0 1 7 (-123588787758725) false = box27679_1_gram31_left := by decide +kernel

private def box27679_1_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_1_gram31_run0 0 0 1 7 (-123588787758725) true).map Grid.toRows)
private def box27679_1_gram31_right : Option (Grid 12) := box27679_1_gram31_rightRows.map Grid.ofRows
private theorem box27679_1_gram31_right_eq : splitChild? row27679Orientation.signs box27679_1_gram31_run0 0 0 1 7 (-123588787758725) true = box27679_1_gram31_right := by decide +kernel

private def box27679_1_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_1_gram31_left.bind (run row27679Orientation.signs 32 0x75a375bab5405073547175bab5405073547175bab5405073547175bab5405073547175baa397b7939740b540b0839073507380437041703140319740a387547143717341973175317031))).map Grid.toRows)
private def box27679_1_gram32_run0 : Option (Grid 12) := box27679_1_gram32_run0Rows.map Grid.ofRows
private theorem box27679_1_gram32_run0_eq : (box27679_1_gram31_left.bind (run row27679Orientation.signs 32 0x75a375bab5405073547175bab5405073547175bab5405073547175bab5405073547175baa397b7939740b540b0839073507380437041703140319740a387547143717341973175317031)) = box27679_1_gram32_run0 := by decide +kernel

private def box27679_1_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_1_gram32_run0.bind (run row27679Orientation.signs 5 0x75a375bab54050735471))).map Grid.toRows)
private def box27679_1_gram32_run32 : Option (Grid 12) := box27679_1_gram32_run32Rows.map Grid.ofRows
private theorem box27679_1_gram32_run32_eq : (box27679_1_gram32_run0.bind (run row27679Orientation.signs 5 0x75a375bab54050735471)) = box27679_1_gram32_run32 := by decide +kernel

private theorem box27679_1_gram32_run : box27679_1_gram31_left.bind (run row27679Orientation.signs 37 0x75a375bab5405073547175bab5405073547175bab5405073547175bab5405073547175baa397b7939740b540b0839073507380437041703140319740a387547143717341973175317031) = box27679_1_gram32_run32 :=
  run_from_eq row27679Orientation.signs 32 5 0x75a375bab5405073547175bab5405073547175bab5405073547175bab5405073547175baa397b7939740b540b0839073507380437041703140319740a387547143717341973175317031 box27679_1_gram32_run0_eq (box27679_1_gram32_run32_eq)

private def box27679_1_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_1_gram32_run32 0 0 3 4 (179756333987937) false).map Grid.toRows)
private def box27679_1_gram32_left : Option (Grid 12) := box27679_1_gram32_leftRows.map Grid.ofRows
private theorem box27679_1_gram32_left_eq : splitChild? row27679Orientation.signs box27679_1_gram32_run32 0 0 3 4 (179756333987937) false = box27679_1_gram32_left := by decide +kernel

private def box27679_1_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_1_gram32_run32 0 0 3 4 (179756333987937) true).map Grid.toRows)
private def box27679_1_gram32_right : Option (Grid 12) := box27679_1_gram32_rightRows.map Grid.ofRows
private theorem box27679_1_gram32_right_eq : splitChild? row27679Orientation.signs box27679_1_gram32_run32 0 0 3 4 (179756333987937) true = box27679_1_gram32_right := by decide +kernel

private def box27679_1_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_1_gram32_left.bind (run row27679Orientation.signs 32 0x40baa0b7b097b7a5a475b584b084b754b054a05470545073857154715371a051b49075bab5a7b7a5a475a175b584b084b054857154715041b490974075bab79390739740b540b0848473904380435471704150414031))).map Grid.toRows)
private def box27679_1_gram33_run0 : Option (Grid 12) := box27679_1_gram33_run0Rows.map Grid.ofRows
private theorem box27679_1_gram33_run0_eq : (box27679_1_gram32_left.bind (run row27679Orientation.signs 32 0x40baa0b7b097b7a5a475b584b084b754b054a05470545073857154715371a051b49075bab5a7b7a5a475a175b584b084b054857154715041b490974075bab79390739740b540b0848473904380435471704150414031)) = box27679_1_gram33_run0 := by decide +kernel

private def box27679_1_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_1_gram33_run0.bind (run row27679Orientation.signs 11 0x40baa0b7b097b7a5a475b584b084b754b054a0547054))).map Grid.toRows)
private def box27679_1_gram33_run32 : Option (Grid 12) := box27679_1_gram33_run32Rows.map Grid.ofRows
private theorem box27679_1_gram33_run32_eq : (box27679_1_gram33_run0.bind (run row27679Orientation.signs 11 0x40baa0b7b097b7a5a475b584b084b754b054a0547054)) = box27679_1_gram33_run32 := by decide +kernel

private theorem box27679_1_gram33_run : box27679_1_gram32_left.bind (run row27679Orientation.signs 43 0x40baa0b7b097b7a5a475b584b084b754b054a05470545073857154715371a051b49075bab5a7b7a5a475a175b584b084b054857154715041b490974075bab79390739740b540b0848473904380435471704150414031) = box27679_1_gram33_run32 :=
  run_from_eq row27679Orientation.signs 32 11 0x40baa0b7b097b7a5a475b584b084b754b054a05470545073857154715371a051b49075bab5a7b7a5a475a175b584b084b054857154715041b490974075bab79390739740b540b0848473904380435471704150414031 box27679_1_gram33_run0_eq (box27679_1_gram33_run32_eq)

def box27679_1_gram33 : Tree 12 := .close 43 0x40baa0b7b097b7a5a475b584b084b754b054a05470545073857154715371a051b49075bab5a7b7a5a475a175b584b084b054857154715041b490974075bab79390739740b540b0848473904380435471704150414031
private theorem box27679_1_gram33_checked : box27679_1_gram33.checkToFrom row27679Orientation.signs (fun _ => false) box27679_1_gram32_left = true :=
  Tree.checkToFrom_close_eq box27679_1_gram33_run (by decide +kernel)

private def box27679_1_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_1_gram32_right.bind (run row27679Orientation.signs 1 0x4173))).map Grid.toRows)
private def box27679_1_gram34_run0 : Option (Grid 12) := box27679_1_gram34_run0Rows.map Grid.ofRows
private theorem box27679_1_gram34_run0_eq : (box27679_1_gram32_right.bind (run row27679Orientation.signs 1 0x4173)) = box27679_1_gram34_run0 := by decide +kernel

private theorem box27679_1_gram34_run : box27679_1_gram32_right.bind (run row27679Orientation.signs 1 0x4173) = box27679_1_gram34_run0 :=
  box27679_1_gram34_run0_eq

def box27679_1_gram34 : Tree 12 := .close 1 0x4173
private theorem box27679_1_gram34_checked : box27679_1_gram34.checkToFrom row27679Orientation.signs (fun _ => false) box27679_1_gram32_right = true :=
  Tree.checkToFrom_close_eq box27679_1_gram34_run (by decide +kernel)

def box27679_1_gram32 : Tree 12 := .split 37 0x75a375bab5405073547175bab5405073547175bab5405073547175bab5405073547175baa397b7939740b540b0839073507380437041703140319740a387547143717341973175317031 3 4 (179756333987937) box27679_1_gram33 box27679_1_gram34
private theorem box27679_1_gram32_checked : box27679_1_gram32.checkToFrom row27679Orientation.signs (fun _ => false) box27679_1_gram31_left = true :=
  Tree.checkToFrom_split_eq box27679_1_gram32_run box27679_1_gram32_left_eq box27679_1_gram32_right_eq box27679_1_gram33_checked box27679_1_gram34_checked

private theorem box27679_1_gram35_run : box27679_1_gram31_right.bind (run row27679Orientation.signs 0 0x0) = box27679_1_gram31_right :=
  run_from_zero row27679Orientation.signs 0 box27679_1_gram31_right

private def box27679_1_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_1_gram31_right 0 0 3 4 (182382456317092) false).map Grid.toRows)
private def box27679_1_gram35_left : Option (Grid 12) := box27679_1_gram35_leftRows.map Grid.ofRows
private theorem box27679_1_gram35_left_eq : splitChild? row27679Orientation.signs box27679_1_gram31_right 0 0 3 4 (182382456317092) false = box27679_1_gram35_left := by decide +kernel

private def box27679_1_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_1_gram31_right 0 0 3 4 (182382456317092) true).map Grid.toRows)
private def box27679_1_gram35_right : Option (Grid 12) := box27679_1_gram35_rightRows.map Grid.ofRows
private theorem box27679_1_gram35_right_eq : splitChild? row27679Orientation.signs box27679_1_gram31_right 0 0 3 4 (182382456317092) true = box27679_1_gram35_right := by decide +kernel

private def box27679_1_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_1_gram35_left.bind (run row27679Orientation.signs 5 0xb084b083914380434031))).map Grid.toRows)
private def box27679_1_gram36_run0 : Option (Grid 12) := box27679_1_gram36_run0Rows.map Grid.ofRows
private theorem box27679_1_gram36_run0_eq : (box27679_1_gram35_left.bind (run row27679Orientation.signs 5 0xb084b083914380434031)) = box27679_1_gram36_run0 := by decide +kernel

private theorem box27679_1_gram36_run : box27679_1_gram35_left.bind (run row27679Orientation.signs 5 0xb084b083914380434031) = box27679_1_gram36_run0 :=
  box27679_1_gram36_run0_eq

private def box27679_1_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_1_gram36_run0 0 0 1 7 (-112697982405817) false).map Grid.toRows)
private def box27679_1_gram36_left : Option (Grid 12) := box27679_1_gram36_leftRows.map Grid.ofRows
private theorem box27679_1_gram36_left_eq : splitChild? row27679Orientation.signs box27679_1_gram36_run0 0 0 1 7 (-112697982405817) false = box27679_1_gram36_left := by decide +kernel

private def box27679_1_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_1_gram36_run0 0 0 1 7 (-112697982405817) true).map Grid.toRows)
private def box27679_1_gram36_right : Option (Grid 12) := box27679_1_gram36_rightRows.map Grid.ofRows
private theorem box27679_1_gram36_right_eq : splitChild? row27679Orientation.signs box27679_1_gram36_run0 0 0 1 7 (-112697982405817) true = box27679_1_gram36_right := by decide +kernel

private def box27679_1_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_1_gram36_left.bind (run row27679Orientation.signs 32 0x75ba85a76397b584a854756376537632a471547175ba85a76397a175b584765375ba85a7b584547175ba85a7b584547175bab584547185a775a375baa397b5845471914075ba85a7b54075bab7935471a821974075bab793217390737563763232709740b54050417031a3875471827173417041))).map Grid.toRows)
private def box27679_1_gram37_run0 : Option (Grid 12) := box27679_1_gram37_run0Rows.map Grid.ofRows
private theorem box27679_1_gram37_run0_eq : (box27679_1_gram36_left.bind (run row27679Orientation.signs 32 0x75ba85a76397b584a854756376537632a471547175ba85a76397a175b584765375ba85a7b584547175ba85a7b584547175bab584547185a775a375baa397b5845471914075ba85a7b54075bab7935471a821974075bab793217390737563763232709740b54050417031a3875471827173417041)) = box27679_1_gram37_run0 := by decide +kernel

private def box27679_1_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_1_gram37_run0.bind (run row27679Orientation.signs 26 0x75ba85a76397b584a854756376537632a471547175ba85a76397a175b584765375ba85a7b584547175ba85a7b584547175bab584))).map Grid.toRows)
private def box27679_1_gram37_run32 : Option (Grid 12) := box27679_1_gram37_run32Rows.map Grid.ofRows
private theorem box27679_1_gram37_run32_eq : (box27679_1_gram37_run0.bind (run row27679Orientation.signs 26 0x75ba85a76397b584a854756376537632a471547175ba85a76397a175b584765375ba85a7b584547175ba85a7b584547175bab584)) = box27679_1_gram37_run32 := by decide +kernel

private theorem box27679_1_gram37_run : box27679_1_gram36_left.bind (run row27679Orientation.signs 58 0x75ba85a76397b584a854756376537632a471547175ba85a76397a175b584765375ba85a7b584547175ba85a7b584547175bab584547185a775a375baa397b5845471914075ba85a7b54075bab7935471a821974075bab793217390737563763232709740b54050417031a3875471827173417041) = box27679_1_gram37_run32 :=
  run_from_eq row27679Orientation.signs 32 26 0x75ba85a76397b584a854756376537632a471547175ba85a76397a175b584765375ba85a7b584547175ba85a7b584547175bab584547185a775a375baa397b5845471914075ba85a7b54075bab7935471a821974075bab793217390737563763232709740b54050417031a3875471827173417041 box27679_1_gram37_run0_eq (box27679_1_gram37_run32_eq)

private def box27679_1_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_1_gram37_run32 0 0 3 4 (173077264082541) false).map Grid.toRows)
private def box27679_1_gram37_left : Option (Grid 12) := box27679_1_gram37_leftRows.map Grid.ofRows
private theorem box27679_1_gram37_left_eq : splitChild? row27679Orientation.signs box27679_1_gram37_run32 0 0 3 4 (173077264082541) false = box27679_1_gram37_left := by decide +kernel

private def box27679_1_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_1_gram37_run32 0 0 3 4 (173077264082541) true).map Grid.toRows)
private def box27679_1_gram37_right : Option (Grid 12) := box27679_1_gram37_rightRows.map Grid.ofRows
private theorem box27679_1_gram37_right_eq : splitChild? row27679Orientation.signs box27679_1_gram37_run32 0 0 3 4 (173077264082541) true = box27679_1_gram37_right := by decide +kernel

private def box27679_1_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_1_gram37_left.bind (run row27679Orientation.signs 25 0x71baa1b8b1a7b7a5a175a854b793b19375637632a47132709740914075ba6397a175b5847653914390437632547170414031))).map Grid.toRows)
private def box27679_1_gram38_run0 : Option (Grid 12) := box27679_1_gram38_run0Rows.map Grid.ofRows
private theorem box27679_1_gram38_run0_eq : (box27679_1_gram37_left.bind (run row27679Orientation.signs 25 0x71baa1b8b1a7b7a5a175a854b793b19375637632a47132709740914075ba6397a175b5847653914390437632547170414031)) = box27679_1_gram38_run0 := by decide +kernel

private theorem box27679_1_gram38_run : box27679_1_gram37_left.bind (run row27679Orientation.signs 25 0x71baa1b8b1a7b7a5a175a854b793b19375637632a47132709740914075ba6397a175b5847653914390437632547170414031) = box27679_1_gram38_run0 :=
  box27679_1_gram38_run0_eq

def box27679_1_gram38 : Tree 12 := .close 25 0x71baa1b8b1a7b7a5a175a854b793b19375637632a47132709740914075ba6397a175b5847653914390437632547170414031
private theorem box27679_1_gram38_checked : box27679_1_gram38.checkToFrom row27679Orientation.signs (fun _ => false) box27679_1_gram37_left = true :=
  Tree.checkToFrom_close_eq box27679_1_gram38_run (by decide +kernel)

private def box27679_1_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_1_gram37_right.bind (run row27679Orientation.signs 19 0x73525371327075bab5a75296b7a5b584b7938473927352737563974395715471734170414031))).map Grid.toRows)
private def box27679_1_gram39_run0 : Option (Grid 12) := box27679_1_gram39_run0Rows.map Grid.ofRows
private theorem box27679_1_gram39_run0_eq : (box27679_1_gram37_right.bind (run row27679Orientation.signs 19 0x73525371327075bab5a75296b7a5b584b7938473927352737563974395715471734170414031)) = box27679_1_gram39_run0 := by decide +kernel

private theorem box27679_1_gram39_run : box27679_1_gram37_right.bind (run row27679Orientation.signs 19 0x73525371327075bab5a75296b7a5b584b7938473927352737563974395715471734170414031) = box27679_1_gram39_run0 :=
  box27679_1_gram39_run0_eq

def box27679_1_gram39 : Tree 12 := .close 19 0x73525371327075bab5a75296b7a5b584b7938473927352737563974395715471734170414031
private theorem box27679_1_gram39_checked : box27679_1_gram39.checkToFrom row27679Orientation.signs (fun _ => false) box27679_1_gram37_right = true :=
  Tree.checkToFrom_close_eq box27679_1_gram39_run (by decide +kernel)

def box27679_1_gram37 : Tree 12 := .split 58 0x75ba85a76397b584a854756376537632a471547175ba85a76397a175b584765375ba85a7b584547175ba85a7b584547175bab584547185a775a375baa397b5845471914075ba85a7b54075bab7935471a821974075bab793217390737563763232709740b54050417031a3875471827173417041 3 4 (173077264082541) box27679_1_gram38 box27679_1_gram39
private theorem box27679_1_gram37_checked : box27679_1_gram37.checkToFrom row27679Orientation.signs (fun _ => false) box27679_1_gram36_left = true :=
  Tree.checkToFrom_split_eq box27679_1_gram37_run box27679_1_gram37_left_eq box27679_1_gram37_right_eq box27679_1_gram38_checked box27679_1_gram39_checked

private def box27679_1_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_1_gram36_right.bind (run row27679Orientation.signs 4 0x3270547173417041))).map Grid.toRows)
private def box27679_1_gram40_run0 : Option (Grid 12) := box27679_1_gram40_run0Rows.map Grid.ofRows
private theorem box27679_1_gram40_run0_eq : (box27679_1_gram36_right.bind (run row27679Orientation.signs 4 0x3270547173417041)) = box27679_1_gram40_run0 := by decide +kernel

private theorem box27679_1_gram40_run : box27679_1_gram36_right.bind (run row27679Orientation.signs 4 0x3270547173417041) = box27679_1_gram40_run0 :=
  box27679_1_gram40_run0_eq

private def box27679_1_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_1_gram40_run0 0 0 3 4 (173077264082541) false).map Grid.toRows)
private def box27679_1_gram40_left : Option (Grid 12) := box27679_1_gram40_leftRows.map Grid.ofRows
private theorem box27679_1_gram40_left_eq : splitChild? row27679Orientation.signs box27679_1_gram40_run0 0 0 3 4 (173077264082541) false = box27679_1_gram40_left := by decide +kernel

private def box27679_1_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_1_gram40_run0 0 0 3 4 (173077264082541) true).map Grid.toRows)
private def box27679_1_gram40_right : Option (Grid 12) := box27679_1_gram40_rightRows.map Grid.ofRows
private theorem box27679_1_gram40_right_eq : splitChild? row27679Orientation.signs box27679_1_gram40_run0 0 0 3 4 (173077264082541) true = box27679_1_gram40_right := by decide +kernel

private def box27679_1_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_1_gram40_left.bind (run row27679Orientation.signs 32 0xa1b8b1a781a7a165a673a173a352a821a321b790b1906197a175b08475a3756352637632a13275baa3976397b1932173b54376325471b790b49032709740a387b08475639143904380437632734170414031))).map Grid.toRows)
private def box27679_1_gram41_run0 : Option (Grid 12) := box27679_1_gram41_run0Rows.map Grid.ofRows
private theorem box27679_1_gram41_run0_eq : (box27679_1_gram40_left.bind (run row27679Orientation.signs 32 0xa1b8b1a781a7a165a673a173a352a821a321b790b1906197a175b08475a3756352637632a13275baa3976397b1932173b54376325471b790b49032709740a387b08475639143904380437632734170414031)) = box27679_1_gram41_run0 := by decide +kernel

private def box27679_1_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_1_gram41_run0.bind (run row27679Orientation.signs 9 0xa1b8b1a781a7a165a673a173a352a821a321))).map Grid.toRows)
private def box27679_1_gram41_run32 : Option (Grid 12) := box27679_1_gram41_run32Rows.map Grid.ofRows
private theorem box27679_1_gram41_run32_eq : (box27679_1_gram41_run0.bind (run row27679Orientation.signs 9 0xa1b8b1a781a7a165a673a173a352a821a321)) = box27679_1_gram41_run32 := by decide +kernel

private theorem box27679_1_gram41_run : box27679_1_gram40_left.bind (run row27679Orientation.signs 41 0xa1b8b1a781a7a165a673a173a352a821a321b790b1906197a175b08475a3756352637632a13275baa3976397b1932173b54376325471b790b49032709740a387b08475639143904380437632734170414031) = box27679_1_gram41_run32 :=
  run_from_eq row27679Orientation.signs 32 9 0xa1b8b1a781a7a165a673a173a352a821a321b790b1906197a175b08475a3756352637632a13275baa3976397b1932173b54376325471b790b49032709740a387b08475639143904380437632734170414031 box27679_1_gram41_run0_eq (box27679_1_gram41_run32_eq)

def box27679_1_gram41 : Tree 12 := .close 41 0xa1b8b1a781a7a165a673a173a352a821a321b790b1906197a175b08475a3756352637632a13275baa3976397b1932173b54376325471b790b49032709740a387b08475639143904380437632734170414031
private theorem box27679_1_gram41_checked : box27679_1_gram41.checkToFrom row27679Orientation.signs (fun _ => false) box27679_1_gram40_left = true :=
  Tree.checkToFrom_close_eq box27679_1_gram41_run (by decide +kernel)

private def box27679_1_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_1_gram40_right.bind (run row27679Orientation.signs 30 0xb1a7b7a5a17575a37563b571b54075baa397639775637632b790b490b1903270b7409740b540a387b184b084b1938473914390438043734170414031))).map Grid.toRows)
private def box27679_1_gram42_run0 : Option (Grid 12) := box27679_1_gram42_run0Rows.map Grid.ofRows
private theorem box27679_1_gram42_run0_eq : (box27679_1_gram40_right.bind (run row27679Orientation.signs 30 0xb1a7b7a5a17575a37563b571b54075baa397639775637632b790b490b1903270b7409740b540a387b184b084b1938473914390438043734170414031)) = box27679_1_gram42_run0 := by decide +kernel

private theorem box27679_1_gram42_run : box27679_1_gram40_right.bind (run row27679Orientation.signs 30 0xb1a7b7a5a17575a37563b571b54075baa397639775637632b790b490b1903270b7409740b540a387b184b084b1938473914390438043734170414031) = box27679_1_gram42_run0 :=
  box27679_1_gram42_run0_eq

def box27679_1_gram42 : Tree 12 := .close 30 0xb1a7b7a5a17575a37563b571b54075baa397639775637632b790b490b1903270b7409740b540a387b184b084b1938473914390438043734170414031
private theorem box27679_1_gram42_checked : box27679_1_gram42.checkToFrom row27679Orientation.signs (fun _ => false) box27679_1_gram40_right = true :=
  Tree.checkToFrom_close_eq box27679_1_gram42_run (by decide +kernel)

def box27679_1_gram40 : Tree 12 := .split 4 0x3270547173417041 3 4 (173077264082541) box27679_1_gram41 box27679_1_gram42
private theorem box27679_1_gram40_checked : box27679_1_gram40.checkToFrom row27679Orientation.signs (fun _ => false) box27679_1_gram36_right = true :=
  Tree.checkToFrom_split_eq box27679_1_gram40_run box27679_1_gram40_left_eq box27679_1_gram40_right_eq box27679_1_gram41_checked box27679_1_gram42_checked

def box27679_1_gram36 : Tree 12 := .split 5 0xb084b083914380434031 1 7 (-112697982405817) box27679_1_gram37 box27679_1_gram40
private theorem box27679_1_gram36_checked : box27679_1_gram36.checkToFrom row27679Orientation.signs (fun _ => false) box27679_1_gram35_left = true :=
  Tree.checkToFrom_split_eq box27679_1_gram36_run box27679_1_gram36_left_eq box27679_1_gram36_right_eq box27679_1_gram37_checked box27679_1_gram40_checked

private def box27679_1_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_1_gram35_right.bind (run row27679Orientation.signs 1 0x4173))).map Grid.toRows)
private def box27679_1_gram43_run0 : Option (Grid 12) := box27679_1_gram43_run0Rows.map Grid.ofRows
private theorem box27679_1_gram43_run0_eq : (box27679_1_gram35_right.bind (run row27679Orientation.signs 1 0x4173)) = box27679_1_gram43_run0 := by decide +kernel

private theorem box27679_1_gram43_run : box27679_1_gram35_right.bind (run row27679Orientation.signs 1 0x4173) = box27679_1_gram43_run0 :=
  box27679_1_gram43_run0_eq

def box27679_1_gram43 : Tree 12 := .close 1 0x4173
private theorem box27679_1_gram43_checked : box27679_1_gram43.checkToFrom row27679Orientation.signs (fun _ => false) box27679_1_gram35_right = true :=
  Tree.checkToFrom_close_eq box27679_1_gram43_run (by decide +kernel)

def box27679_1_gram35 : Tree 12 := .split 0 0x0 3 4 (182382456317092) box27679_1_gram36 box27679_1_gram43
private theorem box27679_1_gram35_checked : box27679_1_gram35.checkToFrom row27679Orientation.signs (fun _ => false) box27679_1_gram31_right = true :=
  Tree.checkToFrom_split_eq box27679_1_gram35_run box27679_1_gram35_left_eq box27679_1_gram35_right_eq box27679_1_gram36_checked box27679_1_gram43_checked

def box27679_1_gram31 : Tree 12 := .split 3 0xb38473414031 1 7 (-123588787758725) box27679_1_gram32 box27679_1_gram35
theorem box27679_1_gram31_checked : box27679_1_gram31.checkToFrom row27679Orientation.signs (fun _ => false) box27679_1_gram13_right = true :=
  Tree.checkToFrom_split_eq box27679_1_gram31_run box27679_1_gram31_left_eq box27679_1_gram31_right_eq box27679_1_gram32_checked box27679_1_gram35_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
