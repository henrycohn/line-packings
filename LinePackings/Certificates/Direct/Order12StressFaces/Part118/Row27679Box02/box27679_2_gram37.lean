module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box02.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box02.Bounds

/-! # Gram checks for row 27679 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27679_2_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_2_gram13_right.bind (run row27679Orientation.signs 1 0xb384))).map Grid.toRows)
private def box27679_2_gram37_run0 : Option (Grid 12) := box27679_2_gram37_run0Rows.map Grid.ofRows
private theorem box27679_2_gram37_run0_eq : (box27679_2_gram13_right.bind (run row27679Orientation.signs 1 0xb384)) = box27679_2_gram37_run0 := by decide +kernel

private theorem box27679_2_gram37_run : box27679_2_gram13_right.bind (run row27679Orientation.signs 1 0xb384) = box27679_2_gram37_run0 :=
  box27679_2_gram37_run0_eq

private def box27679_2_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_2_gram37_run0 0 0 1 7 (-123019767066945) false).map Grid.toRows)
private def box27679_2_gram37_left : Option (Grid 12) := box27679_2_gram37_leftRows.map Grid.ofRows
private theorem box27679_2_gram37_left_eq : splitChild? row27679Orientation.signs box27679_2_gram37_run0 0 0 1 7 (-123019767066945) false = box27679_2_gram37_left := by decide +kernel

private def box27679_2_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_2_gram37_run0 0 0 1 7 (-123019767066945) true).map Grid.toRows)
private def box27679_2_gram37_right : Option (Grid 12) := box27679_2_gram37_rightRows.map Grid.ofRows
private theorem box27679_2_gram37_right_eq : splitChild? row27679Orientation.signs box27679_2_gram37_run0 0 0 1 7 (-123019767066945) true = box27679_2_gram37_right := by decide +kernel

private def box27679_2_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_2_gram37_left.bind (run row27679Orientation.signs 32 0x75ba85a7a175b584547175ba85a7b5842173547175ba85a7b58485735471321075bab5842173547185a775a3321075bab54021735073547175bab540a397b79354719740321075bab793217390739740b540b08350738043704170314031a387847354714371827173417531))).map Grid.toRows)
private def box27679_2_gram38_run0 : Option (Grid 12) := box27679_2_gram38_run0Rows.map Grid.ofRows
private theorem box27679_2_gram38_run0_eq : (box27679_2_gram37_left.bind (run row27679Orientation.signs 32 0x75ba85a7a175b584547175ba85a7b5842173547175ba85a7b58485735471321075bab5842173547185a775a3321075bab54021735073547175bab540a397b79354719740321075bab793217390739740b540b08350738043704170314031a387847354714371827173417531)) = box27679_2_gram38_run0 := by decide +kernel

private def box27679_2_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_2_gram38_run0.bind (run row27679Orientation.signs 22 0x75ba85a7a175b584547175ba85a7b5842173547175ba85a7b58485735471321075bab5842173547185a775a3))).map Grid.toRows)
private def box27679_2_gram38_run32 : Option (Grid 12) := box27679_2_gram38_run32Rows.map Grid.ofRows
private theorem box27679_2_gram38_run32_eq : (box27679_2_gram38_run0.bind (run row27679Orientation.signs 22 0x75ba85a7a175b584547175ba85a7b5842173547175ba85a7b58485735471321075bab5842173547185a775a3)) = box27679_2_gram38_run32 := by decide +kernel

private theorem box27679_2_gram38_run : box27679_2_gram37_left.bind (run row27679Orientation.signs 54 0x75ba85a7a175b584547175ba85a7b5842173547175ba85a7b58485735471321075bab5842173547185a775a3321075bab54021735073547175bab540a397b79354719740321075bab793217390739740b540b08350738043704170314031a387847354714371827173417531) = box27679_2_gram38_run32 :=
  run_from_eq row27679Orientation.signs 32 22 0x75ba85a7a175b584547175ba85a7b5842173547175ba85a7b58485735471321075bab5842173547185a775a3321075bab54021735073547175bab540a397b79354719740321075bab793217390739740b540b08350738043704170314031a387847354714371827173417531 box27679_2_gram38_run0_eq (box27679_2_gram38_run32_eq)

private def box27679_2_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_2_gram38_run32 0 0 3 4 (179204768075848) false).map Grid.toRows)
private def box27679_2_gram38_left : Option (Grid 12) := box27679_2_gram38_leftRows.map Grid.ofRows
private theorem box27679_2_gram38_left_eq : splitChild? row27679Orientation.signs box27679_2_gram38_run32 0 0 3 4 (179204768075848) false = box27679_2_gram38_left := by decide +kernel

private def box27679_2_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_2_gram38_run32 0 0 3 4 (179204768075848) true).map Grid.toRows)
private def box27679_2_gram38_right : Option (Grid 12) := box27679_2_gram38_rightRows.map Grid.ofRows
private theorem box27679_2_gram38_right_eq : splitChild? row27679Orientation.signs box27679_2_gram38_run32 0 0 3 4 (179204768075848) true = box27679_2_gram38_right := by decide +kernel

private def box27679_2_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_2_gram38_left.bind (run row27679Orientation.signs 32 0x85b4b5a4845354715371b49085ba75baa4b8a8b7b5a7b7a5a475b584b084b054b7939073507354715371b490974075bab5a785a7b7a5b584b084a854b79390735471b490974075ba85a7a475b584b084847390438043547170414031a821))).map Grid.toRows)
private def box27679_2_gram39_run0 : Option (Grid 12) := box27679_2_gram39_run0Rows.map Grid.ofRows
private theorem box27679_2_gram39_run0_eq : (box27679_2_gram38_left.bind (run row27679Orientation.signs 32 0x85b4b5a4845354715371b49085ba75baa4b8a8b7b5a7b7a5a475b584b084b054b7939073507354715371b490974075bab5a785a7b7a5b584b084a854b79390735471b490974075ba85a7a475b584b084847390438043547170414031a821)) = box27679_2_gram39_run0 := by decide +kernel

private def box27679_2_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_2_gram39_run0.bind (run row27679Orientation.signs 15 0x85b4b5a4845354715371b49085ba75baa4b8a8b7b5a7b7a5a475b584b084))).map Grid.toRows)
private def box27679_2_gram39_run32 : Option (Grid 12) := box27679_2_gram39_run32Rows.map Grid.ofRows
private theorem box27679_2_gram39_run32_eq : (box27679_2_gram39_run0.bind (run row27679Orientation.signs 15 0x85b4b5a4845354715371b49085ba75baa4b8a8b7b5a7b7a5a475b584b084)) = box27679_2_gram39_run32 := by decide +kernel

private theorem box27679_2_gram39_run : box27679_2_gram38_left.bind (run row27679Orientation.signs 47 0x85b4b5a4845354715371b49085ba75baa4b8a8b7b5a7b7a5a475b584b084b054b7939073507354715371b490974075bab5a785a7b7a5b584b084a854b79390735471b490974075ba85a7a475b584b084847390438043547170414031a821) = box27679_2_gram39_run32 :=
  run_from_eq row27679Orientation.signs 32 15 0x85b4b5a4845354715371b49085ba75baa4b8a8b7b5a7b7a5a475b584b084b054b7939073507354715371b490974075bab5a785a7b7a5b584b084a854b79390735471b490974075ba85a7a475b584b084847390438043547170414031a821 box27679_2_gram39_run0_eq (box27679_2_gram39_run32_eq)

def box27679_2_gram39 : Tree 12 := .close 47 0x85b4b5a4845354715371b49085ba75baa4b8a8b7b5a7b7a5a475b584b084b054b7939073507354715371b490974075bab5a785a7b7a5b584b084a854b79390735471b490974075ba85a7a475b584b084847390438043547170414031a821
private theorem box27679_2_gram39_checked : box27679_2_gram39.checkToFrom row27679Orientation.signs (fun _ => false) box27679_2_gram38_left = true :=
  Tree.checkToFrom_close_eq box27679_2_gram39_run (by decide +kernel)

private def box27679_2_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_2_gram38_right.bind (run row27679Orientation.signs 1 0x4173))).map Grid.toRows)
private def box27679_2_gram40_run0 : Option (Grid 12) := box27679_2_gram40_run0Rows.map Grid.ofRows
private theorem box27679_2_gram40_run0_eq : (box27679_2_gram38_right.bind (run row27679Orientation.signs 1 0x4173)) = box27679_2_gram40_run0 := by decide +kernel

private theorem box27679_2_gram40_run : box27679_2_gram38_right.bind (run row27679Orientation.signs 1 0x4173) = box27679_2_gram40_run0 :=
  box27679_2_gram40_run0_eq

def box27679_2_gram40 : Tree 12 := .close 1 0x4173
private theorem box27679_2_gram40_checked : box27679_2_gram40.checkToFrom row27679Orientation.signs (fun _ => false) box27679_2_gram38_right = true :=
  Tree.checkToFrom_close_eq box27679_2_gram40_run (by decide +kernel)

def box27679_2_gram38 : Tree 12 := .split 54 0x75ba85a7a175b584547175ba85a7b5842173547175ba85a7b58485735471321075bab5842173547185a775a3321075bab54021735073547175bab540a397b79354719740321075bab793217390739740b540b08350738043704170314031a387847354714371827173417531 3 4 (179204768075848) box27679_2_gram39 box27679_2_gram40
private theorem box27679_2_gram38_checked : box27679_2_gram38.checkToFrom row27679Orientation.signs (fun _ => false) box27679_2_gram37_left = true :=
  Tree.checkToFrom_split_eq box27679_2_gram38_run box27679_2_gram38_left_eq box27679_2_gram38_right_eq box27679_2_gram39_checked box27679_2_gram40_checked

private theorem box27679_2_gram41_run : box27679_2_gram37_right.bind (run row27679Orientation.signs 0 0x0) = box27679_2_gram37_right :=
  run_from_zero row27679Orientation.signs 0 box27679_2_gram37_right

private def box27679_2_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_2_gram37_right 0 0 3 4 (181849817851125) false).map Grid.toRows)
private def box27679_2_gram41_left : Option (Grid 12) := box27679_2_gram41_leftRows.map Grid.ofRows
private theorem box27679_2_gram41_left_eq : splitChild? row27679Orientation.signs box27679_2_gram37_right 0 0 3 4 (181849817851125) false = box27679_2_gram41_left := by decide +kernel

private def box27679_2_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_2_gram37_right 0 0 3 4 (181849817851125) true).map Grid.toRows)
private def box27679_2_gram41_right : Option (Grid 12) := box27679_2_gram41_rightRows.map Grid.ofRows
private theorem box27679_2_gram41_right_eq : splitChild? row27679Orientation.signs box27679_2_gram37_right 0 0 3 4 (181849817851125) true = box27679_2_gram41_right := by decide +kernel

private def box27679_2_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_2_gram41_left.bind (run row27679Orientation.signs 3 0xb08380434031))).map Grid.toRows)
private def box27679_2_gram42_run0 : Option (Grid 12) := box27679_2_gram42_run0Rows.map Grid.ofRows
private theorem box27679_2_gram42_run0_eq : (box27679_2_gram41_left.bind (run row27679Orientation.signs 3 0xb08380434031)) = box27679_2_gram42_run0 := by decide +kernel

private theorem box27679_2_gram42_run : box27679_2_gram41_left.bind (run row27679Orientation.signs 3 0xb08380434031) = box27679_2_gram42_run0 :=
  box27679_2_gram42_run0_eq

private def box27679_2_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_2_gram42_run0 0 0 1 7 (-112293143352639) false).map Grid.toRows)
private def box27679_2_gram42_left : Option (Grid 12) := box27679_2_gram42_leftRows.map Grid.ofRows
private theorem box27679_2_gram42_left_eq : splitChild? row27679Orientation.signs box27679_2_gram42_run0 0 0 1 7 (-112293143352639) false = box27679_2_gram42_left := by decide +kernel

private def box27679_2_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_2_gram42_run0 0 0 1 7 (-112293143352639) true).map Grid.toRows)
private def box27679_2_gram42_right : Option (Grid 12) := box27679_2_gram42_rightRows.map Grid.ofRows
private theorem box27679_2_gram42_right_eq : splitChild? row27679Orientation.signs box27679_2_gram42_run0 0 0 1 7 (-112293143352639) true = box27679_2_gram42_right := by decide +kernel

private def box27679_2_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_2_gram42_left.bind (run row27679Orientation.signs 32 0x75ba85a7b584547175ba85a7b54075ba54715041b54075a35471504175bab5405471504175bab540a397b7935471a821974075bab793217390737563763232709740b54050417031a387b08484735471827173417041))).map Grid.toRows)
private def box27679_2_gram43_run0 : Option (Grid 12) := box27679_2_gram43_run0Rows.map Grid.ofRows
private theorem box27679_2_gram43_run0_eq : (box27679_2_gram42_left.bind (run row27679Orientation.signs 32 0x75ba85a7b584547175ba85a7b54075ba54715041b54075a35471504175bab5405471504175bab540a397b7935471a821974075bab793217390737563763232709740b54050417031a387b08484735471827173417041)) = box27679_2_gram43_run0 := by decide +kernel

private def box27679_2_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_2_gram43_run0.bind (run row27679Orientation.signs 11 0x75ba85a7b584547175ba85a7b54075ba54715041b540))).map Grid.toRows)
private def box27679_2_gram43_run32 : Option (Grid 12) := box27679_2_gram43_run32Rows.map Grid.ofRows
private theorem box27679_2_gram43_run32_eq : (box27679_2_gram43_run0.bind (run row27679Orientation.signs 11 0x75ba85a7b584547175ba85a7b54075ba54715041b540)) = box27679_2_gram43_run32 := by decide +kernel

private theorem box27679_2_gram43_run : box27679_2_gram42_left.bind (run row27679Orientation.signs 43 0x75ba85a7b584547175ba85a7b54075ba54715041b54075a35471504175bab5405471504175bab540a397b7935471a821974075bab793217390737563763232709740b54050417031a387b08484735471827173417041) = box27679_2_gram43_run32 :=
  run_from_eq row27679Orientation.signs 32 11 0x75ba85a7b584547175ba85a7b54075ba54715041b54075a35471504175bab5405471504175bab540a397b7935471a821974075bab793217390737563763232709740b54050417031a387b08484735471827173417041 box27679_2_gram43_run0_eq (box27679_2_gram43_run32_eq)

private def box27679_2_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_2_gram43_run32 0 0 3 4 (173042581676239) false).map Grid.toRows)
private def box27679_2_gram43_left : Option (Grid 12) := box27679_2_gram43_leftRows.map Grid.ofRows
private theorem box27679_2_gram43_left_eq : splitChild? row27679Orientation.signs box27679_2_gram43_run32 0 0 3 4 (173042581676239) false = box27679_2_gram43_left := by decide +kernel

private def box27679_2_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_2_gram43_run32 0 0 3 4 (173042581676239) true).map Grid.toRows)
private def box27679_2_gram43_right : Option (Grid 12) := box27679_2_gram43_rightRows.map Grid.ofRows
private theorem box27679_2_gram43_right_eq : splitChild? row27679Orientation.signs box27679_2_gram43_run32 0 0 3 4 (173042581676239) true = box27679_2_gram43_right := by decide +kernel

private def box27679_2_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_2_gram43_left.bind (run row27679Orientation.signs 18 0x735275ba5296b584527395715471b790b49092703270974075ba9143904370414031b540))).map Grid.toRows)
private def box27679_2_gram44_run0 : Option (Grid 12) := box27679_2_gram44_run0Rows.map Grid.ofRows
private theorem box27679_2_gram44_run0_eq : (box27679_2_gram43_left.bind (run row27679Orientation.signs 18 0x735275ba5296b584527395715471b790b49092703270974075ba9143904370414031b540)) = box27679_2_gram44_run0 := by decide +kernel

private theorem box27679_2_gram44_run : box27679_2_gram43_left.bind (run row27679Orientation.signs 18 0x735275ba5296b584527395715471b790b49092703270974075ba9143904370414031b540) = box27679_2_gram44_run0 :=
  box27679_2_gram44_run0_eq

def box27679_2_gram44 : Tree 12 := .close 18 0x735275ba5296b584527395715471b790b49092703270974075ba9143904370414031b540
private theorem box27679_2_gram44_checked : box27679_2_gram44.checkToFrom row27679Orientation.signs (fun _ => false) box27679_2_gram43_left = true :=
  Tree.checkToFrom_close_eq box27679_2_gram44_run (by decide +kernel)

private def box27679_2_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_2_gram43_right.bind (run row27679Orientation.signs 16 0x7165617375637632327075ba6397b584b7938473765397435471734170414031))).map Grid.toRows)
private def box27679_2_gram45_run0 : Option (Grid 12) := box27679_2_gram45_run0Rows.map Grid.ofRows
private theorem box27679_2_gram45_run0_eq : (box27679_2_gram43_right.bind (run row27679Orientation.signs 16 0x7165617375637632327075ba6397b584b7938473765397435471734170414031)) = box27679_2_gram45_run0 := by decide +kernel

private theorem box27679_2_gram45_run : box27679_2_gram43_right.bind (run row27679Orientation.signs 16 0x7165617375637632327075ba6397b584b7938473765397435471734170414031) = box27679_2_gram45_run0 :=
  box27679_2_gram45_run0_eq

def box27679_2_gram45 : Tree 12 := .close 16 0x7165617375637632327075ba6397b584b7938473765397435471734170414031
private theorem box27679_2_gram45_checked : box27679_2_gram45.checkToFrom row27679Orientation.signs (fun _ => false) box27679_2_gram43_right = true :=
  Tree.checkToFrom_close_eq box27679_2_gram45_run (by decide +kernel)

def box27679_2_gram43 : Tree 12 := .split 43 0x75ba85a7b584547175ba85a7b54075ba54715041b54075a35471504175bab5405471504175bab540a397b7935471a821974075bab793217390737563763232709740b54050417031a387b08484735471827173417041 3 4 (173042581676239) box27679_2_gram44 box27679_2_gram45
private theorem box27679_2_gram43_checked : box27679_2_gram43.checkToFrom row27679Orientation.signs (fun _ => false) box27679_2_gram42_left = true :=
  Tree.checkToFrom_split_eq box27679_2_gram43_run box27679_2_gram43_left_eq box27679_2_gram43_right_eq box27679_2_gram44_checked box27679_2_gram45_checked

private def box27679_2_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_2_gram42_right.bind (run row27679Orientation.signs 7 0x5471756376323270a38773417041))).map Grid.toRows)
private def box27679_2_gram46_run0 : Option (Grid 12) := box27679_2_gram46_run0Rows.map Grid.ofRows
private theorem box27679_2_gram46_run0_eq : (box27679_2_gram42_right.bind (run row27679Orientation.signs 7 0x5471756376323270a38773417041)) = box27679_2_gram46_run0 := by decide +kernel

private theorem box27679_2_gram46_run : box27679_2_gram42_right.bind (run row27679Orientation.signs 7 0x5471756376323270a38773417041) = box27679_2_gram46_run0 :=
  box27679_2_gram46_run0_eq

private def box27679_2_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_2_gram46_run0 0 0 3 4 (173042581676239) false).map Grid.toRows)
private def box27679_2_gram46_left : Option (Grid 12) := box27679_2_gram46_leftRows.map Grid.ofRows
private theorem box27679_2_gram46_left_eq : splitChild? row27679Orientation.signs box27679_2_gram46_run0 0 0 3 4 (173042581676239) false = box27679_2_gram46_left := by decide +kernel

private def box27679_2_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_2_gram46_run0 0 0 3 4 (173042581676239) true).map Grid.toRows)
private def box27679_2_gram46_right : Option (Grid 12) := box27679_2_gram46_rightRows.map Grid.ofRows
private theorem box27679_2_gram46_right_eq : splitChild? row27679Orientation.signs box27679_2_gram46_run0 0 0 3 4 (173042581676239) true = box27679_2_gram46_right := by decide +kernel

private def box27679_2_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_2_gram46_left.bind (run row27679Orientation.signs 32 0xa1b8b1a781a7b7a5a165b584a85475a3a673a3528571a4715471a32175ba85a76197a17575a3756352637632a132b571b190b74075baa897a3976397b184b084b193217375637632847197419831b790b490327097409140b08481939843b54391439043804370414031))).map Grid.toRows)
private def box27679_2_gram47_run0 : Option (Grid 12) := box27679_2_gram47_run0Rows.map Grid.ofRows
private theorem box27679_2_gram47_run0_eq : (box27679_2_gram46_left.bind (run row27679Orientation.signs 32 0xa1b8b1a781a7b7a5a165b584a85475a3a673a3528571a4715471a32175ba85a76197a17575a3756352637632a132b571b190b74075baa897a3976397b184b084b193217375637632847197419831b790b490327097409140b08481939843b54391439043804370414031)) = box27679_2_gram47_run0 := by decide +kernel

private def box27679_2_gram47_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_2_gram47_run0.bind (run row27679Orientation.signs 21 0xa1b8b1a781a7b7a5a165b584a85475a3a673a3528571a4715471a32175ba85a76197a17575a375635263))).map Grid.toRows)
private def box27679_2_gram47_run32 : Option (Grid 12) := box27679_2_gram47_run32Rows.map Grid.ofRows
private theorem box27679_2_gram47_run32_eq : (box27679_2_gram47_run0.bind (run row27679Orientation.signs 21 0xa1b8b1a781a7b7a5a165b584a85475a3a673a3528571a4715471a32175ba85a76197a17575a375635263)) = box27679_2_gram47_run32 := by decide +kernel

private theorem box27679_2_gram47_run : box27679_2_gram46_left.bind (run row27679Orientation.signs 53 0xa1b8b1a781a7b7a5a165b584a85475a3a673a3528571a4715471a32175ba85a76197a17575a3756352637632a132b571b190b74075baa897a3976397b184b084b193217375637632847197419831b790b490327097409140b08481939843b54391439043804370414031) = box27679_2_gram47_run32 :=
  run_from_eq row27679Orientation.signs 32 21 0xa1b8b1a781a7b7a5a165b584a85475a3a673a3528571a4715471a32175ba85a76197a17575a3756352637632a132b571b190b74075baa897a3976397b184b084b193217375637632847197419831b790b490327097409140b08481939843b54391439043804370414031 box27679_2_gram47_run0_eq (box27679_2_gram47_run32_eq)

def box27679_2_gram47 : Tree 12 := .close 53 0xa1b8b1a781a7b7a5a165b584a85475a3a673a3528571a4715471a32175ba85a76197a17575a3756352637632a132b571b190b74075baa897a3976397b184b084b193217375637632847197419831b790b490327097409140b08481939843b54391439043804370414031
private theorem box27679_2_gram47_checked : box27679_2_gram47.checkToFrom row27679Orientation.signs (fun _ => false) box27679_2_gram46_left = true :=
  Tree.checkToFrom_close_eq box27679_2_gram47_run (by decide +kernel)

private def box27679_2_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_2_gram46_right.bind (run row27679Orientation.signs 32 0xb1a7b7a5a16575a3a67375637632b571b790b19032709740b54075baa39763976197b084756376327031b790b49032709740b540b084b1938473914390438043734170414031))).map Grid.toRows)
private def box27679_2_gram48_run0 : Option (Grid 12) := box27679_2_gram48_run0Rows.map Grid.ofRows
private theorem box27679_2_gram48_run0_eq : (box27679_2_gram46_right.bind (run row27679Orientation.signs 32 0xb1a7b7a5a16575a3a67375637632b571b790b19032709740b54075baa39763976197b084756376327031b790b49032709740b540b084b1938473914390438043734170414031)) = box27679_2_gram48_run0 := by decide +kernel

private def box27679_2_gram48_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_2_gram48_run0.bind (run row27679Orientation.signs 3 0xb1a7b7a5a165))).map Grid.toRows)
private def box27679_2_gram48_run32 : Option (Grid 12) := box27679_2_gram48_run32Rows.map Grid.ofRows
private theorem box27679_2_gram48_run32_eq : (box27679_2_gram48_run0.bind (run row27679Orientation.signs 3 0xb1a7b7a5a165)) = box27679_2_gram48_run32 := by decide +kernel

private theorem box27679_2_gram48_run : box27679_2_gram46_right.bind (run row27679Orientation.signs 35 0xb1a7b7a5a16575a3a67375637632b571b790b19032709740b54075baa39763976197b084756376327031b790b49032709740b540b084b1938473914390438043734170414031) = box27679_2_gram48_run32 :=
  run_from_eq row27679Orientation.signs 32 3 0xb1a7b7a5a16575a3a67375637632b571b790b19032709740b54075baa39763976197b084756376327031b790b49032709740b540b084b1938473914390438043734170414031 box27679_2_gram48_run0_eq (box27679_2_gram48_run32_eq)

def box27679_2_gram48 : Tree 12 := .close 35 0xb1a7b7a5a16575a3a67375637632b571b790b19032709740b54075baa39763976197b084756376327031b790b49032709740b540b084b1938473914390438043734170414031
private theorem box27679_2_gram48_checked : box27679_2_gram48.checkToFrom row27679Orientation.signs (fun _ => false) box27679_2_gram46_right = true :=
  Tree.checkToFrom_close_eq box27679_2_gram48_run (by decide +kernel)

def box27679_2_gram46 : Tree 12 := .split 7 0x5471756376323270a38773417041 3 4 (173042581676239) box27679_2_gram47 box27679_2_gram48
private theorem box27679_2_gram46_checked : box27679_2_gram46.checkToFrom row27679Orientation.signs (fun _ => false) box27679_2_gram42_right = true :=
  Tree.checkToFrom_split_eq box27679_2_gram46_run box27679_2_gram46_left_eq box27679_2_gram46_right_eq box27679_2_gram47_checked box27679_2_gram48_checked

def box27679_2_gram42 : Tree 12 := .split 3 0xb08380434031 1 7 (-112293143352639) box27679_2_gram43 box27679_2_gram46
private theorem box27679_2_gram42_checked : box27679_2_gram42.checkToFrom row27679Orientation.signs (fun _ => false) box27679_2_gram41_left = true :=
  Tree.checkToFrom_split_eq box27679_2_gram42_run box27679_2_gram42_left_eq box27679_2_gram42_right_eq box27679_2_gram43_checked box27679_2_gram46_checked

private def box27679_2_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_2_gram41_right.bind (run row27679Orientation.signs 1 0x7043))).map Grid.toRows)
private def box27679_2_gram49_run0 : Option (Grid 12) := box27679_2_gram49_run0Rows.map Grid.ofRows
private theorem box27679_2_gram49_run0_eq : (box27679_2_gram41_right.bind (run row27679Orientation.signs 1 0x7043)) = box27679_2_gram49_run0 := by decide +kernel

private theorem box27679_2_gram49_run : box27679_2_gram41_right.bind (run row27679Orientation.signs 1 0x7043) = box27679_2_gram49_run0 :=
  box27679_2_gram49_run0_eq

def box27679_2_gram49 : Tree 12 := .close 1 0x7043
private theorem box27679_2_gram49_checked : box27679_2_gram49.checkToFrom row27679Orientation.signs (fun _ => false) box27679_2_gram41_right = true :=
  Tree.checkToFrom_close_eq box27679_2_gram49_run (by decide +kernel)

def box27679_2_gram41 : Tree 12 := .split 0 0x0 3 4 (181849817851125) box27679_2_gram42 box27679_2_gram49
private theorem box27679_2_gram41_checked : box27679_2_gram41.checkToFrom row27679Orientation.signs (fun _ => false) box27679_2_gram37_right = true :=
  Tree.checkToFrom_split_eq box27679_2_gram41_run box27679_2_gram41_left_eq box27679_2_gram41_right_eq box27679_2_gram42_checked box27679_2_gram49_checked

def box27679_2_gram37 : Tree 12 := .split 1 0xb384 1 7 (-123019767066945) box27679_2_gram38 box27679_2_gram41
theorem box27679_2_gram37_checked : box27679_2_gram37.checkToFrom row27679Orientation.signs (fun _ => false) box27679_2_gram13_right = true :=
  Tree.checkToFrom_split_eq box27679_2_gram37_run box27679_2_gram37_left_eq box27679_2_gram37_right_eq box27679_2_gram38_checked box27679_2_gram41_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
