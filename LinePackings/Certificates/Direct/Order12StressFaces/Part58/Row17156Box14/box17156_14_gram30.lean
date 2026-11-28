module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17156Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17156Box14.Bounds

/-! # Gram checks for row 17156 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17156_14_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_14_gram6_right.bind (run row17156Orientation.signs 3 0x514243213210))).map Grid.toRows)
private def box17156_14_gram30_run0 : Option (Grid 12) := box17156_14_gram30_run0Rows.map Grid.ofRows
private theorem box17156_14_gram30_run0_eq : (box17156_14_gram6_right.bind (run row17156Orientation.signs 3 0x514243213210)) = box17156_14_gram30_run0 := by decide +kernel

private theorem box17156_14_gram30_run : box17156_14_gram6_right.bind (run row17156Orientation.signs 3 0x514243213210) = box17156_14_gram30_run0 :=
  box17156_14_gram30_run0_eq

private def box17156_14_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_14_gram30_run0 0 0 1 6 (-143099958150569) false).map Grid.toRows)
private def box17156_14_gram30_left : Option (Grid 12) := box17156_14_gram30_leftRows.map Grid.ofRows
private theorem box17156_14_gram30_left_eq : splitChild? row17156Orientation.signs box17156_14_gram30_run0 0 0 1 6 (-143099958150569) false = box17156_14_gram30_left := by decide +kernel

private def box17156_14_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_14_gram30_run0 0 0 1 6 (-143099958150569) true).map Grid.toRows)
private def box17156_14_gram30_right : Option (Grid 12) := box17156_14_gram30_rightRows.map Grid.ofRows
private theorem box17156_14_gram30_right_eq : splitChild? row17156Orientation.signs box17156_14_gram30_run0 0 0 1 6 (-143099958150569) true = box17156_14_gram30_right := by decide +kernel

private def box17156_14_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_14_gram30_left.bind (run row17156Orientation.signs 4 0x7164743273217162))).map Grid.toRows)
private def box17156_14_gram31_run0 : Option (Grid 12) := box17156_14_gram31_run0Rows.map Grid.ofRows
private theorem box17156_14_gram31_run0_eq : (box17156_14_gram30_left.bind (run row17156Orientation.signs 4 0x7164743273217162)) = box17156_14_gram31_run0 := by decide +kernel

private theorem box17156_14_gram31_run : box17156_14_gram30_left.bind (run row17156Orientation.signs 4 0x7164743273217162) = box17156_14_gram31_run0 :=
  box17156_14_gram31_run0_eq

private def box17156_14_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_14_gram31_run0 0 0 1 2 (65009097630397) false).map Grid.toRows)
private def box17156_14_gram31_left : Option (Grid 12) := box17156_14_gram31_leftRows.map Grid.ofRows
private theorem box17156_14_gram31_left_eq : splitChild? row17156Orientation.signs box17156_14_gram31_run0 0 0 1 2 (65009097630397) false = box17156_14_gram31_left := by decide +kernel

private def box17156_14_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_14_gram31_run0 0 0 1 2 (65009097630397) true).map Grid.toRows)
private def box17156_14_gram31_right : Option (Grid 12) := box17156_14_gram31_rightRows.map Grid.ofRows
private theorem box17156_14_gram31_right_eq : splitChild? row17156Orientation.signs box17156_14_gram31_run0 0 0 1 2 (65009097630397) true = box17156_14_gram31_right := by decide +kernel

private def box17156_14_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_14_gram31_left.bind (run row17156Orientation.signs 32 0x532132a853a751a7518782b5a1b4ba84b2a3b24384a243a2a3827382a182b162b132813282a1a271a52185218421a5b8b3a8b2a8518782b5b2a47164ba3285718271a321b3a88273ba43a34287a1a271742173217164b24371625132742143213210))).map Grid.toRows)
private def box17156_14_gram32_run0 : Option (Grid 12) := box17156_14_gram32_run0Rows.map Grid.ofRows
private theorem box17156_14_gram32_run0_eq : (box17156_14_gram31_left.bind (run row17156Orientation.signs 32 0x532132a853a751a7518782b5a1b4ba84b2a3b24384a243a2a3827382a182b162b132813282a1a271a52185218421a5b8b3a8b2a8518782b5b2a47164ba3285718271a321b3a88273ba43a34287a1a271742173217164b24371625132742143213210)) = box17156_14_gram32_run0 := by decide +kernel

private def box17156_14_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_14_gram32_run0.bind (run row17156Orientation.signs 17 0x532132a853a751a7518782b5a1b4ba84b2a3b24384a243a2a3827382a182b162b132))).map Grid.toRows)
private def box17156_14_gram32_run32 : Option (Grid 12) := box17156_14_gram32_run32Rows.map Grid.ofRows
private theorem box17156_14_gram32_run32_eq : (box17156_14_gram32_run0.bind (run row17156Orientation.signs 17 0x532132a853a751a7518782b5a1b4ba84b2a3b24384a243a2a3827382a182b162b132)) = box17156_14_gram32_run32 := by decide +kernel

private theorem box17156_14_gram32_run : box17156_14_gram31_left.bind (run row17156Orientation.signs 49 0x532132a853a751a7518782b5a1b4ba84b2a3b24384a243a2a3827382a182b162b132813282a1a271a52185218421a5b8b3a8b2a8518782b5b2a47164ba3285718271a321b3a88273ba43a34287a1a271742173217164b24371625132742143213210) = box17156_14_gram32_run32 :=
  run_from_eq row17156Orientation.signs 32 17 0x532132a853a751a7518782b5a1b4ba84b2a3b24384a243a2a3827382a182b162b132813282a1a271a52185218421a5b8b3a8b2a8518782b5b2a47164ba3285718271a321b3a88273ba43a34287a1a271742173217164b24371625132742143213210 box17156_14_gram32_run0_eq (box17156_14_gram32_run32_eq)

def box17156_14_gram32 : Tree 12 := .close 49 0x532132a853a751a7518782b5a1b4ba84b2a3b24384a243a2a3827382a182b162b132813282a1a271a52185218421a5b8b3a8b2a8518782b5b2a47164ba3285718271a321b3a88273ba43a34287a1a271742173217164b24371625132742143213210
private theorem box17156_14_gram32_checked : box17156_14_gram32.checkToFrom row17156Orientation.signs (fun _ => false) box17156_14_gram31_left = true :=
  Tree.checkToFrom_close_eq box17156_14_gram32_run (by decide +kernel)

private def box17156_14_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_14_gram31_right.bind (run row17156Orientation.signs 1 0x6021))).map Grid.toRows)
private def box17156_14_gram33_run0 : Option (Grid 12) := box17156_14_gram33_run0Rows.map Grid.ofRows
private theorem box17156_14_gram33_run0_eq : (box17156_14_gram31_right.bind (run row17156Orientation.signs 1 0x6021)) = box17156_14_gram33_run0 := by decide +kernel

private theorem box17156_14_gram33_run : box17156_14_gram31_right.bind (run row17156Orientation.signs 1 0x6021) = box17156_14_gram33_run0 :=
  box17156_14_gram33_run0_eq

def box17156_14_gram33 : Tree 12 := .close 1 0x6021
private theorem box17156_14_gram33_checked : box17156_14_gram33.checkToFrom row17156Orientation.signs (fun _ => false) box17156_14_gram31_right = true :=
  Tree.checkToFrom_close_eq box17156_14_gram33_run (by decide +kernel)

def box17156_14_gram31 : Tree 12 := .split 4 0x7164743273217162 1 2 (65009097630397) box17156_14_gram32 box17156_14_gram33
private theorem box17156_14_gram31_checked : box17156_14_gram31.checkToFrom row17156Orientation.signs (fun _ => false) box17156_14_gram30_left = true :=
  Tree.checkToFrom_split_eq box17156_14_gram31_run box17156_14_gram31_left_eq box17156_14_gram31_right_eq box17156_14_gram32_checked box17156_14_gram33_checked

private theorem box17156_14_gram34_run : box17156_14_gram30_right.bind (run row17156Orientation.signs 0 0x0) = box17156_14_gram30_right :=
  run_from_zero row17156Orientation.signs 0 box17156_14_gram30_right

private def box17156_14_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_14_gram30_right 0 0 1 2 (65009097630397) false).map Grid.toRows)
private def box17156_14_gram34_left : Option (Grid 12) := box17156_14_gram34_leftRows.map Grid.ofRows
private theorem box17156_14_gram34_left_eq : splitChild? row17156Orientation.signs box17156_14_gram30_right 0 0 1 2 (65009097630397) false = box17156_14_gram34_left := by decide +kernel

private def box17156_14_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_14_gram30_right 0 0 1 2 (65009097630397) true).map Grid.toRows)
private def box17156_14_gram34_right : Option (Grid 12) := box17156_14_gram34_rightRows.map Grid.ofRows
private theorem box17156_14_gram34_right_eq : splitChild? row17156Orientation.signs box17156_14_gram30_right 0 0 1 2 (65009097630397) true = box17156_14_gram34_right := by decide +kernel

private def box17156_14_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_14_gram34_left.bind (run row17156Orientation.signs 7 0xb243736271625342513243213210))).map Grid.toRows)
private def box17156_14_gram35_run0 : Option (Grid 12) := box17156_14_gram35_run0Rows.map Grid.ofRows
private theorem box17156_14_gram35_run0_eq : (box17156_14_gram34_left.bind (run row17156Orientation.signs 7 0xb243736271625342513243213210)) = box17156_14_gram35_run0 := by decide +kernel

private theorem box17156_14_gram35_run : box17156_14_gram34_left.bind (run row17156Orientation.signs 7 0xb243736271625342513243213210) = box17156_14_gram35_run0 :=
  box17156_14_gram35_run0_eq

private def box17156_14_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_14_gram35_run0 0 0 1 6 (-132061714218580) false).map Grid.toRows)
private def box17156_14_gram35_left : Option (Grid 12) := box17156_14_gram35_leftRows.map Grid.ofRows
private theorem box17156_14_gram35_left_eq : splitChild? row17156Orientation.signs box17156_14_gram35_run0 0 0 1 6 (-132061714218580) false = box17156_14_gram35_left := by decide +kernel

private def box17156_14_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_14_gram35_run0 0 0 1 6 (-132061714218580) true).map Grid.toRows)
private def box17156_14_gram35_right : Option (Grid 12) := box17156_14_gram35_rightRows.map Grid.ofRows
private theorem box17156_14_gram35_right_eq : splitChild? row17156Orientation.signs box17156_14_gram35_run0 0 0 1 6 (-132061714218580) true = box17156_14_gram35_right := by decide +kernel

private def box17156_14_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_14_gram35_left.bind (run row17156Orientation.signs 32 0xa281a271825151a771a5a1b4b15451a28132513282a1a271a521a5b8b1a682b5a1b4b2a4a164b25454b353a2a382a672a271a5218521a321a5b8b3a8b1a682b5a1b4ba84a164716484a25432b1328132513282a153a2a382a6728132a521852184217421a321a5b8b1a682b5b2a4a271852182b5b2a4a16485b382a1a2718230b3a8716480a3a672a642a271ba617421a321a021a1647164a672a642b132a032a2717421b1a6b2a4a1647164ba43a672a642a342a2717421716474327321a2767162a641))).map Grid.toRows)
private def box17156_14_gram36_run0 : Option (Grid 12) := box17156_14_gram36_run0Rows.map Grid.ofRows
private theorem box17156_14_gram36_run0_eq : (box17156_14_gram35_left.bind (run row17156Orientation.signs 32 0xa281a271825151a771a5a1b4b15451a28132513282a1a271a521a5b8b1a682b5a1b4b2a4a164b25454b353a2a382a672a271a5218521a321a5b8b3a8b1a682b5a1b4ba84a164716484a25432b1328132513282a153a2a382a6728132a521852184217421a321a5b8b1a682b5b2a4a271852182b5b2a4a16485b382a1a2718230b3a8716480a3a672a642a271ba617421a321a021a1647164a672a642b132a032a2717421b1a6b2a4a1647164ba43a672a642a342a2717421716474327321a2767162a641)) = box17156_14_gram36_run0 := by decide +kernel

private def box17156_14_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_14_gram36_run0.bind (run row17156Orientation.signs 32 0xa281a271825151a771a5a1b4b15451a28132513282a1a271a521a5b8b1a682b5a1b4b2a4a164b25454b353a2a382a672a271a5218521a321a5b8b3a8b1a682b5a1b4ba84a164716484a25432b1328132513282a153a2a382a6728132a521852184217421a321a5b8b1a682b5b2a4a271852182b5b2a4a16485b382a1a2718230b3a87164))).map Grid.toRows)
private def box17156_14_gram36_run32 : Option (Grid 12) := box17156_14_gram36_run32Rows.map Grid.ofRows
private theorem box17156_14_gram36_run32_eq : (box17156_14_gram36_run0.bind (run row17156Orientation.signs 32 0xa281a271825151a771a5a1b4b15451a28132513282a1a271a521a5b8b1a682b5a1b4b2a4a164b25454b353a2a382a672a271a5218521a321a5b8b3a8b1a682b5a1b4ba84a164716484a25432b1328132513282a153a2a382a6728132a521852184217421a321a5b8b1a682b5b2a4a271852182b5b2a4a16485b382a1a2718230b3a87164)) = box17156_14_gram36_run32 := by decide +kernel

private def box17156_14_gram36_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_14_gram36_run32.bind (run row17156Orientation.signs 32 0xa281a271825151a771a5a1b4b15451a28132513282a1a271a521a5b8b1a682b5a1b4b2a4a164b25454b353a2a382a672a271a5218521a321a5b8b3a8b1a682b5a1b4ba84))).map Grid.toRows)
private def box17156_14_gram36_run64 : Option (Grid 12) := box17156_14_gram36_run64Rows.map Grid.ofRows
private theorem box17156_14_gram36_run64_eq : (box17156_14_gram36_run32.bind (run row17156Orientation.signs 32 0xa281a271825151a771a5a1b4b15451a28132513282a1a271a521a5b8b1a682b5a1b4b2a4a164b25454b353a2a382a672a271a5218521a321a5b8b3a8b1a682b5a1b4ba84)) = box17156_14_gram36_run64 := by decide +kernel

private def box17156_14_gram36_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_14_gram36_run64.bind (run row17156Orientation.signs 2 0xa281a271))).map Grid.toRows)
private def box17156_14_gram36_run96 : Option (Grid 12) := box17156_14_gram36_run96Rows.map Grid.ofRows
private theorem box17156_14_gram36_run96_eq : (box17156_14_gram36_run64.bind (run row17156Orientation.signs 2 0xa281a271)) = box17156_14_gram36_run96 := by decide +kernel

private theorem box17156_14_gram36_run : box17156_14_gram35_left.bind (run row17156Orientation.signs 98 0xa281a271825151a771a5a1b4b15451a28132513282a1a271a521a5b8b1a682b5a1b4b2a4a164b25454b353a2a382a672a271a5218521a321a5b8b3a8b1a682b5a1b4ba84a164716484a25432b1328132513282a153a2a382a6728132a521852184217421a321a5b8b1a682b5b2a4a271852182b5b2a4a16485b382a1a2718230b3a8716480a3a672a642a271ba617421a321a021a1647164a672a642b132a032a2717421b1a6b2a4a1647164ba43a672a642a342a2717421716474327321a2767162a641) = box17156_14_gram36_run96 :=
  run_from_eq row17156Orientation.signs 32 66 0xa281a271825151a771a5a1b4b15451a28132513282a1a271a521a5b8b1a682b5a1b4b2a4a164b25454b353a2a382a672a271a5218521a321a5b8b3a8b1a682b5a1b4ba84a164716484a25432b1328132513282a153a2a382a6728132a521852184217421a321a5b8b1a682b5b2a4a271852182b5b2a4a16485b382a1a2718230b3a8716480a3a672a642a271ba617421a321a021a1647164a672a642b132a032a2717421b1a6b2a4a1647164ba43a672a642a342a2717421716474327321a2767162a641 box17156_14_gram36_run0_eq (run_from_eq row17156Orientation.signs 32 34 0xa281a271825151a771a5a1b4b15451a28132513282a1a271a521a5b8b1a682b5a1b4b2a4a164b25454b353a2a382a672a271a5218521a321a5b8b3a8b1a682b5a1b4ba84a164716484a25432b1328132513282a153a2a382a6728132a521852184217421a321a5b8b1a682b5b2a4a271852182b5b2a4a16485b382a1a2718230b3a87164 box17156_14_gram36_run32_eq (run_from_eq row17156Orientation.signs 32 2 0xa281a271825151a771a5a1b4b15451a28132513282a1a271a521a5b8b1a682b5a1b4b2a4a164b25454b353a2a382a672a271a5218521a321a5b8b3a8b1a682b5a1b4ba84 box17156_14_gram36_run64_eq (box17156_14_gram36_run96_eq)))

def box17156_14_gram36 : Tree 12 := .close 98 0xa281a271825151a771a5a1b4b15451a28132513282a1a271a521a5b8b1a682b5a1b4b2a4a164b25454b353a2a382a672a271a5218521a321a5b8b3a8b1a682b5a1b4ba84a164716484a25432b1328132513282a153a2a382a6728132a521852184217421a321a5b8b1a682b5b2a4a271852182b5b2a4a16485b382a1a2718230b3a8716480a3a672a642a271ba617421a321a021a1647164a672a642b132a032a2717421b1a6b2a4a1647164ba43a672a642a342a2717421716474327321a2767162a641
private theorem box17156_14_gram36_checked : box17156_14_gram36.checkToFrom row17156Orientation.signs (fun _ => false) box17156_14_gram35_left = true :=
  Tree.checkToFrom_close_eq box17156_14_gram36_run (by decide +kernel)

private def box17156_14_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_14_gram35_right.bind (run row17156Orientation.signs 5 0xa271a27671647432a641))).map Grid.toRows)
private def box17156_14_gram37_run0 : Option (Grid 12) := box17156_14_gram37_run0Rows.map Grid.ofRows
private theorem box17156_14_gram37_run0_eq : (box17156_14_gram35_right.bind (run row17156Orientation.signs 5 0xa271a27671647432a641)) = box17156_14_gram37_run0 := by decide +kernel

private theorem box17156_14_gram37_run : box17156_14_gram35_right.bind (run row17156Orientation.signs 5 0xa271a27671647432a641) = box17156_14_gram37_run0 :=
  box17156_14_gram37_run0_eq

private def box17156_14_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_14_gram37_run0 0 0 1 2 (58970641735116) false).map Grid.toRows)
private def box17156_14_gram37_left : Option (Grid 12) := box17156_14_gram37_leftRows.map Grid.ofRows
private theorem box17156_14_gram37_left_eq : splitChild? row17156Orientation.signs box17156_14_gram37_run0 0 0 1 2 (58970641735116) false = box17156_14_gram37_left := by decide +kernel

private def box17156_14_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_14_gram37_run0 0 0 1 2 (58970641735116) true).map Grid.toRows)
private def box17156_14_gram37_right : Option (Grid 12) := box17156_14_gram37_rightRows.map Grid.ofRows
private theorem box17156_14_gram37_right_eq : splitChild? row17156Orientation.signs box17156_14_gram37_run0 0 0 1 2 (58970641735116) true = box17156_14_gram37_right := by decide +kernel

private def box17156_14_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_14_gram37_left.bind (run row17156Orientation.signs 25 0x21a8a27682b5b2a4a672a1428571a271ba61a6217120a164b243a672a142703287a1a671a271736271624261634143213210))).map Grid.toRows)
private def box17156_14_gram38_run0 : Option (Grid 12) := box17156_14_gram38_run0Rows.map Grid.ofRows
private theorem box17156_14_gram38_run0_eq : (box17156_14_gram37_left.bind (run row17156Orientation.signs 25 0x21a8a27682b5b2a4a672a1428571a271ba61a6217120a164b243a672a142703287a1a671a271736271624261634143213210)) = box17156_14_gram38_run0 := by decide +kernel

private theorem box17156_14_gram38_run : box17156_14_gram37_left.bind (run row17156Orientation.signs 25 0x21a8a27682b5b2a4a672a1428571a271ba61a6217120a164b243a672a142703287a1a671a271736271624261634143213210) = box17156_14_gram38_run0 :=
  box17156_14_gram38_run0_eq

def box17156_14_gram38 : Tree 12 := .close 25 0x21a8a27682b5b2a4a672a1428571a271ba61a6217120a164b243a672a142703287a1a671a271736271624261634143213210
private theorem box17156_14_gram38_checked : box17156_14_gram38.checkToFrom row17156Orientation.signs (fun _ => false) box17156_14_gram37_left = true :=
  Tree.checkToFrom_close_eq box17156_14_gram38_run (by decide +kernel)

private def box17156_14_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_14_gram37_right.bind (run row17156Orientation.signs 32 0x312032a882b5b2a4a271ba618521a321a164a67282a1a2718230712080a3b2437162a3427032a2714321a021716473627432a03273a142616341a321432173203210))).map Grid.toRows)
private def box17156_14_gram39_run0 : Option (Grid 12) := box17156_14_gram39_run0Rows.map Grid.ofRows
private theorem box17156_14_gram39_run0_eq : (box17156_14_gram37_right.bind (run row17156Orientation.signs 32 0x312032a882b5b2a4a271ba618521a321a164a67282a1a2718230712080a3b2437162a3427032a2714321a021716473627432a03273a142616341a321432173203210)) = box17156_14_gram39_run0 := by decide +kernel

private def box17156_14_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_14_gram39_run0.bind (run row17156Orientation.signs 1 0x3120))).map Grid.toRows)
private def box17156_14_gram39_run32 : Option (Grid 12) := box17156_14_gram39_run32Rows.map Grid.ofRows
private theorem box17156_14_gram39_run32_eq : (box17156_14_gram39_run0.bind (run row17156Orientation.signs 1 0x3120)) = box17156_14_gram39_run32 := by decide +kernel

private theorem box17156_14_gram39_run : box17156_14_gram37_right.bind (run row17156Orientation.signs 33 0x312032a882b5b2a4a271ba618521a321a164a67282a1a2718230712080a3b2437162a3427032a2714321a021716473627432a03273a142616341a321432173203210) = box17156_14_gram39_run32 :=
  run_from_eq row17156Orientation.signs 32 1 0x312032a882b5b2a4a271ba618521a321a164a67282a1a2718230712080a3b2437162a3427032a2714321a021716473627432a03273a142616341a321432173203210 box17156_14_gram39_run0_eq (box17156_14_gram39_run32_eq)

def box17156_14_gram39 : Tree 12 := .close 33 0x312032a882b5b2a4a271ba618521a321a164a67282a1a2718230712080a3b2437162a3427032a2714321a021716473627432a03273a142616341a321432173203210
private theorem box17156_14_gram39_checked : box17156_14_gram39.checkToFrom row17156Orientation.signs (fun _ => false) box17156_14_gram37_right = true :=
  Tree.checkToFrom_close_eq box17156_14_gram39_run (by decide +kernel)

def box17156_14_gram37 : Tree 12 := .split 5 0xa271a27671647432a641 1 2 (58970641735116) box17156_14_gram38 box17156_14_gram39
private theorem box17156_14_gram37_checked : box17156_14_gram37.checkToFrom row17156Orientation.signs (fun _ => false) box17156_14_gram35_right = true :=
  Tree.checkToFrom_split_eq box17156_14_gram37_run box17156_14_gram37_left_eq box17156_14_gram37_right_eq box17156_14_gram38_checked box17156_14_gram39_checked

def box17156_14_gram35 : Tree 12 := .split 7 0xb243736271625342513243213210 1 6 (-132061714218580) box17156_14_gram36 box17156_14_gram37
private theorem box17156_14_gram35_checked : box17156_14_gram35.checkToFrom row17156Orientation.signs (fun _ => false) box17156_14_gram34_left = true :=
  Tree.checkToFrom_split_eq box17156_14_gram35_run box17156_14_gram35_left_eq box17156_14_gram35_right_eq box17156_14_gram36_checked box17156_14_gram37_checked

private def box17156_14_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_14_gram34_right.bind (run row17156Orientation.signs 7 0x7432732171625142513243213210))).map Grid.toRows)
private def box17156_14_gram40_run0 : Option (Grid 12) := box17156_14_gram40_run0Rows.map Grid.ofRows
private theorem box17156_14_gram40_run0_eq : (box17156_14_gram34_right.bind (run row17156Orientation.signs 7 0x7432732171625142513243213210)) = box17156_14_gram40_run0 := by decide +kernel

private theorem box17156_14_gram40_run : box17156_14_gram34_right.bind (run row17156Orientation.signs 7 0x7432732171625142513243213210) = box17156_14_gram40_run0 :=
  box17156_14_gram40_run0_eq

private def box17156_14_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_14_gram40_run0 0 0 1 6 (-132061714218580) false).map Grid.toRows)
private def box17156_14_gram40_left : Option (Grid 12) := box17156_14_gram40_leftRows.map Grid.ofRows
private theorem box17156_14_gram40_left_eq : splitChild? row17156Orientation.signs box17156_14_gram40_run0 0 0 1 6 (-132061714218580) false = box17156_14_gram40_left := by decide +kernel

private def box17156_14_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_14_gram40_run0 0 0 1 6 (-132061714218580) true).map Grid.toRows)
private def box17156_14_gram40_right : Option (Grid 12) := box17156_14_gram40_rightRows.map Grid.ofRows
private theorem box17156_14_gram40_right_eq : splitChild? row17156Orientation.signs box17156_14_gram40_run0 0 0 1 6 (-132061714218580) true = box17156_14_gram40_right := by decide +kernel

private def box17156_14_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_14_gram40_left.bind (run row17156Orientation.signs 32 0xb295b9a3b2a392a3a983a283a382a971a271a321b3a882b5b2a4a164a9839163a6726372ba3298718571a271a3217321b3a8a16471648273ba43b243a672a342743287a1a27173214321a2767164716274324261a6416321))).map Grid.toRows)
private def box17156_14_gram41_run0 : Option (Grid 12) := box17156_14_gram41_run0Rows.map Grid.ofRows
private theorem box17156_14_gram41_run0_eq : (box17156_14_gram40_left.bind (run row17156Orientation.signs 32 0xb295b9a3b2a392a3a983a283a382a971a271a321b3a882b5b2a4a164a9839163a6726372ba3298718571a271a3217321b3a8a16471648273ba43b243a672a342743287a1a27173214321a2767164716274324261a6416321)) = box17156_14_gram41_run0 := by decide +kernel

private def box17156_14_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_14_gram41_run0.bind (run row17156Orientation.signs 12 0xb295b9a3b2a392a3a983a283a382a971a271a321b3a882b5))).map Grid.toRows)
private def box17156_14_gram41_run32 : Option (Grid 12) := box17156_14_gram41_run32Rows.map Grid.ofRows
private theorem box17156_14_gram41_run32_eq : (box17156_14_gram41_run0.bind (run row17156Orientation.signs 12 0xb295b9a3b2a392a3a983a283a382a971a271a321b3a882b5)) = box17156_14_gram41_run32 := by decide +kernel

private theorem box17156_14_gram41_run : box17156_14_gram40_left.bind (run row17156Orientation.signs 44 0xb295b9a3b2a392a3a983a283a382a971a271a321b3a882b5b2a4a164a9839163a6726372ba3298718571a271a3217321b3a8a16471648273ba43b243a672a342743287a1a27173214321a2767164716274324261a6416321) = box17156_14_gram41_run32 :=
  run_from_eq row17156Orientation.signs 32 12 0xb295b9a3b2a392a3a983a283a382a971a271a321b3a882b5b2a4a164a9839163a6726372ba3298718571a271a3217321b3a8a16471648273ba43b243a672a342743287a1a27173214321a2767164716274324261a6416321 box17156_14_gram41_run0_eq (box17156_14_gram41_run32_eq)

def box17156_14_gram41 : Tree 12 := .close 44 0xb295b9a3b2a392a3a983a283a382a971a271a321b3a882b5b2a4a164a9839163a6726372ba3298718571a271a3217321b3a8a16471648273ba43b243a672a342743287a1a27173214321a2767164716274324261a6416321
private theorem box17156_14_gram41_checked : box17156_14_gram41.checkToFrom row17156Orientation.signs (fun _ => false) box17156_14_gram40_left = true :=
  Tree.checkToFrom_close_eq box17156_14_gram41_run (by decide +kernel)

private def box17156_14_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_14_gram40_right.bind (run row17156Orientation.signs 14 0x73a182a182b3b3a8b2a4ba61a321a164a672a271a276b1647164a641))).map Grid.toRows)
private def box17156_14_gram42_run0 : Option (Grid 12) := box17156_14_gram42_run0Rows.map Grid.ofRows
private theorem box17156_14_gram42_run0_eq : (box17156_14_gram40_right.bind (run row17156Orientation.signs 14 0x73a182a182b3b3a8b2a4ba61a321a164a672a271a276b1647164a641)) = box17156_14_gram42_run0 := by decide +kernel

private theorem box17156_14_gram42_run : box17156_14_gram40_right.bind (run row17156Orientation.signs 14 0x73a182a182b3b3a8b2a4ba61a321a164a672a271a276b1647164a641) = box17156_14_gram42_run0 :=
  box17156_14_gram42_run0_eq

private def box17156_14_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_14_gram42_run0 0 0 1 2 (71047553525678) false).map Grid.toRows)
private def box17156_14_gram42_left : Option (Grid 12) := box17156_14_gram42_leftRows.map Grid.ofRows
private theorem box17156_14_gram42_left_eq : splitChild? row17156Orientation.signs box17156_14_gram42_run0 0 0 1 2 (71047553525678) false = box17156_14_gram42_left := by decide +kernel

private def box17156_14_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_14_gram42_run0 0 0 1 2 (71047553525678) true).map Grid.toRows)
private def box17156_14_gram42_right : Option (Grid 12) := box17156_14_gram42_rightRows.map Grid.ofRows
private theorem box17156_14_gram42_right_eq : splitChild? row17156Orientation.signs box17156_14_gram42_run0 0 0 1 2 (71047553525678) true = box17156_14_gram42_right := by decide +kernel

private def box17156_14_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_14_gram42_left.bind (run row17156Orientation.signs 32 0xb6a363a2a382a672a281a27182b5a1b4ba84a164b2a3a28384a2a382a6728432b132813282a1a271a321b3a8b1a682b5b2a4a1647164a672a271ba6185217421a3217120b1a682b5a1647164b243a672b1325132703282a1a271634185217421732143213210))).map Grid.toRows)
private def box17156_14_gram43_run0 : Option (Grid 12) := box17156_14_gram43_run0Rows.map Grid.ofRows
private theorem box17156_14_gram43_run0_eq : (box17156_14_gram42_left.bind (run row17156Orientation.signs 32 0xb6a363a2a382a672a281a27182b5a1b4ba84a164b2a3a28384a2a382a6728432b132813282a1a271a321b3a8b1a682b5b2a4a1647164a672a271ba6185217421a3217120b1a682b5a1647164b243a672b1325132703282a1a271634185217421732143213210)) = box17156_14_gram43_run0 := by decide +kernel

private def box17156_14_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_14_gram43_run0.bind (run row17156Orientation.signs 19 0xb6a363a2a382a672a281a27182b5a1b4ba84a164b2a3a28384a2a382a6728432b132813282a1))).map Grid.toRows)
private def box17156_14_gram43_run32 : Option (Grid 12) := box17156_14_gram43_run32Rows.map Grid.ofRows
private theorem box17156_14_gram43_run32_eq : (box17156_14_gram43_run0.bind (run row17156Orientation.signs 19 0xb6a363a2a382a672a281a27182b5a1b4ba84a164b2a3a28384a2a382a6728432b132813282a1)) = box17156_14_gram43_run32 := by decide +kernel

private theorem box17156_14_gram43_run : box17156_14_gram42_left.bind (run row17156Orientation.signs 51 0xb6a363a2a382a672a281a27182b5a1b4ba84a164b2a3a28384a2a382a6728432b132813282a1a271a321b3a8b1a682b5b2a4a1647164a672a271ba6185217421a3217120b1a682b5a1647164b243a672b1325132703282a1a271634185217421732143213210) = box17156_14_gram43_run32 :=
  run_from_eq row17156Orientation.signs 32 19 0xb6a363a2a382a672a281a27182b5a1b4ba84a164b2a3a28384a2a382a6728432b132813282a1a271a321b3a8b1a682b5b2a4a1647164a672a271ba6185217421a3217120b1a682b5a1647164b243a672b1325132703282a1a271634185217421732143213210 box17156_14_gram43_run0_eq (box17156_14_gram43_run32_eq)

def box17156_14_gram43 : Tree 12 := .close 51 0xb6a363a2a382a672a281a27182b5a1b4ba84a164b2a3a28384a2a382a6728432b132813282a1a271a321b3a8b1a682b5b2a4a1647164a672a271ba6185217421a3217120b1a682b5a1647164b243a672b1325132703282a1a271634185217421732143213210
private theorem box17156_14_gram43_checked : box17156_14_gram43.checkToFrom row17156Orientation.signs (fun _ => false) box17156_14_gram42_left = true :=
  Tree.checkToFrom_close_eq box17156_14_gram43_run (by decide +kernel)

private def box17156_14_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_14_gram42_right.bind (run row17156Orientation.signs 32 0x62a7a6b3a283a382ba32a271a321b3a882b5a1b4b2a4ba8484a26372b132a27185218421a3217321b1a682b5b2a4a1647164a67282a1a271ba61852174217164b2437162b142514274327321632143213210))).map Grid.toRows)
private def box17156_14_gram44_run0 : Option (Grid 12) := box17156_14_gram44_run0Rows.map Grid.ofRows
private theorem box17156_14_gram44_run0_eq : (box17156_14_gram42_right.bind (run row17156Orientation.signs 32 0x62a7a6b3a283a382ba32a271a321b3a882b5a1b4b2a4ba8484a26372b132a27185218421a3217321b1a682b5b2a4a1647164a67282a1a271ba61852174217164b2437162b142514274327321632143213210)) = box17156_14_gram44_run0 := by decide +kernel

private def box17156_14_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_14_gram44_run0.bind (run row17156Orientation.signs 9 0x62a7a6b3a283a382ba32a271a321b3a882b5))).map Grid.toRows)
private def box17156_14_gram44_run32 : Option (Grid 12) := box17156_14_gram44_run32Rows.map Grid.ofRows
private theorem box17156_14_gram44_run32_eq : (box17156_14_gram44_run0.bind (run row17156Orientation.signs 9 0x62a7a6b3a283a382ba32a271a321b3a882b5)) = box17156_14_gram44_run32 := by decide +kernel

private theorem box17156_14_gram44_run : box17156_14_gram42_right.bind (run row17156Orientation.signs 41 0x62a7a6b3a283a382ba32a271a321b3a882b5a1b4b2a4ba8484a26372b132a27185218421a3217321b1a682b5b2a4a1647164a67282a1a271ba61852174217164b2437162b142514274327321632143213210) = box17156_14_gram44_run32 :=
  run_from_eq row17156Orientation.signs 32 9 0x62a7a6b3a283a382ba32a271a321b3a882b5a1b4b2a4ba8484a26372b132a27185218421a3217321b1a682b5b2a4a1647164a67282a1a271ba61852174217164b2437162b142514274327321632143213210 box17156_14_gram44_run0_eq (box17156_14_gram44_run32_eq)

def box17156_14_gram44 : Tree 12 := .close 41 0x62a7a6b3a283a382ba32a271a321b3a882b5a1b4b2a4ba8484a26372b132a27185218421a3217321b1a682b5b2a4a1647164a67282a1a271ba61852174217164b2437162b142514274327321632143213210
private theorem box17156_14_gram44_checked : box17156_14_gram44.checkToFrom row17156Orientation.signs (fun _ => false) box17156_14_gram42_right = true :=
  Tree.checkToFrom_close_eq box17156_14_gram44_run (by decide +kernel)

def box17156_14_gram42 : Tree 12 := .split 14 0x73a182a182b3b3a8b2a4ba61a321a164a672a271a276b1647164a641 1 2 (71047553525678) box17156_14_gram43 box17156_14_gram44
private theorem box17156_14_gram42_checked : box17156_14_gram42.checkToFrom row17156Orientation.signs (fun _ => false) box17156_14_gram40_right = true :=
  Tree.checkToFrom_split_eq box17156_14_gram42_run box17156_14_gram42_left_eq box17156_14_gram42_right_eq box17156_14_gram43_checked box17156_14_gram44_checked

def box17156_14_gram40 : Tree 12 := .split 7 0x7432732171625142513243213210 1 6 (-132061714218580) box17156_14_gram41 box17156_14_gram42
private theorem box17156_14_gram40_checked : box17156_14_gram40.checkToFrom row17156Orientation.signs (fun _ => false) box17156_14_gram34_right = true :=
  Tree.checkToFrom_split_eq box17156_14_gram40_run box17156_14_gram40_left_eq box17156_14_gram40_right_eq box17156_14_gram41_checked box17156_14_gram42_checked

def box17156_14_gram34 : Tree 12 := .split 0 0x0 1 2 (65009097630397) box17156_14_gram35 box17156_14_gram40
private theorem box17156_14_gram34_checked : box17156_14_gram34.checkToFrom row17156Orientation.signs (fun _ => false) box17156_14_gram30_right = true :=
  Tree.checkToFrom_split_eq box17156_14_gram34_run box17156_14_gram34_left_eq box17156_14_gram34_right_eq box17156_14_gram35_checked box17156_14_gram40_checked

def box17156_14_gram30 : Tree 12 := .split 3 0x514243213210 1 6 (-143099958150569) box17156_14_gram31 box17156_14_gram34
theorem box17156_14_gram30_checked : box17156_14_gram30.checkToFrom row17156Orientation.signs (fun _ => false) box17156_14_gram6_right = true :=
  Tree.checkToFrom_split_eq box17156_14_gram30_run box17156_14_gram30_left_eq box17156_14_gram30_right_eq box17156_14_gram31_checked box17156_14_gram34_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
