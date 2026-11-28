module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box06.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box06.Bounds

/-! # Gram checks for row 17503 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_6_gram1172_run : box17503_6_gram1158_right.bind (run row17503Orientation.signs 0 0x0) = box17503_6_gram1158_right :=
  run_from_zero row17503Orientation.signs 0 box17503_6_gram1158_right

private def box17503_6_gram1172_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1158_right 0 0 1 8 (172583114980650) false).map Grid.toRows)
private def box17503_6_gram1172_left : Option (Grid 11) := box17503_6_gram1172_leftRows.map Grid.ofRows
private theorem box17503_6_gram1172_left_eq : splitChild? row17503Orientation.signs box17503_6_gram1158_right 0 0 1 8 (172583114980650) false = box17503_6_gram1172_left := by decide +kernel

private def box17503_6_gram1172_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1158_right 0 0 1 8 (172583114980650) true).map Grid.toRows)
private def box17503_6_gram1172_right : Option (Grid 11) := box17503_6_gram1172_rightRows.map Grid.ofRows
private theorem box17503_6_gram1172_right_eq : splitChild? row17503Orientation.signs box17503_6_gram1158_right 0 0 1 8 (172583114980650) true = box17503_6_gram1172_right := by decide +kernel

private theorem box17503_6_gram1173_run : box17503_6_gram1172_left.bind (run row17503Orientation.signs 0 0x0) = box17503_6_gram1172_left :=
  run_from_zero row17503Orientation.signs 0 box17503_6_gram1172_left

private def box17503_6_gram1173_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1172_left 0 0 1 10 (159067640473903) false).map Grid.toRows)
private def box17503_6_gram1173_left : Option (Grid 11) := box17503_6_gram1173_leftRows.map Grid.ofRows
private theorem box17503_6_gram1173_left_eq : splitChild? row17503Orientation.signs box17503_6_gram1172_left 0 0 1 10 (159067640473903) false = box17503_6_gram1173_left := by decide +kernel

private def box17503_6_gram1173_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1172_left 0 0 1 10 (159067640473903) true).map Grid.toRows)
private def box17503_6_gram1173_right : Option (Grid 11) := box17503_6_gram1173_rightRows.map Grid.ofRows
private theorem box17503_6_gram1173_right_eq : splitChild? row17503Orientation.signs box17503_6_gram1172_left 0 0 1 10 (159067640473903) true = box17503_6_gram1173_right := by decide +kernel

private def box17503_6_gram1174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1173_left.bind (run row17503Orientation.signs 8 0x9031918391a451a49381a94191a49183a371))).map Grid.toRows)
private def box17503_6_gram1174_run0 : Option (Grid 11) := box17503_6_gram1174_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1174_run0_eq : (box17503_6_gram1173_left.bind (run row17503Orientation.signs 8 0x9031918391a451a49381a94191a49183a371)) = box17503_6_gram1174_run0 := by decide +kernel

private def box17503_6_gram1174_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1174_run0.bind (run row17503Orientation.signs 1 0x9031))).map Grid.toRows)
private def box17503_6_gram1174_run8 : Option (Grid 11) := box17503_6_gram1174_run8Rows.map Grid.ofRows
private theorem box17503_6_gram1174_run8_eq : (box17503_6_gram1174_run0.bind (run row17503Orientation.signs 1 0x9031)) = box17503_6_gram1174_run8 := by decide +kernel

private theorem box17503_6_gram1174_run : box17503_6_gram1173_left.bind (run row17503Orientation.signs 9 0x9031918391a451a49381a94191a49183a371) = box17503_6_gram1174_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x9031918391a451a49381a94191a49183a371 box17503_6_gram1174_run0_eq (box17503_6_gram1174_run8_eq)

private def box17503_6_gram1174_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1174_run8 0 0 8 10 (-57309910024797) false).map Grid.toRows)
private def box17503_6_gram1174_left : Option (Grid 11) := box17503_6_gram1174_leftRows.map Grid.ofRows
private theorem box17503_6_gram1174_left_eq : splitChild? row17503Orientation.signs box17503_6_gram1174_run8 0 0 8 10 (-57309910024797) false = box17503_6_gram1174_left := by decide +kernel

private def box17503_6_gram1174_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1174_run8 0 0 8 10 (-57309910024797) true).map Grid.toRows)
private def box17503_6_gram1174_right : Option (Grid 11) := box17503_6_gram1174_rightRows.map Grid.ofRows
private theorem box17503_6_gram1174_right_eq : splitChild? row17503Orientation.signs box17503_6_gram1174_run8 0 0 8 10 (-57309910024797) true = box17503_6_gram1174_right := by decide +kernel

private def box17503_6_gram1175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1174_left.bind (run row17503Orientation.signs 6 0x84a184a554a153a891a851a8))).map Grid.toRows)
private def box17503_6_gram1175_run0 : Option (Grid 11) := box17503_6_gram1175_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1175_run0_eq : (box17503_6_gram1174_left.bind (run row17503Orientation.signs 6 0x84a184a554a153a891a851a8)) = box17503_6_gram1175_run0 := by decide +kernel

private theorem box17503_6_gram1175_run : box17503_6_gram1174_left.bind (run row17503Orientation.signs 6 0x84a184a554a153a891a851a8) = box17503_6_gram1175_run0 :=
  box17503_6_gram1175_run0_eq

private def box17503_6_gram1175_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1175_run0 0 0 1 8 (160261277774816) false).map Grid.toRows)
private def box17503_6_gram1175_left : Option (Grid 11) := box17503_6_gram1175_leftRows.map Grid.ofRows
private theorem box17503_6_gram1175_left_eq : splitChild? row17503Orientation.signs box17503_6_gram1175_run0 0 0 1 8 (160261277774816) false = box17503_6_gram1175_left := by decide +kernel

private def box17503_6_gram1175_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1175_run0 0 0 1 8 (160261277774816) true).map Grid.toRows)
private def box17503_6_gram1175_right : Option (Grid 11) := box17503_6_gram1175_rightRows.map Grid.ofRows
private theorem box17503_6_gram1175_right_eq : splitChild? row17503Orientation.signs box17503_6_gram1175_run0 0 0 1 8 (160261277774816) true = box17503_6_gram1175_right := by decide +kernel

private def box17503_6_gram1176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1175_left.bind (run row17503Orientation.signs 8 0x312032a921a9a28591a4a94382a093a8a985a943954354a14381a251215051a850a884a1a981a3819381a0818031))).map Grid.toRows)
private def box17503_6_gram1176_run0 : Option (Grid 11) := box17503_6_gram1176_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1176_run0_eq : (box17503_6_gram1175_left.bind (run row17503Orientation.signs 8 0x312032a921a9a28591a4a94382a093a8a985a943954354a14381a251215051a850a884a1a981a3819381a0818031)) = box17503_6_gram1176_run0 := by decide +kernel

private def box17503_6_gram1176_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1176_run0.bind (run row17503Orientation.signs 8 0x312032a921a9a28591a4a94382a093a8a985a943954354a14381a2512150))).map Grid.toRows)
private def box17503_6_gram1176_run8 : Option (Grid 11) := box17503_6_gram1176_run8Rows.map Grid.ofRows
private theorem box17503_6_gram1176_run8_eq : (box17503_6_gram1176_run0.bind (run row17503Orientation.signs 8 0x312032a921a9a28591a4a94382a093a8a985a943954354a14381a2512150)) = box17503_6_gram1176_run8 := by decide +kernel

private def box17503_6_gram1176_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1176_run8.bind (run row17503Orientation.signs 7 0x312032a921a9a28591a4a94382a0))).map Grid.toRows)
private def box17503_6_gram1176_run16 : Option (Grid 11) := box17503_6_gram1176_run16Rows.map Grid.ofRows
private theorem box17503_6_gram1176_run16_eq : (box17503_6_gram1176_run8.bind (run row17503Orientation.signs 7 0x312032a921a9a28591a4a94382a0)) = box17503_6_gram1176_run16 := by decide +kernel

private theorem box17503_6_gram1176_run : box17503_6_gram1175_left.bind (run row17503Orientation.signs 23 0x312032a921a9a28591a4a94382a093a8a985a943954354a14381a251215051a850a884a1a981a3819381a0818031) = box17503_6_gram1176_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x312032a921a9a28591a4a94382a093a8a985a943954354a14381a251215051a850a884a1a981a3819381a0818031 box17503_6_gram1176_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x312032a921a9a28591a4a94382a093a8a985a943954354a14381a2512150 box17503_6_gram1176_run8_eq (box17503_6_gram1176_run16_eq))

def box17503_6_gram1176 : Tree 11 := .close 23 0x312032a921a9a28591a4a94382a093a8a985a943954354a14381a251215051a850a884a1a981a3819381a0818031
private theorem box17503_6_gram1176_checked : box17503_6_gram1176.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1175_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram1176_run (by decide +kernel)

private def box17503_6_gram1177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1175_right.bind (run row17503Orientation.signs 8 0x80944093905292a19381a25191809130213032a88295a28591a49043905292a182a0321095a893a891a8a98591a4a9434381a251215095a893a851a850a8a9439543504384a140a1a981a38193814381a0818031))).map Grid.toRows)
private def box17503_6_gram1177_run0 : Option (Grid 11) := box17503_6_gram1177_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1177_run0_eq : (box17503_6_gram1175_right.bind (run row17503Orientation.signs 8 0x80944093905292a19381a25191809130213032a88295a28591a49043905292a182a0321095a893a891a8a98591a4a9434381a251215095a893a851a850a8a9439543504384a140a1a981a38193814381a0818031)) = box17503_6_gram1177_run0 := by decide +kernel

private def box17503_6_gram1177_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1177_run0.bind (run row17503Orientation.signs 8 0x80944093905292a19381a25191809130213032a88295a28591a49043905292a182a0321095a893a891a8a98591a4a9434381a251215095a893a851a850a8a94395435043))).map Grid.toRows)
private def box17503_6_gram1177_run8 : Option (Grid 11) := box17503_6_gram1177_run8Rows.map Grid.ofRows
private theorem box17503_6_gram1177_run8_eq : (box17503_6_gram1177_run0.bind (run row17503Orientation.signs 8 0x80944093905292a19381a25191809130213032a88295a28591a49043905292a182a0321095a893a891a8a98591a4a9434381a251215095a893a851a850a8a94395435043)) = box17503_6_gram1177_run8 := by decide +kernel

private def box17503_6_gram1177_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1177_run8.bind (run row17503Orientation.signs 8 0x80944093905292a19381a25191809130213032a88295a28591a49043905292a182a0321095a893a891a8a98591a4a9434381a251))).map Grid.toRows)
private def box17503_6_gram1177_run16 : Option (Grid 11) := box17503_6_gram1177_run16Rows.map Grid.ofRows
private theorem box17503_6_gram1177_run16_eq : (box17503_6_gram1177_run8.bind (run row17503Orientation.signs 8 0x80944093905292a19381a25191809130213032a88295a28591a49043905292a182a0321095a893a891a8a98591a4a9434381a251)) = box17503_6_gram1177_run16 := by decide +kernel

private def box17503_6_gram1177_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1177_run16.bind (run row17503Orientation.signs 8 0x80944093905292a19381a25191809130213032a88295a28591a49043905292a182a03210))).map Grid.toRows)
private def box17503_6_gram1177_run24 : Option (Grid 11) := box17503_6_gram1177_run24Rows.map Grid.ofRows
private theorem box17503_6_gram1177_run24_eq : (box17503_6_gram1177_run16.bind (run row17503Orientation.signs 8 0x80944093905292a19381a25191809130213032a88295a28591a49043905292a182a03210)) = box17503_6_gram1177_run24 := by decide +kernel

private def box17503_6_gram1177_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1177_run24.bind (run row17503Orientation.signs 8 0x80944093905292a19381a25191809130213032a8))).map Grid.toRows)
private def box17503_6_gram1177_run32 : Option (Grid 11) := box17503_6_gram1177_run32Rows.map Grid.ofRows
private theorem box17503_6_gram1177_run32_eq : (box17503_6_gram1177_run24.bind (run row17503Orientation.signs 8 0x80944093905292a19381a25191809130213032a8)) = box17503_6_gram1177_run32 := by decide +kernel

private def box17503_6_gram1177_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1177_run32.bind (run row17503Orientation.signs 2 0x80944093))).map Grid.toRows)
private def box17503_6_gram1177_run40 : Option (Grid 11) := box17503_6_gram1177_run40Rows.map Grid.ofRows
private theorem box17503_6_gram1177_run40_eq : (box17503_6_gram1177_run32.bind (run row17503Orientation.signs 2 0x80944093)) = box17503_6_gram1177_run40 := by decide +kernel

private theorem box17503_6_gram1177_run : box17503_6_gram1175_right.bind (run row17503Orientation.signs 42 0x80944093905292a19381a25191809130213032a88295a28591a49043905292a182a0321095a893a891a8a98591a4a9434381a251215095a893a851a850a8a9439543504384a140a1a981a38193814381a0818031) = box17503_6_gram1177_run40 :=
  run_from_eq row17503Orientation.signs 8 34 0x80944093905292a19381a25191809130213032a88295a28591a49043905292a182a0321095a893a891a8a98591a4a9434381a251215095a893a851a850a8a9439543504384a140a1a981a38193814381a0818031 box17503_6_gram1177_run0_eq (run_from_eq row17503Orientation.signs 8 26 0x80944093905292a19381a25191809130213032a88295a28591a49043905292a182a0321095a893a891a8a98591a4a9434381a251215095a893a851a850a8a94395435043 box17503_6_gram1177_run8_eq (run_from_eq row17503Orientation.signs 8 18 0x80944093905292a19381a25191809130213032a88295a28591a49043905292a182a0321095a893a891a8a98591a4a9434381a251 box17503_6_gram1177_run16_eq (run_from_eq row17503Orientation.signs 8 10 0x80944093905292a19381a25191809130213032a88295a28591a49043905292a182a03210 box17503_6_gram1177_run24_eq (run_from_eq row17503Orientation.signs 8 2 0x80944093905292a19381a25191809130213032a8 box17503_6_gram1177_run32_eq (box17503_6_gram1177_run40_eq)))))

def box17503_6_gram1177 : Tree 11 := .close 42 0x80944093905292a19381a25191809130213032a88295a28591a49043905292a182a0321095a893a891a8a98591a4a9434381a251215095a893a851a850a8a9439543504384a140a1a981a38193814381a0818031
private theorem box17503_6_gram1177_checked : box17503_6_gram1177.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1175_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram1177_run (by decide +kernel)

def box17503_6_gram1175 : Tree 11 := .split 6 0x84a184a554a153a891a851a8 1 8 (160261277774816) box17503_6_gram1176 box17503_6_gram1177
private theorem box17503_6_gram1175_checked : box17503_6_gram1175.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1174_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram1175_run box17503_6_gram1175_left_eq box17503_6_gram1175_right_eq box17503_6_gram1176_checked box17503_6_gram1177_checked

private def box17503_6_gram1178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1174_right.bind (run row17503Orientation.signs 2 0xa25151a8))).map Grid.toRows)
private def box17503_6_gram1178_run0 : Option (Grid 11) := box17503_6_gram1178_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1178_run0_eq : (box17503_6_gram1174_right.bind (run row17503Orientation.signs 2 0xa25151a8)) = box17503_6_gram1178_run0 := by decide +kernel

private theorem box17503_6_gram1178_run : box17503_6_gram1174_right.bind (run row17503Orientation.signs 2 0xa25151a8) = box17503_6_gram1178_run0 :=
  box17503_6_gram1178_run0_eq

private def box17503_6_gram1178_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1178_run0 0 0 1 8 (160261277774816) false).map Grid.toRows)
private def box17503_6_gram1178_left : Option (Grid 11) := box17503_6_gram1178_leftRows.map Grid.ofRows
private theorem box17503_6_gram1178_left_eq : splitChild? row17503Orientation.signs box17503_6_gram1178_run0 0 0 1 8 (160261277774816) false = box17503_6_gram1178_left := by decide +kernel

private def box17503_6_gram1178_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1178_run0 0 0 1 8 (160261277774816) true).map Grid.toRows)
private def box17503_6_gram1178_right : Option (Grid 11) := box17503_6_gram1178_rightRows.map Grid.ofRows
private theorem box17503_6_gram1178_right_eq : splitChild? row17503Orientation.signs box17503_6_gram1178_run0 0 0 1 8 (160261277774816) true = box17503_6_gram1178_right := by decide +kernel

private def box17503_6_gram1179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1178_left.bind (run row17503Orientation.signs 8 0xa941a921918091302130a92032a993a832a890a8a285a943905282a095a893a8a2859285a943954354a1a9819381438182a053a851a850a89184918384a1a3819381a0818031))).map Grid.toRows)
private def box17503_6_gram1179_run0 : Option (Grid 11) := box17503_6_gram1179_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1179_run0_eq : (box17503_6_gram1178_left.bind (run row17503Orientation.signs 8 0xa941a921918091302130a92032a993a832a890a8a285a943905282a095a893a8a2859285a943954354a1a9819381438182a053a851a850a89184918384a1a3819381a0818031)) = box17503_6_gram1179_run0 := by decide +kernel

private def box17503_6_gram1179_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1179_run0.bind (run row17503Orientation.signs 8 0xa941a921918091302130a92032a993a832a890a8a285a943905282a095a893a8a2859285a943954354a1a9819381438182a053a851a8))).map Grid.toRows)
private def box17503_6_gram1179_run8 : Option (Grid 11) := box17503_6_gram1179_run8Rows.map Grid.ofRows
private theorem box17503_6_gram1179_run8_eq : (box17503_6_gram1179_run0.bind (run row17503Orientation.signs 8 0xa941a921918091302130a92032a993a832a890a8a285a943905282a095a893a8a2859285a943954354a1a9819381438182a053a851a8)) = box17503_6_gram1179_run8 := by decide +kernel

private def box17503_6_gram1179_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1179_run8.bind (run row17503Orientation.signs 8 0xa941a921918091302130a92032a993a832a890a8a285a943905282a095a893a8a2859285a943))).map Grid.toRows)
private def box17503_6_gram1179_run16 : Option (Grid 11) := box17503_6_gram1179_run16Rows.map Grid.ofRows
private theorem box17503_6_gram1179_run16_eq : (box17503_6_gram1179_run8.bind (run row17503Orientation.signs 8 0xa941a921918091302130a92032a993a832a890a8a285a943905282a095a893a8a2859285a943)) = box17503_6_gram1179_run16 := by decide +kernel

private def box17503_6_gram1179_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1179_run16.bind (run row17503Orientation.signs 8 0xa941a921918091302130a92032a993a832a890a8a285))).map Grid.toRows)
private def box17503_6_gram1179_run24 : Option (Grid 11) := box17503_6_gram1179_run24Rows.map Grid.ofRows
private theorem box17503_6_gram1179_run24_eq : (box17503_6_gram1179_run16.bind (run row17503Orientation.signs 8 0xa941a921918091302130a92032a993a832a890a8a285)) = box17503_6_gram1179_run24 := by decide +kernel

private def box17503_6_gram1179_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1179_run24.bind (run row17503Orientation.signs 3 0xa941a9219180))).map Grid.toRows)
private def box17503_6_gram1179_run32 : Option (Grid 11) := box17503_6_gram1179_run32Rows.map Grid.ofRows
private theorem box17503_6_gram1179_run32_eq : (box17503_6_gram1179_run24.bind (run row17503Orientation.signs 3 0xa941a9219180)) = box17503_6_gram1179_run32 := by decide +kernel

private theorem box17503_6_gram1179_run : box17503_6_gram1178_left.bind (run row17503Orientation.signs 35 0xa941a921918091302130a92032a993a832a890a8a285a943905282a095a893a8a2859285a943954354a1a9819381438182a053a851a850a89184918384a1a3819381a0818031) = box17503_6_gram1179_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0xa941a921918091302130a92032a993a832a890a8a285a943905282a095a893a8a2859285a943954354a1a9819381438182a053a851a850a89184918384a1a3819381a0818031 box17503_6_gram1179_run0_eq (run_from_eq row17503Orientation.signs 8 19 0xa941a921918091302130a92032a993a832a890a8a285a943905282a095a893a8a2859285a943954354a1a9819381438182a053a851a8 box17503_6_gram1179_run8_eq (run_from_eq row17503Orientation.signs 8 11 0xa941a921918091302130a92032a993a832a890a8a285a943905282a095a893a8a2859285a943 box17503_6_gram1179_run16_eq (run_from_eq row17503Orientation.signs 8 3 0xa941a921918091302130a92032a993a832a890a8a285 box17503_6_gram1179_run24_eq (box17503_6_gram1179_run32_eq))))

def box17503_6_gram1179 : Tree 11 := .close 35 0xa941a921918091302130a92032a993a832a890a8a285a943905282a095a893a8a2859285a943954354a1a9819381438182a053a851a850a89184918384a1a3819381a0818031
private theorem box17503_6_gram1179_checked : box17503_6_gram1179.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1178_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram1179_run (by decide +kernel)

private def box17503_6_gram1180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1178_right.bind (run row17503Orientation.signs 8 0x8094409390524081849092859043905282a095a893a8a2859285a943954354a193814381a94182a053a891a851a850a884a140a1a381a0818031))).map Grid.toRows)
private def box17503_6_gram1180_run0 : Option (Grid 11) := box17503_6_gram1180_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1180_run0_eq : (box17503_6_gram1178_right.bind (run row17503Orientation.signs 8 0x8094409390524081849092859043905282a095a893a8a2859285a943954354a193814381a94182a053a891a851a850a884a140a1a381a0818031)) = box17503_6_gram1180_run0 := by decide +kernel

private def box17503_6_gram1180_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1180_run0.bind (run row17503Orientation.signs 8 0x8094409390524081849092859043905282a095a893a8a2859285a943954354a193814381a94182a053a8))).map Grid.toRows)
private def box17503_6_gram1180_run8 : Option (Grid 11) := box17503_6_gram1180_run8Rows.map Grid.ofRows
private theorem box17503_6_gram1180_run8_eq : (box17503_6_gram1180_run0.bind (run row17503Orientation.signs 8 0x8094409390524081849092859043905282a095a893a8a2859285a943954354a193814381a94182a053a8)) = box17503_6_gram1180_run8 := by decide +kernel

private def box17503_6_gram1180_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1180_run8.bind (run row17503Orientation.signs 8 0x8094409390524081849092859043905282a095a893a8a2859285))).map Grid.toRows)
private def box17503_6_gram1180_run16 : Option (Grid 11) := box17503_6_gram1180_run16Rows.map Grid.ofRows
private theorem box17503_6_gram1180_run16_eq : (box17503_6_gram1180_run8.bind (run row17503Orientation.signs 8 0x8094409390524081849092859043905282a095a893a8a2859285)) = box17503_6_gram1180_run16 := by decide +kernel

private def box17503_6_gram1180_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1180_run16.bind (run row17503Orientation.signs 5 0x80944093905240818490))).map Grid.toRows)
private def box17503_6_gram1180_run24 : Option (Grid 11) := box17503_6_gram1180_run24Rows.map Grid.ofRows
private theorem box17503_6_gram1180_run24_eq : (box17503_6_gram1180_run16.bind (run row17503Orientation.signs 5 0x80944093905240818490)) = box17503_6_gram1180_run24 := by decide +kernel

private theorem box17503_6_gram1180_run : box17503_6_gram1178_right.bind (run row17503Orientation.signs 29 0x8094409390524081849092859043905282a095a893a8a2859285a943954354a193814381a94182a053a891a851a850a884a140a1a381a0818031) = box17503_6_gram1180_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x8094409390524081849092859043905282a095a893a8a2859285a943954354a193814381a94182a053a891a851a850a884a140a1a381a0818031 box17503_6_gram1180_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x8094409390524081849092859043905282a095a893a8a2859285a943954354a193814381a94182a053a8 box17503_6_gram1180_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x8094409390524081849092859043905282a095a893a8a2859285 box17503_6_gram1180_run16_eq (box17503_6_gram1180_run24_eq)))

def box17503_6_gram1180 : Tree 11 := .close 29 0x8094409390524081849092859043905282a095a893a8a2859285a943954354a193814381a94182a053a891a851a850a884a140a1a381a0818031
private theorem box17503_6_gram1180_checked : box17503_6_gram1180.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1178_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram1180_run (by decide +kernel)

def box17503_6_gram1178 : Tree 11 := .split 2 0xa25151a8 1 8 (160261277774816) box17503_6_gram1179 box17503_6_gram1180
private theorem box17503_6_gram1178_checked : box17503_6_gram1178.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1174_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram1178_run box17503_6_gram1178_left_eq box17503_6_gram1178_right_eq box17503_6_gram1179_checked box17503_6_gram1180_checked

def box17503_6_gram1174 : Tree 11 := .split 9 0x9031918391a451a49381a94191a49183a371 8 10 (-57309910024797) box17503_6_gram1175 box17503_6_gram1178
private theorem box17503_6_gram1174_checked : box17503_6_gram1174.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1173_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram1174_run box17503_6_gram1174_left_eq box17503_6_gram1174_right_eq box17503_6_gram1175_checked box17503_6_gram1178_checked

private def box17503_6_gram1181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1173_right.bind (run row17503Orientation.signs 5 0x54a151a454a151a451a8))).map Grid.toRows)
private def box17503_6_gram1181_run0 : Option (Grid 11) := box17503_6_gram1181_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1181_run0_eq : (box17503_6_gram1173_right.bind (run row17503Orientation.signs 5 0x54a151a454a151a451a8)) = box17503_6_gram1181_run0 := by decide +kernel

private theorem box17503_6_gram1181_run : box17503_6_gram1173_right.bind (run row17503Orientation.signs 5 0x54a151a454a151a451a8) = box17503_6_gram1181_run0 :=
  box17503_6_gram1181_run0_eq

private def box17503_6_gram1181_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1181_run0 0 0 8 10 (-57309910024797) false).map Grid.toRows)
private def box17503_6_gram1181_left : Option (Grid 11) := box17503_6_gram1181_leftRows.map Grid.ofRows
private theorem box17503_6_gram1181_left_eq : splitChild? row17503Orientation.signs box17503_6_gram1181_run0 0 0 8 10 (-57309910024797) false = box17503_6_gram1181_left := by decide +kernel

private def box17503_6_gram1181_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1181_run0 0 0 8 10 (-57309910024797) true).map Grid.toRows)
private def box17503_6_gram1181_right : Option (Grid 11) := box17503_6_gram1181_rightRows.map Grid.ofRows
private theorem box17503_6_gram1181_right_eq : splitChild? row17503Orientation.signs box17503_6_gram1181_run0 0 0 8 10 (-57309910024797) true = box17503_6_gram1181_right := by decide +kernel

private def box17503_6_gram1182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1181_left.bind (run row17503Orientation.signs 8 0x54a184a591a451a4504354a14381a941903191a451a454a1938153a891a851a884a140a1a981a381a081))).map Grid.toRows)
private def box17503_6_gram1182_run0 : Option (Grid 11) := box17503_6_gram1182_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1182_run0_eq : (box17503_6_gram1181_left.bind (run row17503Orientation.signs 8 0x54a184a591a451a4504354a14381a941903191a451a454a1938153a891a851a884a140a1a981a381a081)) = box17503_6_gram1182_run0 := by decide +kernel

private def box17503_6_gram1182_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1182_run0.bind (run row17503Orientation.signs 8 0x54a184a591a451a4504354a14381a941903191a451a454a19381))).map Grid.toRows)
private def box17503_6_gram1182_run8 : Option (Grid 11) := box17503_6_gram1182_run8Rows.map Grid.ofRows
private theorem box17503_6_gram1182_run8_eq : (box17503_6_gram1182_run0.bind (run row17503Orientation.signs 8 0x54a184a591a451a4504354a14381a941903191a451a454a19381)) = box17503_6_gram1182_run8 := by decide +kernel

private def box17503_6_gram1182_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1182_run8.bind (run row17503Orientation.signs 5 0x54a184a591a451a45043))).map Grid.toRows)
private def box17503_6_gram1182_run16 : Option (Grid 11) := box17503_6_gram1182_run16Rows.map Grid.ofRows
private theorem box17503_6_gram1182_run16_eq : (box17503_6_gram1182_run8.bind (run row17503Orientation.signs 5 0x54a184a591a451a45043)) = box17503_6_gram1182_run16 := by decide +kernel

private theorem box17503_6_gram1182_run : box17503_6_gram1181_left.bind (run row17503Orientation.signs 21 0x54a184a591a451a4504354a14381a941903191a451a454a1938153a891a851a884a140a1a981a381a081) = box17503_6_gram1182_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x54a184a591a451a4504354a14381a941903191a451a454a1938153a891a851a884a140a1a981a381a081 box17503_6_gram1182_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x54a184a591a451a4504354a14381a941903191a451a454a19381 box17503_6_gram1182_run8_eq (box17503_6_gram1182_run16_eq))

private def box17503_6_gram1182_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1182_run16 0 0 1 8 (160261277774816) false).map Grid.toRows)
private def box17503_6_gram1182_left : Option (Grid 11) := box17503_6_gram1182_leftRows.map Grid.ofRows
private theorem box17503_6_gram1182_left_eq : splitChild? row17503Orientation.signs box17503_6_gram1182_run16 0 0 1 8 (160261277774816) false = box17503_6_gram1182_left := by decide +kernel

private def box17503_6_gram1182_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1182_run16 0 0 1 8 (160261277774816) true).map Grid.toRows)
private def box17503_6_gram1182_right : Option (Grid 11) := box17503_6_gram1182_rightRows.map Grid.ofRows
private theorem box17503_6_gram1182_right_eq : splitChild? row17503Orientation.signs box17503_6_gram1182_run16 0 0 1 8 (160261277774816) true = box17503_6_gram1182_right := by decide +kernel

private def box17503_6_gram1183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1182_left.bind (run row17503Orientation.signs 8 0x321032a8219882a5a285928591a4a293a3919381a94182a09180321091a4a943905292a143819081a251215095a891a851a890a850a8a98591a4a943954384a1a38193814381a0818031))).map Grid.toRows)
private def box17503_6_gram1183_run0 : Option (Grid 11) := box17503_6_gram1183_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1183_run0_eq : (box17503_6_gram1182_left.bind (run row17503Orientation.signs 8 0x321032a8219882a5a285928591a4a293a3919381a94182a09180321091a4a943905292a143819081a251215095a891a851a890a850a8a98591a4a943954384a1a38193814381a0818031)) = box17503_6_gram1183_run0 := by decide +kernel

private def box17503_6_gram1183_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1183_run0.bind (run row17503Orientation.signs 8 0x321032a8219882a5a285928591a4a293a3919381a94182a09180321091a4a943905292a143819081a251215095a891a851a890a850a8a98591a4))).map Grid.toRows)
private def box17503_6_gram1183_run8 : Option (Grid 11) := box17503_6_gram1183_run8Rows.map Grid.ofRows
private theorem box17503_6_gram1183_run8_eq : (box17503_6_gram1183_run0.bind (run row17503Orientation.signs 8 0x321032a8219882a5a285928591a4a293a3919381a94182a09180321091a4a943905292a143819081a251215095a891a851a890a850a8a98591a4)) = box17503_6_gram1183_run8 := by decide +kernel

private def box17503_6_gram1183_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1183_run8.bind (run row17503Orientation.signs 8 0x321032a8219882a5a285928591a4a293a3919381a94182a09180321091a4a943905292a143819081a251))).map Grid.toRows)
private def box17503_6_gram1183_run16 : Option (Grid 11) := box17503_6_gram1183_run16Rows.map Grid.ofRows
private theorem box17503_6_gram1183_run16_eq : (box17503_6_gram1183_run8.bind (run row17503Orientation.signs 8 0x321032a8219882a5a285928591a4a293a3919381a94182a09180321091a4a943905292a143819081a251)) = box17503_6_gram1183_run16 := by decide +kernel

private def box17503_6_gram1183_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1183_run16.bind (run row17503Orientation.signs 8 0x321032a8219882a5a285928591a4a293a3919381a94182a09180))).map Grid.toRows)
private def box17503_6_gram1183_run24 : Option (Grid 11) := box17503_6_gram1183_run24Rows.map Grid.ofRows
private theorem box17503_6_gram1183_run24_eq : (box17503_6_gram1183_run16.bind (run row17503Orientation.signs 8 0x321032a8219882a5a285928591a4a293a3919381a94182a09180)) = box17503_6_gram1183_run24 := by decide +kernel

private def box17503_6_gram1183_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1183_run24.bind (run row17503Orientation.signs 5 0x321032a8219882a5a285))).map Grid.toRows)
private def box17503_6_gram1183_run32 : Option (Grid 11) := box17503_6_gram1183_run32Rows.map Grid.ofRows
private theorem box17503_6_gram1183_run32_eq : (box17503_6_gram1183_run24.bind (run row17503Orientation.signs 5 0x321032a8219882a5a285)) = box17503_6_gram1183_run32 := by decide +kernel

private theorem box17503_6_gram1183_run : box17503_6_gram1182_left.bind (run row17503Orientation.signs 37 0x321032a8219882a5a285928591a4a293a3919381a94182a09180321091a4a943905292a143819081a251215095a891a851a890a850a8a98591a4a943954384a1a38193814381a0818031) = box17503_6_gram1183_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0x321032a8219882a5a285928591a4a293a3919381a94182a09180321091a4a943905292a143819081a251215095a891a851a890a850a8a98591a4a943954384a1a38193814381a0818031 box17503_6_gram1183_run0_eq (run_from_eq row17503Orientation.signs 8 21 0x321032a8219882a5a285928591a4a293a3919381a94182a09180321091a4a943905292a143819081a251215095a891a851a890a850a8a98591a4 box17503_6_gram1183_run8_eq (run_from_eq row17503Orientation.signs 8 13 0x321032a8219882a5a285928591a4a293a3919381a94182a09180321091a4a943905292a143819081a251 box17503_6_gram1183_run16_eq (run_from_eq row17503Orientation.signs 8 5 0x321032a8219882a5a285928591a4a293a3919381a94182a09180 box17503_6_gram1183_run24_eq (box17503_6_gram1183_run32_eq))))

def box17503_6_gram1183 : Tree 11 := .close 37 0x321032a8219882a5a285928591a4a293a3919381a94182a09180321091a4a943905292a143819081a251215095a891a851a890a850a8a98591a4a943954384a1a38193814381a0818031
private theorem box17503_6_gram1183_checked : box17503_6_gram1183.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1182_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram1183_run (by decide +kernel)

private def box17503_6_gram1184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1182_right.bind (run row17503Orientation.signs 8 0x321021a932a8219882a591a492a382a3a293a3919381a251a9419180213032103295a98591a451a4a943905254a192a143819081a251a9419031215095a893a853a891a851a850a8a98591a484a3a943954384a1a38193814381a0818031))).map Grid.toRows)
private def box17503_6_gram1184_run0 : Option (Grid 11) := box17503_6_gram1184_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1184_run0_eq : (box17503_6_gram1182_right.bind (run row17503Orientation.signs 8 0x321021a932a8219882a591a492a382a3a293a3919381a251a9419180213032103295a98591a451a4a943905254a192a143819081a251a9419031215095a893a853a891a851a850a8a98591a484a3a943954384a1a38193814381a0818031)) = box17503_6_gram1184_run0 := by decide +kernel

private def box17503_6_gram1184_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1184_run0.bind (run row17503Orientation.signs 8 0x321021a932a8219882a591a492a382a3a293a3919381a251a9419180213032103295a98591a451a4a943905254a192a143819081a251a9419031215095a893a853a891a851a850a8a98591a484a3))).map Grid.toRows)
private def box17503_6_gram1184_run8 : Option (Grid 11) := box17503_6_gram1184_run8Rows.map Grid.ofRows
private theorem box17503_6_gram1184_run8_eq : (box17503_6_gram1184_run0.bind (run row17503Orientation.signs 8 0x321021a932a8219882a591a492a382a3a293a3919381a251a9419180213032103295a98591a451a4a943905254a192a143819081a251a9419031215095a893a853a891a851a850a8a98591a484a3)) = box17503_6_gram1184_run8 := by decide +kernel

private def box17503_6_gram1184_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1184_run8.bind (run row17503Orientation.signs 8 0x321021a932a8219882a591a492a382a3a293a3919381a251a9419180213032103295a98591a451a4a943905254a192a143819081a251a9419031215095a8))).map Grid.toRows)
private def box17503_6_gram1184_run16 : Option (Grid 11) := box17503_6_gram1184_run16Rows.map Grid.ofRows
private theorem box17503_6_gram1184_run16_eq : (box17503_6_gram1184_run8.bind (run row17503Orientation.signs 8 0x321021a932a8219882a591a492a382a3a293a3919381a251a9419180213032103295a98591a451a4a943905254a192a143819081a251a9419031215095a8)) = box17503_6_gram1184_run16 := by decide +kernel

private def box17503_6_gram1184_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1184_run16.bind (run row17503Orientation.signs 8 0x321021a932a8219882a591a492a382a3a293a3919381a251a9419180213032103295a98591a451a4a943905254a1))).map Grid.toRows)
private def box17503_6_gram1184_run24 : Option (Grid 11) := box17503_6_gram1184_run24Rows.map Grid.ofRows
private theorem box17503_6_gram1184_run24_eq : (box17503_6_gram1184_run16.bind (run row17503Orientation.signs 8 0x321021a932a8219882a591a492a382a3a293a3919381a251a9419180213032103295a98591a451a4a943905254a1)) = box17503_6_gram1184_run24 := by decide +kernel

private def box17503_6_gram1184_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1184_run24.bind (run row17503Orientation.signs 8 0x321021a932a8219882a591a492a382a3a293a3919381a251a94191802130))).map Grid.toRows)
private def box17503_6_gram1184_run32 : Option (Grid 11) := box17503_6_gram1184_run32Rows.map Grid.ofRows
private theorem box17503_6_gram1184_run32_eq : (box17503_6_gram1184_run24.bind (run row17503Orientation.signs 8 0x321021a932a8219882a591a492a382a3a293a3919381a251a94191802130)) = box17503_6_gram1184_run32 := by decide +kernel

private def box17503_6_gram1184_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1184_run32.bind (run row17503Orientation.signs 7 0x321021a932a8219882a591a492a3))).map Grid.toRows)
private def box17503_6_gram1184_run40 : Option (Grid 11) := box17503_6_gram1184_run40Rows.map Grid.ofRows
private theorem box17503_6_gram1184_run40_eq : (box17503_6_gram1184_run32.bind (run row17503Orientation.signs 7 0x321021a932a8219882a591a492a3)) = box17503_6_gram1184_run40 := by decide +kernel

private theorem box17503_6_gram1184_run : box17503_6_gram1182_right.bind (run row17503Orientation.signs 47 0x321021a932a8219882a591a492a382a3a293a3919381a251a9419180213032103295a98591a451a4a943905254a192a143819081a251a9419031215095a893a853a891a851a850a8a98591a484a3a943954384a1a38193814381a0818031) = box17503_6_gram1184_run40 :=
  run_from_eq row17503Orientation.signs 8 39 0x321021a932a8219882a591a492a382a3a293a3919381a251a9419180213032103295a98591a451a4a943905254a192a143819081a251a9419031215095a893a853a891a851a850a8a98591a484a3a943954384a1a38193814381a0818031 box17503_6_gram1184_run0_eq (run_from_eq row17503Orientation.signs 8 31 0x321021a932a8219882a591a492a382a3a293a3919381a251a9419180213032103295a98591a451a4a943905254a192a143819081a251a9419031215095a893a853a891a851a850a8a98591a484a3 box17503_6_gram1184_run8_eq (run_from_eq row17503Orientation.signs 8 23 0x321021a932a8219882a591a492a382a3a293a3919381a251a9419180213032103295a98591a451a4a943905254a192a143819081a251a9419031215095a8 box17503_6_gram1184_run16_eq (run_from_eq row17503Orientation.signs 8 15 0x321021a932a8219882a591a492a382a3a293a3919381a251a9419180213032103295a98591a451a4a943905254a1 box17503_6_gram1184_run24_eq (run_from_eq row17503Orientation.signs 8 7 0x321021a932a8219882a591a492a382a3a293a3919381a251a94191802130 box17503_6_gram1184_run32_eq (box17503_6_gram1184_run40_eq)))))

def box17503_6_gram1184 : Tree 11 := .close 47 0x321021a932a8219882a591a492a382a3a293a3919381a251a9419180213032103295a98591a451a4a943905254a192a143819081a251a9419031215095a893a853a891a851a850a8a98591a484a3a943954384a1a38193814381a0818031
private theorem box17503_6_gram1184_checked : box17503_6_gram1184.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1182_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram1184_run (by decide +kernel)

def box17503_6_gram1182 : Tree 11 := .split 21 0x54a184a591a451a4504354a14381a941903191a451a454a1938153a891a851a884a140a1a981a381a081 1 8 (160261277774816) box17503_6_gram1183 box17503_6_gram1184
private theorem box17503_6_gram1182_checked : box17503_6_gram1182.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1181_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram1182_run box17503_6_gram1182_left_eq box17503_6_gram1182_right_eq box17503_6_gram1183_checked box17503_6_gram1184_checked

private def box17503_6_gram1185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1181_right.bind (run row17503Orientation.signs 8 0x91a451a454a1a251a94191a484a191a851a884a5))).map Grid.toRows)
private def box17503_6_gram1185_run0 : Option (Grid 11) := box17503_6_gram1185_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1185_run0_eq : (box17503_6_gram1181_right.bind (run row17503Orientation.signs 8 0x91a451a454a1a251a94191a484a191a851a884a5)) = box17503_6_gram1185_run0 := by decide +kernel

private def box17503_6_gram1185_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1185_run0.bind (run row17503Orientation.signs 2 0x91a451a4))).map Grid.toRows)
private def box17503_6_gram1185_run8 : Option (Grid 11) := box17503_6_gram1185_run8Rows.map Grid.ofRows
private theorem box17503_6_gram1185_run8_eq : (box17503_6_gram1185_run0.bind (run row17503Orientation.signs 2 0x91a451a4)) = box17503_6_gram1185_run8 := by decide +kernel

private theorem box17503_6_gram1185_run : box17503_6_gram1181_right.bind (run row17503Orientation.signs 10 0x91a451a454a1a251a94191a484a191a851a884a5) = box17503_6_gram1185_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x91a451a454a1a251a94191a484a191a851a884a5 box17503_6_gram1185_run0_eq (box17503_6_gram1185_run8_eq)

private def box17503_6_gram1185_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1185_run8 0 0 1 8 (160261277774816) false).map Grid.toRows)
private def box17503_6_gram1185_left : Option (Grid 11) := box17503_6_gram1185_leftRows.map Grid.ofRows
private theorem box17503_6_gram1185_left_eq : splitChild? row17503Orientation.signs box17503_6_gram1185_run8 0 0 1 8 (160261277774816) false = box17503_6_gram1185_left := by decide +kernel

private def box17503_6_gram1185_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1185_run8 0 0 1 8 (160261277774816) true).map Grid.toRows)
private def box17503_6_gram1185_right : Option (Grid 11) := box17503_6_gram1185_rightRows.map Grid.ofRows
private theorem box17503_6_gram1185_right_eq : splitChild? row17503Orientation.signs box17503_6_gram1185_run8 0 0 1 8 (160261277774816) true = box17503_6_gram1185_right := by decide +kernel

private def box17503_6_gram1186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1185_left.bind (run row17503Orientation.signs 8 0x312032a921988295a285928591a482a095a893a8a285a9439543438182a093a853a8a94384a1a38193814381a0818031))).map Grid.toRows)
private def box17503_6_gram1186_run0 : Option (Grid 11) := box17503_6_gram1186_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1186_run0_eq : (box17503_6_gram1185_left.bind (run row17503Orientation.signs 8 0x312032a921988295a285928591a482a095a893a8a285a9439543438182a093a853a8a94384a1a38193814381a0818031)) = box17503_6_gram1186_run0 := by decide +kernel

private def box17503_6_gram1186_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1186_run0.bind (run row17503Orientation.signs 8 0x312032a921988295a285928591a482a095a893a8a285a9439543438182a093a8))).map Grid.toRows)
private def box17503_6_gram1186_run8 : Option (Grid 11) := box17503_6_gram1186_run8Rows.map Grid.ofRows
private theorem box17503_6_gram1186_run8_eq : (box17503_6_gram1186_run0.bind (run row17503Orientation.signs 8 0x312032a921988295a285928591a482a095a893a8a285a9439543438182a093a8)) = box17503_6_gram1186_run8 := by decide +kernel

private def box17503_6_gram1186_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1186_run8.bind (run row17503Orientation.signs 8 0x312032a921988295a285928591a482a0))).map Grid.toRows)
private def box17503_6_gram1186_run16 : Option (Grid 11) := box17503_6_gram1186_run16Rows.map Grid.ofRows
private theorem box17503_6_gram1186_run16_eq : (box17503_6_gram1186_run8.bind (run row17503Orientation.signs 8 0x312032a921988295a285928591a482a0)) = box17503_6_gram1186_run16 := by decide +kernel

private theorem box17503_6_gram1186_run : box17503_6_gram1185_left.bind (run row17503Orientation.signs 24 0x312032a921988295a285928591a482a095a893a8a285a9439543438182a093a853a8a94384a1a38193814381a0818031) = box17503_6_gram1186_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x312032a921988295a285928591a482a095a893a8a285a9439543438182a093a853a8a94384a1a38193814381a0818031 box17503_6_gram1186_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x312032a921988295a285928591a482a095a893a8a285a9439543438182a093a8 box17503_6_gram1186_run8_eq (box17503_6_gram1186_run16_eq))

def box17503_6_gram1186 : Tree 11 := .close 24 0x312032a921988295a285928591a482a095a893a8a285a9439543438182a093a853a8a94384a1a38193814381a0818031
private theorem box17503_6_gram1186_checked : box17503_6_gram1186.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1185_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram1186_run (by decide +kernel)

private def box17503_6_gram1187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1185_right.bind (run row17503Orientation.signs 8 0xa983a94393a2a39292a14381a941a3218490a28091809130213032a8a0988295a293a94390439052a2519031321095a893a891a451a492a3a943954354a14381a25182a0215093a853a851a850a8a94384a150a140a1a38193814381a0818031))).map Grid.toRows)
private def box17503_6_gram1187_run0 : Option (Grid 11) := box17503_6_gram1187_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1187_run0_eq : (box17503_6_gram1185_right.bind (run row17503Orientation.signs 8 0xa983a94393a2a39292a14381a941a3218490a28091809130213032a8a0988295a293a94390439052a2519031321095a893a891a451a492a3a943954354a14381a25182a0215093a853a851a850a8a94384a150a140a1a38193814381a0818031)) = box17503_6_gram1187_run0 := by decide +kernel

private def box17503_6_gram1187_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1187_run0.bind (run row17503Orientation.signs 8 0xa983a94393a2a39292a14381a941a3218490a28091809130213032a8a0988295a293a94390439052a2519031321095a893a891a451a492a3a943954354a14381a25182a0215093a853a851a850a8a943))).map Grid.toRows)
private def box17503_6_gram1187_run8 : Option (Grid 11) := box17503_6_gram1187_run8Rows.map Grid.ofRows
private theorem box17503_6_gram1187_run8_eq : (box17503_6_gram1187_run0.bind (run row17503Orientation.signs 8 0xa983a94393a2a39292a14381a941a3218490a28091809130213032a8a0988295a293a94390439052a2519031321095a893a891a451a492a3a943954354a14381a25182a0215093a853a851a850a8a943)) = box17503_6_gram1187_run8 := by decide +kernel

private def box17503_6_gram1187_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1187_run8.bind (run row17503Orientation.signs 8 0xa983a94393a2a39292a14381a941a3218490a28091809130213032a8a0988295a293a94390439052a2519031321095a893a891a451a492a3a943954354a14381))).map Grid.toRows)
private def box17503_6_gram1187_run16 : Option (Grid 11) := box17503_6_gram1187_run16Rows.map Grid.ofRows
private theorem box17503_6_gram1187_run16_eq : (box17503_6_gram1187_run8.bind (run row17503Orientation.signs 8 0xa983a94393a2a39292a14381a941a3218490a28091809130213032a8a0988295a293a94390439052a2519031321095a893a891a451a492a3a943954354a14381)) = box17503_6_gram1187_run16 := by decide +kernel

private def box17503_6_gram1187_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1187_run16.bind (run row17503Orientation.signs 8 0xa983a94393a2a39292a14381a941a3218490a28091809130213032a8a0988295a293a94390439052a2519031321095a8))).map Grid.toRows)
private def box17503_6_gram1187_run24 : Option (Grid 11) := box17503_6_gram1187_run24Rows.map Grid.ofRows
private theorem box17503_6_gram1187_run24_eq : (box17503_6_gram1187_run16.bind (run row17503Orientation.signs 8 0xa983a94393a2a39292a14381a941a3218490a28091809130213032a8a0988295a293a94390439052a2519031321095a8)) = box17503_6_gram1187_run24 := by decide +kernel

private def box17503_6_gram1187_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1187_run24.bind (run row17503Orientation.signs 8 0xa983a94393a2a39292a14381a941a3218490a28091809130213032a8a0988295))).map Grid.toRows)
private def box17503_6_gram1187_run32 : Option (Grid 11) := box17503_6_gram1187_run32Rows.map Grid.ofRows
private theorem box17503_6_gram1187_run32_eq : (box17503_6_gram1187_run24.bind (run row17503Orientation.signs 8 0xa983a94393a2a39292a14381a941a3218490a28091809130213032a8a0988295)) = box17503_6_gram1187_run32 := by decide +kernel

private def box17503_6_gram1187_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1187_run32.bind (run row17503Orientation.signs 8 0xa983a94393a2a39292a14381a941a321))).map Grid.toRows)
private def box17503_6_gram1187_run40 : Option (Grid 11) := box17503_6_gram1187_run40Rows.map Grid.ofRows
private theorem box17503_6_gram1187_run40_eq : (box17503_6_gram1187_run32.bind (run row17503Orientation.signs 8 0xa983a94393a2a39292a14381a941a321)) = box17503_6_gram1187_run40 := by decide +kernel

private theorem box17503_6_gram1187_run : box17503_6_gram1185_right.bind (run row17503Orientation.signs 48 0xa983a94393a2a39292a14381a941a3218490a28091809130213032a8a0988295a293a94390439052a2519031321095a893a891a451a492a3a943954354a14381a25182a0215093a853a851a850a8a94384a150a140a1a38193814381a0818031) = box17503_6_gram1187_run40 :=
  run_from_eq row17503Orientation.signs 8 40 0xa983a94393a2a39292a14381a941a3218490a28091809130213032a8a0988295a293a94390439052a2519031321095a893a891a451a492a3a943954354a14381a25182a0215093a853a851a850a8a94384a150a140a1a38193814381a0818031 box17503_6_gram1187_run0_eq (run_from_eq row17503Orientation.signs 8 32 0xa983a94393a2a39292a14381a941a3218490a28091809130213032a8a0988295a293a94390439052a2519031321095a893a891a451a492a3a943954354a14381a25182a0215093a853a851a850a8a943 box17503_6_gram1187_run8_eq (run_from_eq row17503Orientation.signs 8 24 0xa983a94393a2a39292a14381a941a3218490a28091809130213032a8a0988295a293a94390439052a2519031321095a893a891a451a492a3a943954354a14381 box17503_6_gram1187_run16_eq (run_from_eq row17503Orientation.signs 8 16 0xa983a94393a2a39292a14381a941a3218490a28091809130213032a8a0988295a293a94390439052a2519031321095a8 box17503_6_gram1187_run24_eq (run_from_eq row17503Orientation.signs 8 8 0xa983a94393a2a39292a14381a941a3218490a28091809130213032a8a0988295 box17503_6_gram1187_run32_eq (box17503_6_gram1187_run40_eq)))))

def box17503_6_gram1187 : Tree 11 := .close 48 0xa983a94393a2a39292a14381a941a3218490a28091809130213032a8a0988295a293a94390439052a2519031321095a893a891a451a492a3a943954354a14381a25182a0215093a853a851a850a8a94384a150a140a1a38193814381a0818031
private theorem box17503_6_gram1187_checked : box17503_6_gram1187.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1185_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram1187_run (by decide +kernel)

def box17503_6_gram1185 : Tree 11 := .split 10 0x91a451a454a1a251a94191a484a191a851a884a5 1 8 (160261277774816) box17503_6_gram1186 box17503_6_gram1187
private theorem box17503_6_gram1185_checked : box17503_6_gram1185.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1181_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram1185_run box17503_6_gram1185_left_eq box17503_6_gram1185_right_eq box17503_6_gram1186_checked box17503_6_gram1187_checked

def box17503_6_gram1181 : Tree 11 := .split 5 0x54a151a454a151a451a8 8 10 (-57309910024797) box17503_6_gram1182 box17503_6_gram1185
private theorem box17503_6_gram1181_checked : box17503_6_gram1181.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1173_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram1181_run box17503_6_gram1181_left_eq box17503_6_gram1181_right_eq box17503_6_gram1182_checked box17503_6_gram1185_checked

def box17503_6_gram1173 : Tree 11 := .split 0 0x0 1 10 (159067640473903) box17503_6_gram1174 box17503_6_gram1181
private theorem box17503_6_gram1173_checked : box17503_6_gram1173.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1172_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram1173_run box17503_6_gram1173_left_eq box17503_6_gram1173_right_eq box17503_6_gram1174_checked box17503_6_gram1181_checked

private def box17503_6_gram1188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1172_right.bind (run row17503Orientation.signs 7 0x51a491a4938191a851a884318031))).map Grid.toRows)
private def box17503_6_gram1188_run0 : Option (Grid 11) := box17503_6_gram1188_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1188_run0_eq : (box17503_6_gram1172_right.bind (run row17503Orientation.signs 7 0x51a491a4938191a851a884318031)) = box17503_6_gram1188_run0 := by decide +kernel

private theorem box17503_6_gram1188_run : box17503_6_gram1172_right.bind (run row17503Orientation.signs 7 0x51a491a4938191a851a884318031) = box17503_6_gram1188_run0 :=
  box17503_6_gram1188_run0_eq

private def box17503_6_gram1188_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1188_run0 0 0 1 10 (159067640473903) false).map Grid.toRows)
private def box17503_6_gram1188_left : Option (Grid 11) := box17503_6_gram1188_leftRows.map Grid.ofRows
private theorem box17503_6_gram1188_left_eq : splitChild? row17503Orientation.signs box17503_6_gram1188_run0 0 0 1 10 (159067640473903) false = box17503_6_gram1188_left := by decide +kernel

private def box17503_6_gram1188_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1188_run0 0 0 1 10 (159067640473903) true).map Grid.toRows)
private def box17503_6_gram1188_right : Option (Grid 11) := box17503_6_gram1188_rightRows.map Grid.ofRows
private theorem box17503_6_gram1188_right_eq : splitChild? row17503Orientation.signs box17503_6_gram1188_run0 0 0 1 10 (159067640473903) true = box17503_6_gram1188_right := by decide +kernel

private def box17503_6_gram1189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1188_left.bind (run row17503Orientation.signs 8 0xa94191a451a454a14381a94184a1a371))).map Grid.toRows)
private def box17503_6_gram1189_run0 : Option (Grid 11) := box17503_6_gram1189_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1189_run0_eq : (box17503_6_gram1188_left.bind (run row17503Orientation.signs 8 0xa94191a451a454a14381a94184a1a371)) = box17503_6_gram1189_run0 := by decide +kernel

private theorem box17503_6_gram1189_run : box17503_6_gram1188_left.bind (run row17503Orientation.signs 8 0xa94191a451a454a14381a94184a1a371) = box17503_6_gram1189_run0 :=
  box17503_6_gram1189_run0_eq

private def box17503_6_gram1189_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1189_run0 0 0 8 10 (-57309910024797) false).map Grid.toRows)
private def box17503_6_gram1189_left : Option (Grid 11) := box17503_6_gram1189_leftRows.map Grid.ofRows
private theorem box17503_6_gram1189_left_eq : splitChild? row17503Orientation.signs box17503_6_gram1189_run0 0 0 8 10 (-57309910024797) false = box17503_6_gram1189_left := by decide +kernel

private def box17503_6_gram1189_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1189_run0 0 0 8 10 (-57309910024797) true).map Grid.toRows)
private def box17503_6_gram1189_right : Option (Grid 11) := box17503_6_gram1189_rightRows.map Grid.ofRows
private theorem box17503_6_gram1189_right_eq : splitChild? row17503Orientation.signs box17503_6_gram1189_run0 0 0 8 10 (-57309910024797) true = box17503_6_gram1189_right := by decide +kernel

private def box17503_6_gram1190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1189_left.bind (run row17503Orientation.signs 8 0x31909130931093a891a4905292a1a391a251a9419031215095a893a85098a28591a451a4905254a192a1a391a941903195a8829591a492a1a251a941215095a891a8a98591a451a4954354a14351a94193a853a891a851a850a850a1a081))).map Grid.toRows)
private def box17503_6_gram1190_run0 : Option (Grid 11) := box17503_6_gram1190_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1190_run0_eq : (box17503_6_gram1189_left.bind (run row17503Orientation.signs 8 0x31909130931093a891a4905292a1a391a251a9419031215095a893a85098a28591a451a4905254a192a1a391a941903195a8829591a492a1a251a941215095a891a8a98591a451a4954354a14351a94193a853a891a851a850a850a1a081)) = box17503_6_gram1190_run0 := by decide +kernel

private def box17503_6_gram1190_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1190_run0.bind (run row17503Orientation.signs 8 0x31909130931093a891a4905292a1a391a251a9419031215095a893a85098a28591a451a4905254a192a1a391a941903195a8829591a492a1a251a941215095a891a8a98591a451a4954354a14351))).map Grid.toRows)
private def box17503_6_gram1190_run8 : Option (Grid 11) := box17503_6_gram1190_run8Rows.map Grid.ofRows
private theorem box17503_6_gram1190_run8_eq : (box17503_6_gram1190_run0.bind (run row17503Orientation.signs 8 0x31909130931093a891a4905292a1a391a251a9419031215095a893a85098a28591a451a4905254a192a1a391a941903195a8829591a492a1a251a941215095a891a8a98591a451a4954354a14351)) = box17503_6_gram1190_run8 := by decide +kernel

private def box17503_6_gram1190_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1190_run8.bind (run row17503Orientation.signs 8 0x31909130931093a891a4905292a1a391a251a9419031215095a893a85098a28591a451a4905254a192a1a391a941903195a8829591a492a1a251a9412150))).map Grid.toRows)
private def box17503_6_gram1190_run16 : Option (Grid 11) := box17503_6_gram1190_run16Rows.map Grid.ofRows
private theorem box17503_6_gram1190_run16_eq : (box17503_6_gram1190_run8.bind (run row17503Orientation.signs 8 0x31909130931093a891a4905292a1a391a251a9419031215095a893a85098a28591a451a4905254a192a1a391a941903195a8829591a492a1a251a9412150)) = box17503_6_gram1190_run16 := by decide +kernel

private def box17503_6_gram1190_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1190_run16.bind (run row17503Orientation.signs 8 0x31909130931093a891a4905292a1a391a251a9419031215095a893a85098a28591a451a4905254a192a1a391a941))).map Grid.toRows)
private def box17503_6_gram1190_run24 : Option (Grid 11) := box17503_6_gram1190_run24Rows.map Grid.ofRows
private theorem box17503_6_gram1190_run24_eq : (box17503_6_gram1190_run16.bind (run row17503Orientation.signs 8 0x31909130931093a891a4905292a1a391a251a9419031215095a893a85098a28591a451a4905254a192a1a391a941)) = box17503_6_gram1190_run24 := by decide +kernel

private def box17503_6_gram1190_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1190_run24.bind (run row17503Orientation.signs 8 0x31909130931093a891a4905292a1a391a251a9419031215095a893a85098))).map Grid.toRows)
private def box17503_6_gram1190_run32 : Option (Grid 11) := box17503_6_gram1190_run32Rows.map Grid.ofRows
private theorem box17503_6_gram1190_run32_eq : (box17503_6_gram1190_run24.bind (run row17503Orientation.signs 8 0x31909130931093a891a4905292a1a391a251a9419031215095a893a85098)) = box17503_6_gram1190_run32 := by decide +kernel

private def box17503_6_gram1190_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1190_run32.bind (run row17503Orientation.signs 7 0x31909130931093a891a4905292a1))).map Grid.toRows)
private def box17503_6_gram1190_run40 : Option (Grid 11) := box17503_6_gram1190_run40Rows.map Grid.ofRows
private theorem box17503_6_gram1190_run40_eq : (box17503_6_gram1190_run32.bind (run row17503Orientation.signs 7 0x31909130931093a891a4905292a1)) = box17503_6_gram1190_run40 := by decide +kernel

private theorem box17503_6_gram1190_run : box17503_6_gram1189_left.bind (run row17503Orientation.signs 47 0x31909130931093a891a4905292a1a391a251a9419031215095a893a85098a28591a451a4905254a192a1a391a941903195a8829591a492a1a251a941215095a891a8a98591a451a4954354a14351a94193a853a891a851a850a850a1a081) = box17503_6_gram1190_run40 :=
  run_from_eq row17503Orientation.signs 8 39 0x31909130931093a891a4905292a1a391a251a9419031215095a893a85098a28591a451a4905254a192a1a391a941903195a8829591a492a1a251a941215095a891a8a98591a451a4954354a14351a94193a853a891a851a850a850a1a081 box17503_6_gram1190_run0_eq (run_from_eq row17503Orientation.signs 8 31 0x31909130931093a891a4905292a1a391a251a9419031215095a893a85098a28591a451a4905254a192a1a391a941903195a8829591a492a1a251a941215095a891a8a98591a451a4954354a14351 box17503_6_gram1190_run8_eq (run_from_eq row17503Orientation.signs 8 23 0x31909130931093a891a4905292a1a391a251a9419031215095a893a85098a28591a451a4905254a192a1a391a941903195a8829591a492a1a251a9412150 box17503_6_gram1190_run16_eq (run_from_eq row17503Orientation.signs 8 15 0x31909130931093a891a4905292a1a391a251a9419031215095a893a85098a28591a451a4905254a192a1a391a941 box17503_6_gram1190_run24_eq (run_from_eq row17503Orientation.signs 8 7 0x31909130931093a891a4905292a1a391a251a9419031215095a893a85098 box17503_6_gram1190_run32_eq (box17503_6_gram1190_run40_eq)))))

def box17503_6_gram1190 : Tree 11 := .close 47 0x31909130931093a891a4905292a1a391a251a9419031215095a893a85098a28591a451a4905254a192a1a391a941903195a8829591a492a1a251a941215095a891a8a98591a451a4954354a14351a94193a853a891a851a850a850a1a081
private theorem box17503_6_gram1190_checked : box17503_6_gram1190.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1189_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram1190_run (by decide +kernel)

private def box17503_6_gram1191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1189_right.bind (run row17503Orientation.signs 8 0x51a454a193a884a582a551a4954354a1a251a94193a853a891a851a8))).map Grid.toRows)
private def box17503_6_gram1191_run0 : Option (Grid 11) := box17503_6_gram1191_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1191_run0_eq : (box17503_6_gram1189_right.bind (run row17503Orientation.signs 8 0x51a454a193a884a582a551a4954354a1a251a94193a853a891a851a8)) = box17503_6_gram1191_run0 := by decide +kernel

private def box17503_6_gram1191_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1191_run0.bind (run row17503Orientation.signs 6 0x51a454a193a884a582a551a4))).map Grid.toRows)
private def box17503_6_gram1191_run8 : Option (Grid 11) := box17503_6_gram1191_run8Rows.map Grid.ofRows
private theorem box17503_6_gram1191_run8_eq : (box17503_6_gram1191_run0.bind (run row17503Orientation.signs 6 0x51a454a193a884a582a551a4)) = box17503_6_gram1191_run8 := by decide +kernel

private theorem box17503_6_gram1191_run : box17503_6_gram1189_right.bind (run row17503Orientation.signs 14 0x51a454a193a884a582a551a4954354a1a251a94193a853a891a851a8) = box17503_6_gram1191_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x51a454a193a884a582a551a4954354a1a251a94193a853a891a851a8 box17503_6_gram1191_run0_eq (box17503_6_gram1191_run8_eq)

private def box17503_6_gram1191_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1191_run8 0 0 1 8 (184904952186484) false).map Grid.toRows)
private def box17503_6_gram1191_left : Option (Grid 11) := box17503_6_gram1191_leftRows.map Grid.ofRows
private theorem box17503_6_gram1191_left_eq : splitChild? row17503Orientation.signs box17503_6_gram1191_run8 0 0 1 8 (184904952186484) false = box17503_6_gram1191_left := by decide +kernel

private def box17503_6_gram1191_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1191_run8 0 0 1 8 (184904952186484) true).map Grid.toRows)
private def box17503_6_gram1191_right : Option (Grid 11) := box17503_6_gram1191_rightRows.map Grid.ofRows
private theorem box17503_6_gram1191_right_eq : splitChild? row17503Orientation.signs box17503_6_gram1191_run8 0 0 1 8 (184904952186484) true = box17503_6_gram1191_right := by decide +kernel

private def box17503_6_gram1192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1191_left.bind (run row17503Orientation.signs 8 0xa932a2919251a921a280918092302130321082a932a995a893a892a890a8a285a251a941918091302130321032a8829590439052903195a893a892a882a58295928591a4a9434381a251215095a893a851a850a8a943504384a140a1a3814381a0818031))).map Grid.toRows)
private def box17503_6_gram1192_run0 : Option (Grid 11) := box17503_6_gram1192_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1192_run0_eq : (box17503_6_gram1191_left.bind (run row17503Orientation.signs 8 0xa932a2919251a921a280918092302130321082a932a995a893a892a890a8a285a251a941918091302130321032a8829590439052903195a893a892a882a58295928591a4a9434381a251215095a893a851a850a8a943504384a140a1a3814381a0818031)) = box17503_6_gram1192_run0 := by decide +kernel

private def box17503_6_gram1192_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1192_run0.bind (run row17503Orientation.signs 8 0xa932a2919251a921a280918092302130321082a932a995a893a892a890a8a285a251a941918091302130321032a8829590439052903195a893a892a882a58295928591a4a9434381a251215095a893a851a850a8))).map Grid.toRows)
private def box17503_6_gram1192_run8 : Option (Grid 11) := box17503_6_gram1192_run8Rows.map Grid.ofRows
private theorem box17503_6_gram1192_run8_eq : (box17503_6_gram1192_run0.bind (run row17503Orientation.signs 8 0xa932a2919251a921a280918092302130321082a932a995a893a892a890a8a285a251a941918091302130321032a8829590439052903195a893a892a882a58295928591a4a9434381a251215095a893a851a850a8)) = box17503_6_gram1192_run8 := by decide +kernel

private def box17503_6_gram1192_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1192_run8.bind (run row17503Orientation.signs 8 0xa932a2919251a921a280918092302130321082a932a995a893a892a890a8a285a251a941918091302130321032a8829590439052903195a893a892a882a58295928591a4))).map Grid.toRows)
private def box17503_6_gram1192_run16 : Option (Grid 11) := box17503_6_gram1192_run16Rows.map Grid.ofRows
private theorem box17503_6_gram1192_run16_eq : (box17503_6_gram1192_run8.bind (run row17503Orientation.signs 8 0xa932a2919251a921a280918092302130321082a932a995a893a892a890a8a285a251a941918091302130321032a8829590439052903195a893a892a882a58295928591a4)) = box17503_6_gram1192_run16 := by decide +kernel

private def box17503_6_gram1192_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1192_run16.bind (run row17503Orientation.signs 8 0xa932a2919251a921a280918092302130321082a932a995a893a892a890a8a285a251a941918091302130321032a8829590439052))).map Grid.toRows)
private def box17503_6_gram1192_run24 : Option (Grid 11) := box17503_6_gram1192_run24Rows.map Grid.ofRows
private theorem box17503_6_gram1192_run24_eq : (box17503_6_gram1192_run16.bind (run row17503Orientation.signs 8 0xa932a2919251a921a280918092302130321082a932a995a893a892a890a8a285a251a941918091302130321032a8829590439052)) = box17503_6_gram1192_run24 := by decide +kernel

private def box17503_6_gram1192_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1192_run24.bind (run row17503Orientation.signs 8 0xa932a2919251a921a280918092302130321082a932a995a893a892a890a8a285a251a941))).map Grid.toRows)
private def box17503_6_gram1192_run32 : Option (Grid 11) := box17503_6_gram1192_run32Rows.map Grid.ofRows
private theorem box17503_6_gram1192_run32_eq : (box17503_6_gram1192_run24.bind (run row17503Orientation.signs 8 0xa932a2919251a921a280918092302130321082a932a995a893a892a890a8a285a251a941)) = box17503_6_gram1192_run32 := by decide +kernel

private def box17503_6_gram1192_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1192_run32.bind (run row17503Orientation.signs 8 0xa932a2919251a921a280918092302130321082a9))).map Grid.toRows)
private def box17503_6_gram1192_run40 : Option (Grid 11) := box17503_6_gram1192_run40Rows.map Grid.ofRows
private theorem box17503_6_gram1192_run40_eq : (box17503_6_gram1192_run32.bind (run row17503Orientation.signs 8 0xa932a2919251a921a280918092302130321082a9)) = box17503_6_gram1192_run40 := by decide +kernel

private def box17503_6_gram1192_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1192_run40.bind (run row17503Orientation.signs 2 0xa932a291))).map Grid.toRows)
private def box17503_6_gram1192_run48 : Option (Grid 11) := box17503_6_gram1192_run48Rows.map Grid.ofRows
private theorem box17503_6_gram1192_run48_eq : (box17503_6_gram1192_run40.bind (run row17503Orientation.signs 2 0xa932a291)) = box17503_6_gram1192_run48 := by decide +kernel

private theorem box17503_6_gram1192_run : box17503_6_gram1191_left.bind (run row17503Orientation.signs 50 0xa932a2919251a921a280918092302130321082a932a995a893a892a890a8a285a251a941918091302130321032a8829590439052903195a893a892a882a58295928591a4a9434381a251215095a893a851a850a8a943504384a140a1a3814381a0818031) = box17503_6_gram1192_run48 :=
  run_from_eq row17503Orientation.signs 8 42 0xa932a2919251a921a280918092302130321082a932a995a893a892a890a8a285a251a941918091302130321032a8829590439052903195a893a892a882a58295928591a4a9434381a251215095a893a851a850a8a943504384a140a1a3814381a0818031 box17503_6_gram1192_run0_eq (run_from_eq row17503Orientation.signs 8 34 0xa932a2919251a921a280918092302130321082a932a995a893a892a890a8a285a251a941918091302130321032a8829590439052903195a893a892a882a58295928591a4a9434381a251215095a893a851a850a8 box17503_6_gram1192_run8_eq (run_from_eq row17503Orientation.signs 8 26 0xa932a2919251a921a280918092302130321082a932a995a893a892a890a8a285a251a941918091302130321032a8829590439052903195a893a892a882a58295928591a4 box17503_6_gram1192_run16_eq (run_from_eq row17503Orientation.signs 8 18 0xa932a2919251a921a280918092302130321082a932a995a893a892a890a8a285a251a941918091302130321032a8829590439052 box17503_6_gram1192_run24_eq (run_from_eq row17503Orientation.signs 8 10 0xa932a2919251a921a280918092302130321082a932a995a893a892a890a8a285a251a941 box17503_6_gram1192_run32_eq (run_from_eq row17503Orientation.signs 8 2 0xa932a2919251a921a280918092302130321082a9 box17503_6_gram1192_run40_eq (box17503_6_gram1192_run48_eq))))))

def box17503_6_gram1192 : Tree 11 := .close 50 0xa932a2919251a921a280918092302130321082a932a995a893a892a890a8a285a251a941918091302130321032a8829590439052903195a893a892a882a58295928591a4a9434381a251215095a893a851a850a8a943504384a140a1a3814381a0818031
private theorem box17503_6_gram1192_checked : box17503_6_gram1192.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1191_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram1192_run (by decide +kernel)

private def box17503_6_gram1193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1191_right.bind (run row17503Orientation.signs 8 0x3290928032808230321082a921a982a591a4329492a3a293a943905292a14351a25142512130321095a893a832a882a5829551a4a94354a192a14351a2519031215095a893a853a891a851a850a8a943a3814381a081508184318031))).map Grid.toRows)
private def box17503_6_gram1193_run0 : Option (Grid 11) := box17503_6_gram1193_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1193_run0_eq : (box17503_6_gram1191_right.bind (run row17503Orientation.signs 8 0x3290928032808230321082a921a982a591a4329492a3a293a943905292a14351a25142512130321095a893a832a882a5829551a4a94354a192a14351a2519031215095a893a853a891a851a850a8a943a3814381a081508184318031)) = box17503_6_gram1193_run0 := by decide +kernel

private def box17503_6_gram1193_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1193_run0.bind (run row17503Orientation.signs 8 0x3290928032808230321082a921a982a591a4329492a3a293a943905292a14351a25142512130321095a893a832a882a5829551a4a94354a192a14351a2519031215095a893a853a891a851a8))).map Grid.toRows)
private def box17503_6_gram1193_run8 : Option (Grid 11) := box17503_6_gram1193_run8Rows.map Grid.ofRows
private theorem box17503_6_gram1193_run8_eq : (box17503_6_gram1193_run0.bind (run row17503Orientation.signs 8 0x3290928032808230321082a921a982a591a4329492a3a293a943905292a14351a25142512130321095a893a832a882a5829551a4a94354a192a14351a2519031215095a893a853a891a851a8)) = box17503_6_gram1193_run8 := by decide +kernel

private def box17503_6_gram1193_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1193_run8.bind (run row17503Orientation.signs 8 0x3290928032808230321082a921a982a591a4329492a3a293a943905292a14351a25142512130321095a893a832a882a5829551a4a94354a192a14351))).map Grid.toRows)
private def box17503_6_gram1193_run16 : Option (Grid 11) := box17503_6_gram1193_run16Rows.map Grid.ofRows
private theorem box17503_6_gram1193_run16_eq : (box17503_6_gram1193_run8.bind (run row17503Orientation.signs 8 0x3290928032808230321082a921a982a591a4329492a3a293a943905292a14351a25142512130321095a893a832a882a5829551a4a94354a192a14351)) = box17503_6_gram1193_run16 := by decide +kernel

private def box17503_6_gram1193_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1193_run16.bind (run row17503Orientation.signs 8 0x3290928032808230321082a921a982a591a4329492a3a293a943905292a14351a25142512130321095a893a8))).map Grid.toRows)
private def box17503_6_gram1193_run24 : Option (Grid 11) := box17503_6_gram1193_run24Rows.map Grid.ofRows
private theorem box17503_6_gram1193_run24_eq : (box17503_6_gram1193_run16.bind (run row17503Orientation.signs 8 0x3290928032808230321082a921a982a591a4329492a3a293a943905292a14351a25142512130321095a893a8)) = box17503_6_gram1193_run24 := by decide +kernel

private def box17503_6_gram1193_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1193_run24.bind (run row17503Orientation.signs 8 0x3290928032808230321082a921a982a591a4329492a3a293a9439052))).map Grid.toRows)
private def box17503_6_gram1193_run32 : Option (Grid 11) := box17503_6_gram1193_run32Rows.map Grid.ofRows
private theorem box17503_6_gram1193_run32_eq : (box17503_6_gram1193_run24.bind (run row17503Orientation.signs 8 0x3290928032808230321082a921a982a591a4329492a3a293a9439052)) = box17503_6_gram1193_run32 := by decide +kernel

private def box17503_6_gram1193_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1193_run32.bind (run row17503Orientation.signs 6 0x3290928032808230321082a9))).map Grid.toRows)
private def box17503_6_gram1193_run40 : Option (Grid 11) := box17503_6_gram1193_run40Rows.map Grid.ofRows
private theorem box17503_6_gram1193_run40_eq : (box17503_6_gram1193_run32.bind (run row17503Orientation.signs 6 0x3290928032808230321082a9)) = box17503_6_gram1193_run40 := by decide +kernel

private theorem box17503_6_gram1193_run : box17503_6_gram1191_right.bind (run row17503Orientation.signs 46 0x3290928032808230321082a921a982a591a4329492a3a293a943905292a14351a25142512130321095a893a832a882a5829551a4a94354a192a14351a2519031215095a893a853a891a851a850a8a943a3814381a081508184318031) = box17503_6_gram1193_run40 :=
  run_from_eq row17503Orientation.signs 8 38 0x3290928032808230321082a921a982a591a4329492a3a293a943905292a14351a25142512130321095a893a832a882a5829551a4a94354a192a14351a2519031215095a893a853a891a851a850a8a943a3814381a081508184318031 box17503_6_gram1193_run0_eq (run_from_eq row17503Orientation.signs 8 30 0x3290928032808230321082a921a982a591a4329492a3a293a943905292a14351a25142512130321095a893a832a882a5829551a4a94354a192a14351a2519031215095a893a853a891a851a8 box17503_6_gram1193_run8_eq (run_from_eq row17503Orientation.signs 8 22 0x3290928032808230321082a921a982a591a4329492a3a293a943905292a14351a25142512130321095a893a832a882a5829551a4a94354a192a14351 box17503_6_gram1193_run16_eq (run_from_eq row17503Orientation.signs 8 14 0x3290928032808230321082a921a982a591a4329492a3a293a943905292a14351a25142512130321095a893a8 box17503_6_gram1193_run24_eq (run_from_eq row17503Orientation.signs 8 6 0x3290928032808230321082a921a982a591a4329492a3a293a9439052 box17503_6_gram1193_run32_eq (box17503_6_gram1193_run40_eq)))))

def box17503_6_gram1193 : Tree 11 := .close 46 0x3290928032808230321082a921a982a591a4329492a3a293a943905292a14351a25142512130321095a893a832a882a5829551a4a94354a192a14351a2519031215095a893a853a891a851a850a8a943a3814381a081508184318031
private theorem box17503_6_gram1193_checked : box17503_6_gram1193.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1191_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram1193_run (by decide +kernel)

def box17503_6_gram1191 : Tree 11 := .split 14 0x51a454a193a884a582a551a4954354a1a251a94193a853a891a851a8 1 8 (184904952186484) box17503_6_gram1192 box17503_6_gram1193
private theorem box17503_6_gram1191_checked : box17503_6_gram1191.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1189_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram1191_run box17503_6_gram1191_left_eq box17503_6_gram1191_right_eq box17503_6_gram1192_checked box17503_6_gram1193_checked

def box17503_6_gram1189 : Tree 11 := .split 8 0xa94191a451a454a14381a94184a1a371 8 10 (-57309910024797) box17503_6_gram1190 box17503_6_gram1191
private theorem box17503_6_gram1189_checked : box17503_6_gram1189.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1188_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram1189_run box17503_6_gram1189_left_eq box17503_6_gram1189_right_eq box17503_6_gram1190_checked box17503_6_gram1191_checked

private def box17503_6_gram1194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1188_right.bind (run row17503Orientation.signs 8 0xa94195a891a451a454a1519851a4954354a150a14381a941a31093a853a891a851a891a451a484a154a140a1a081a371a941a031))).map Grid.toRows)
private def box17503_6_gram1194_run0 : Option (Grid 11) := box17503_6_gram1194_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1194_run0_eq : (box17503_6_gram1188_right.bind (run row17503Orientation.signs 8 0xa94195a891a451a454a1519851a4954354a150a14381a941a31093a853a891a851a891a451a484a154a140a1a081a371a941a031)) = box17503_6_gram1194_run0 := by decide +kernel

private def box17503_6_gram1194_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1194_run0.bind (run row17503Orientation.signs 8 0xa94195a891a451a454a1519851a4954354a150a14381a941a31093a853a891a851a891a4))).map Grid.toRows)
private def box17503_6_gram1194_run8 : Option (Grid 11) := box17503_6_gram1194_run8Rows.map Grid.ofRows
private theorem box17503_6_gram1194_run8_eq : (box17503_6_gram1194_run0.bind (run row17503Orientation.signs 8 0xa94195a891a451a454a1519851a4954354a150a14381a941a31093a853a891a851a891a4)) = box17503_6_gram1194_run8 := by decide +kernel

private def box17503_6_gram1194_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1194_run8.bind (run row17503Orientation.signs 8 0xa94195a891a451a454a1519851a4954354a150a1))).map Grid.toRows)
private def box17503_6_gram1194_run16 : Option (Grid 11) := box17503_6_gram1194_run16Rows.map Grid.ofRows
private theorem box17503_6_gram1194_run16_eq : (box17503_6_gram1194_run8.bind (run row17503Orientation.signs 8 0xa94195a891a451a454a1519851a4954354a150a1)) = box17503_6_gram1194_run16 := by decide +kernel

private def box17503_6_gram1194_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1194_run16.bind (run row17503Orientation.signs 2 0xa94195a8))).map Grid.toRows)
private def box17503_6_gram1194_run24 : Option (Grid 11) := box17503_6_gram1194_run24Rows.map Grid.ofRows
private theorem box17503_6_gram1194_run24_eq : (box17503_6_gram1194_run16.bind (run row17503Orientation.signs 2 0xa94195a8)) = box17503_6_gram1194_run24 := by decide +kernel

private theorem box17503_6_gram1194_run : box17503_6_gram1188_right.bind (run row17503Orientation.signs 26 0xa94195a891a451a454a1519851a4954354a150a14381a941a31093a853a891a851a891a451a484a154a140a1a081a371a941a031) = box17503_6_gram1194_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0xa94195a891a451a454a1519851a4954354a150a14381a941a31093a853a891a851a891a451a484a154a140a1a081a371a941a031 box17503_6_gram1194_run0_eq (run_from_eq row17503Orientation.signs 8 10 0xa94195a891a451a454a1519851a4954354a150a14381a941a31093a853a891a851a891a4 box17503_6_gram1194_run8_eq (run_from_eq row17503Orientation.signs 8 2 0xa94195a891a451a454a1519851a4954354a150a1 box17503_6_gram1194_run16_eq (box17503_6_gram1194_run24_eq)))

private def box17503_6_gram1194_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1194_run24 0 0 8 10 (-57309910024797) false).map Grid.toRows)
private def box17503_6_gram1194_left : Option (Grid 11) := box17503_6_gram1194_leftRows.map Grid.ofRows
private theorem box17503_6_gram1194_left_eq : splitChild? row17503Orientation.signs box17503_6_gram1194_run24 0 0 8 10 (-57309910024797) false = box17503_6_gram1194_left := by decide +kernel

private def box17503_6_gram1194_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1194_run24 0 0 8 10 (-57309910024797) true).map Grid.toRows)
private def box17503_6_gram1194_right : Option (Grid 11) := box17503_6_gram1194_rightRows.map Grid.ofRows
private theorem box17503_6_gram1194_right_eq : splitChild? row17503Orientation.signs box17503_6_gram1194_run24 0 0 8 10 (-57309910024797) true = box17503_6_gram1194_right := by decide +kernel

private def box17503_6_gram1195_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1194_left.bind (run row17503Orientation.signs 8 0xa941a921a280213032a993a8829591a492a3a293a251a9412150a31095a893a891a851a850a8a985a081))).map Grid.toRows)
private def box17503_6_gram1195_run0 : Option (Grid 11) := box17503_6_gram1195_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1195_run0_eq : (box17503_6_gram1194_left.bind (run row17503Orientation.signs 8 0xa941a921a280213032a993a8829591a492a3a293a251a9412150a31095a893a891a851a850a8a985a081)) = box17503_6_gram1195_run0 := by decide +kernel

private def box17503_6_gram1195_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1195_run0.bind (run row17503Orientation.signs 8 0xa941a921a280213032a993a8829591a492a3a293a251a9412150))).map Grid.toRows)
private def box17503_6_gram1195_run8 : Option (Grid 11) := box17503_6_gram1195_run8Rows.map Grid.ofRows
private theorem box17503_6_gram1195_run8_eq : (box17503_6_gram1195_run0.bind (run row17503Orientation.signs 8 0xa941a921a280213032a993a8829591a492a3a293a251a9412150)) = box17503_6_gram1195_run8 := by decide +kernel

private def box17503_6_gram1195_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1195_run8.bind (run row17503Orientation.signs 5 0xa941a921a280213032a9))).map Grid.toRows)
private def box17503_6_gram1195_run16 : Option (Grid 11) := box17503_6_gram1195_run16Rows.map Grid.ofRows
private theorem box17503_6_gram1195_run16_eq : (box17503_6_gram1195_run8.bind (run row17503Orientation.signs 5 0xa941a921a280213032a9)) = box17503_6_gram1195_run16 := by decide +kernel

private theorem box17503_6_gram1195_run : box17503_6_gram1194_left.bind (run row17503Orientation.signs 21 0xa941a921a280213032a993a8829591a492a3a293a251a9412150a31095a893a891a851a850a8a985a081) = box17503_6_gram1195_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0xa941a921a280213032a993a8829591a492a3a293a251a9412150a31095a893a891a851a850a8a985a081 box17503_6_gram1195_run0_eq (run_from_eq row17503Orientation.signs 8 5 0xa941a921a280213032a993a8829591a492a3a293a251a9412150 box17503_6_gram1195_run8_eq (box17503_6_gram1195_run16_eq))

def box17503_6_gram1195 : Tree 11 := .close 21 0xa941a921a280213032a993a8829591a492a3a293a251a9412150a31095a893a891a851a850a8a985a081
private theorem box17503_6_gram1195_checked : box17503_6_gram1195.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1194_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram1195_run (by decide +kernel)

private def box17503_6_gram1196_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1194_right.bind (run row17503Orientation.signs 8 0x42a3a293429393a2a39292a14381a2514251a941a321849091302130321032a884a582a58295a28551a4905254a192a1a2512130321095a893a832a882a5829591a451a492a354a1a251a9419031215095a893a891a851a850a8))).map Grid.toRows)
private def box17503_6_gram1196_run0 : Option (Grid 11) := box17503_6_gram1196_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1196_run0_eq : (box17503_6_gram1194_right.bind (run row17503Orientation.signs 8 0x42a3a293429393a2a39292a14381a2514251a941a321849091302130321032a884a582a58295a28551a4905254a192a1a2512130321095a893a832a882a5829591a451a492a354a1a251a9419031215095a893a891a851a850a8)) = box17503_6_gram1196_run0 := by decide +kernel

private def box17503_6_gram1196_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1196_run0.bind (run row17503Orientation.signs 8 0x42a3a293429393a2a39292a14381a2514251a941a321849091302130321032a884a582a58295a28551a4905254a192a1a2512130321095a893a832a882a5829591a451a492a354a1a251))).map Grid.toRows)
private def box17503_6_gram1196_run8 : Option (Grid 11) := box17503_6_gram1196_run8Rows.map Grid.ofRows
private theorem box17503_6_gram1196_run8_eq : (box17503_6_gram1196_run0.bind (run row17503Orientation.signs 8 0x42a3a293429393a2a39292a14381a2514251a941a321849091302130321032a884a582a58295a28551a4905254a192a1a2512130321095a893a832a882a5829591a451a492a354a1a251)) = box17503_6_gram1196_run8 := by decide +kernel

private def box17503_6_gram1196_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1196_run8.bind (run row17503Orientation.signs 8 0x42a3a293429393a2a39292a14381a2514251a941a321849091302130321032a884a582a58295a28551a4905254a192a1a2512130321095a893a8))).map Grid.toRows)
private def box17503_6_gram1196_run16 : Option (Grid 11) := box17503_6_gram1196_run16Rows.map Grid.ofRows
private theorem box17503_6_gram1196_run16_eq : (box17503_6_gram1196_run8.bind (run row17503Orientation.signs 8 0x42a3a293429393a2a39292a14381a2514251a941a321849091302130321032a884a582a58295a28551a4905254a192a1a2512130321095a893a8)) = box17503_6_gram1196_run16 := by decide +kernel

private def box17503_6_gram1196_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1196_run16.bind (run row17503Orientation.signs 8 0x42a3a293429393a2a39292a14381a2514251a941a321849091302130321032a884a582a58295a28551a4))).map Grid.toRows)
private def box17503_6_gram1196_run24 : Option (Grid 11) := box17503_6_gram1196_run24Rows.map Grid.ofRows
private theorem box17503_6_gram1196_run24_eq : (box17503_6_gram1196_run16.bind (run row17503Orientation.signs 8 0x42a3a293429393a2a39292a14381a2514251a941a321849091302130321032a884a582a58295a28551a4)) = box17503_6_gram1196_run24 := by decide +kernel

private def box17503_6_gram1196_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1196_run24.bind (run row17503Orientation.signs 8 0x42a3a293429393a2a39292a14381a2514251a941a32184909130))).map Grid.toRows)
private def box17503_6_gram1196_run32 : Option (Grid 11) := box17503_6_gram1196_run32Rows.map Grid.ofRows
private theorem box17503_6_gram1196_run32_eq : (box17503_6_gram1196_run24.bind (run row17503Orientation.signs 8 0x42a3a293429393a2a39292a14381a2514251a941a32184909130)) = box17503_6_gram1196_run32 := by decide +kernel

private def box17503_6_gram1196_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1196_run32.bind (run row17503Orientation.signs 5 0x42a3a293429393a2a392))).map Grid.toRows)
private def box17503_6_gram1196_run40 : Option (Grid 11) := box17503_6_gram1196_run40Rows.map Grid.ofRows
private theorem box17503_6_gram1196_run40_eq : (box17503_6_gram1196_run32.bind (run row17503Orientation.signs 5 0x42a3a293429393a2a392)) = box17503_6_gram1196_run40 := by decide +kernel

private theorem box17503_6_gram1196_run : box17503_6_gram1194_right.bind (run row17503Orientation.signs 45 0x42a3a293429393a2a39292a14381a2514251a941a321849091302130321032a884a582a58295a28551a4905254a192a1a2512130321095a893a832a882a5829591a451a492a354a1a251a9419031215095a893a891a851a850a8) = box17503_6_gram1196_run40 :=
  run_from_eq row17503Orientation.signs 8 37 0x42a3a293429393a2a39292a14381a2514251a941a321849091302130321032a884a582a58295a28551a4905254a192a1a2512130321095a893a832a882a5829591a451a492a354a1a251a9419031215095a893a891a851a850a8 box17503_6_gram1196_run0_eq (run_from_eq row17503Orientation.signs 8 29 0x42a3a293429393a2a39292a14381a2514251a941a321849091302130321032a884a582a58295a28551a4905254a192a1a2512130321095a893a832a882a5829591a451a492a354a1a251 box17503_6_gram1196_run8_eq (run_from_eq row17503Orientation.signs 8 21 0x42a3a293429393a2a39292a14381a2514251a941a321849091302130321032a884a582a58295a28551a4905254a192a1a2512130321095a893a8 box17503_6_gram1196_run16_eq (run_from_eq row17503Orientation.signs 8 13 0x42a3a293429393a2a39292a14381a2514251a941a321849091302130321032a884a582a58295a28551a4 box17503_6_gram1196_run24_eq (run_from_eq row17503Orientation.signs 8 5 0x42a3a293429393a2a39292a14381a2514251a941a32184909130 box17503_6_gram1196_run32_eq (box17503_6_gram1196_run40_eq)))))

def box17503_6_gram1196 : Tree 11 := .close 45 0x42a3a293429393a2a39292a14381a2514251a941a321849091302130321032a884a582a58295a28551a4905254a192a1a2512130321095a893a832a882a5829591a451a492a354a1a251a9419031215095a893a891a851a850a8
private theorem box17503_6_gram1196_checked : box17503_6_gram1196.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1194_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram1196_run (by decide +kernel)

def box17503_6_gram1194 : Tree 11 := .split 26 0xa94195a891a451a454a1519851a4954354a150a14381a941a31093a853a891a851a891a451a484a154a140a1a081a371a941a031 8 10 (-57309910024797) box17503_6_gram1195 box17503_6_gram1196
private theorem box17503_6_gram1194_checked : box17503_6_gram1194.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1188_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram1194_run box17503_6_gram1194_left_eq box17503_6_gram1194_right_eq box17503_6_gram1195_checked box17503_6_gram1196_checked

def box17503_6_gram1188 : Tree 11 := .split 7 0x51a491a4938191a851a884318031 1 10 (159067640473903) box17503_6_gram1189 box17503_6_gram1194
private theorem box17503_6_gram1188_checked : box17503_6_gram1188.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1172_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram1188_run box17503_6_gram1188_left_eq box17503_6_gram1188_right_eq box17503_6_gram1189_checked box17503_6_gram1194_checked

def box17503_6_gram1172 : Tree 11 := .split 0 0x0 1 8 (172583114980650) box17503_6_gram1173 box17503_6_gram1188
theorem box17503_6_gram1172_checked : box17503_6_gram1172.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1158_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram1172_run box17503_6_gram1172_left_eq box17503_6_gram1172_right_eq box17503_6_gram1173_checked box17503_6_gram1188_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
