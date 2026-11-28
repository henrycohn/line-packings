module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box00.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box00.Bounds

/-! # Gram checks for row 36653 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box36653_0_gram161_run : box36653_0_gram97_right.bind (run row36653Orientation.signs 0 0x0) = box36653_0_gram97_right :=
  run_from_zero row36653Orientation.signs 0 box36653_0_gram97_right

private def box36653_0_gram161_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram97_right 0 0 0 5 (142622073275567) false).map Grid.toRows)
private def box36653_0_gram161_left : Option (Grid 11) := box36653_0_gram161_leftRows.map Grid.ofRows
private theorem box36653_0_gram161_left_eq : splitChild? row36653Orientation.signs box36653_0_gram97_right 0 0 0 5 (142622073275567) false = box36653_0_gram161_left := by decide +kernel

private def box36653_0_gram161_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram97_right 0 0 0 5 (142622073275567) true).map Grid.toRows)
private def box36653_0_gram161_right : Option (Grid 11) := box36653_0_gram161_rightRows.map Grid.ofRows
private theorem box36653_0_gram161_right_eq : splitChild? row36653Orientation.signs box36653_0_gram97_right 0 0 0 5 (142622073275567) true = box36653_0_gram161_right := by decide +kernel

private def box36653_0_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram161_left.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_0_gram162_run0 : Option (Grid 11) := box36653_0_gram162_run0Rows.map Grid.ofRows
private theorem box36653_0_gram162_run0_eq : (box36653_0_gram161_left.bind (run row36653Orientation.signs 1 0x2150)) = box36653_0_gram162_run0 := by decide +kernel

private theorem box36653_0_gram162_run : box36653_0_gram161_left.bind (run row36653Orientation.signs 1 0x2150) = box36653_0_gram162_run0 :=
  box36653_0_gram162_run0_eq

private def box36653_0_gram162_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram162_run0 0 0 5 8 (-38571021834008) false).map Grid.toRows)
private def box36653_0_gram162_left : Option (Grid 11) := box36653_0_gram162_leftRows.map Grid.ofRows
private theorem box36653_0_gram162_left_eq : splitChild? row36653Orientation.signs box36653_0_gram162_run0 0 0 5 8 (-38571021834008) false = box36653_0_gram162_left := by decide +kernel

private def box36653_0_gram162_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram162_run0 0 0 5 8 (-38571021834008) true).map Grid.toRows)
private def box36653_0_gram162_right : Option (Grid 11) := box36653_0_gram162_rightRows.map Grid.ofRows
private theorem box36653_0_gram162_right_eq : splitChild? row36653Orientation.signs box36653_0_gram162_run0 0 0 5 8 (-38571021834008) true = box36653_0_gram162_right := by decide +kernel

private theorem box36653_0_gram163_run : box36653_0_gram162_left.bind (run row36653Orientation.signs 0 0x0) = box36653_0_gram162_left :=
  run_from_zero row36653Orientation.signs 0 box36653_0_gram162_left

private def box36653_0_gram163_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram162_left 0 0 0 8 (38571021834007) false).map Grid.toRows)
private def box36653_0_gram163_left : Option (Grid 11) := box36653_0_gram163_leftRows.map Grid.ofRows
private theorem box36653_0_gram163_left_eq : splitChild? row36653Orientation.signs box36653_0_gram162_left 0 0 0 8 (38571021834007) false = box36653_0_gram163_left := by decide +kernel

private def box36653_0_gram163_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram162_left 0 0 0 8 (38571021834007) true).map Grid.toRows)
private def box36653_0_gram163_right : Option (Grid 11) := box36653_0_gram163_rightRows.map Grid.ofRows
private theorem box36653_0_gram163_right_eq : splitChild? row36653Orientation.signs box36653_0_gram162_left 0 0 0 8 (38571021834007) true = box36653_0_gram163_right := by decide +kernel

private def box36653_0_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram163_left.bind (run row36653Orientation.signs 8 0x542054104286408660844051648054806420428660844251405164a05480a6854051548065206085a05260324051548065203210a2856085a08365824081318082508150))).map Grid.toRows)
private def box36653_0_gram164_run0 : Option (Grid 11) := box36653_0_gram164_run0Rows.map Grid.ofRows
private theorem box36653_0_gram164_run0_eq : (box36653_0_gram163_left.bind (run row36653Orientation.signs 8 0x542054104286408660844051648054806420428660844251405164a05480a6854051548065206085a05260324051548065203210a2856085a08365824081318082508150)) = box36653_0_gram164_run0 := by decide +kernel

private def box36653_0_gram164_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram164_run0.bind (run row36653Orientation.signs 8 0x542054104286408660844051648054806420428660844251405164a05480a6854051548065206085a05260324051548065203210))).map Grid.toRows)
private def box36653_0_gram164_run8 : Option (Grid 11) := box36653_0_gram164_run8Rows.map Grid.ofRows
private theorem box36653_0_gram164_run8_eq : (box36653_0_gram164_run0.bind (run row36653Orientation.signs 8 0x542054104286408660844051648054806420428660844251405164a05480a6854051548065206085a05260324051548065203210)) = box36653_0_gram164_run8 := by decide +kernel

private def box36653_0_gram164_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram164_run8.bind (run row36653Orientation.signs 8 0x542054104286408660844051648054806420428660844251405164a05480a68540515480))).map Grid.toRows)
private def box36653_0_gram164_run16 : Option (Grid 11) := box36653_0_gram164_run16Rows.map Grid.ofRows
private theorem box36653_0_gram164_run16_eq : (box36653_0_gram164_run8.bind (run row36653Orientation.signs 8 0x542054104286408660844051648054806420428660844251405164a05480a68540515480)) = box36653_0_gram164_run16 := by decide +kernel

private def box36653_0_gram164_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram164_run16.bind (run row36653Orientation.signs 8 0x5420541042864086608440516480548064204286))).map Grid.toRows)
private def box36653_0_gram164_run24 : Option (Grid 11) := box36653_0_gram164_run24Rows.map Grid.ofRows
private theorem box36653_0_gram164_run24_eq : (box36653_0_gram164_run16.bind (run row36653Orientation.signs 8 0x5420541042864086608440516480548064204286)) = box36653_0_gram164_run24 := by decide +kernel

private def box36653_0_gram164_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram164_run24.bind (run row36653Orientation.signs 2 0x54205410))).map Grid.toRows)
private def box36653_0_gram164_run32 : Option (Grid 11) := box36653_0_gram164_run32Rows.map Grid.ofRows
private theorem box36653_0_gram164_run32_eq : (box36653_0_gram164_run24.bind (run row36653Orientation.signs 2 0x54205410)) = box36653_0_gram164_run32 := by decide +kernel

private theorem box36653_0_gram164_run : box36653_0_gram163_left.bind (run row36653Orientation.signs 34 0x542054104286408660844051648054806420428660844251405164a05480a6854051548065206085a05260324051548065203210a2856085a08365824081318082508150) = box36653_0_gram164_run32 :=
  run_from_eq row36653Orientation.signs 8 26 0x542054104286408660844051648054806420428660844251405164a05480a6854051548065206085a05260324051548065203210a2856085a08365824081318082508150 box36653_0_gram164_run0_eq (run_from_eq row36653Orientation.signs 8 18 0x542054104286408660844051648054806420428660844251405164a05480a6854051548065206085a05260324051548065203210 box36653_0_gram164_run8_eq (run_from_eq row36653Orientation.signs 8 10 0x542054104286408660844051648054806420428660844251405164a05480a68540515480 box36653_0_gram164_run16_eq (run_from_eq row36653Orientation.signs 8 2 0x5420541042864086608440516480548064204286 box36653_0_gram164_run24_eq (box36653_0_gram164_run32_eq))))

def box36653_0_gram164 : Tree 11 := .close 34 0x542054104286408660844051648054806420428660844251405164a05480a6854051548065206085a05260324051548065203210a2856085a08365824081318082508150
private theorem box36653_0_gram164_checked : box36653_0_gram164.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram163_left = true :=
  Tree.checkToFrom_close_eq box36653_0_gram164_run (by decide +kernel)

private def box36653_0_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram163_right.bind (run row36653Orientation.signs 1 0xa083))).map Grid.toRows)
private def box36653_0_gram165_run0 : Option (Grid 11) := box36653_0_gram165_run0Rows.map Grid.ofRows
private theorem box36653_0_gram165_run0_eq : (box36653_0_gram163_right.bind (run row36653Orientation.signs 1 0xa083)) = box36653_0_gram165_run0 := by decide +kernel

private theorem box36653_0_gram165_run : box36653_0_gram163_right.bind (run row36653Orientation.signs 1 0xa083) = box36653_0_gram165_run0 :=
  box36653_0_gram165_run0_eq

private def box36653_0_gram165_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram165_run0 0 0 0 5 (116609310415177) false).map Grid.toRows)
private def box36653_0_gram165_left : Option (Grid 11) := box36653_0_gram165_leftRows.map Grid.ofRows
private theorem box36653_0_gram165_left_eq : splitChild? row36653Orientation.signs box36653_0_gram165_run0 0 0 0 5 (116609310415177) false = box36653_0_gram165_left := by decide +kernel

private def box36653_0_gram165_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram165_run0 0 0 0 5 (116609310415177) true).map Grid.toRows)
private def box36653_0_gram165_right : Option (Grid 11) := box36653_0_gram165_rightRows.map Grid.ofRows
private theorem box36653_0_gram165_right_eq : splitChild? row36653Orientation.signs box36653_0_gram165_run0 0 0 0 5 (116609310415177) true = box36653_0_gram165_right := by decide +kernel

private def box36653_0_gram166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram165_left.bind (run row36653Orientation.signs 8 0x80a5a083a3404380a085a05240515480a285405154808250))).map Grid.toRows)
private def box36653_0_gram166_run0 : Option (Grid 11) := box36653_0_gram166_run0Rows.map Grid.ofRows
private theorem box36653_0_gram166_run0_eq : (box36653_0_gram165_left.bind (run row36653Orientation.signs 8 0x80a5a083a3404380a085a05240515480a285405154808250)) = box36653_0_gram166_run0 := by decide +kernel

private def box36653_0_gram166_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram166_run0.bind (run row36653Orientation.signs 4 0x80a5a083a3404380))).map Grid.toRows)
private def box36653_0_gram166_run8 : Option (Grid 11) := box36653_0_gram166_run8Rows.map Grid.ofRows
private theorem box36653_0_gram166_run8_eq : (box36653_0_gram166_run0.bind (run row36653Orientation.signs 4 0x80a5a083a3404380)) = box36653_0_gram166_run8 := by decide +kernel

private theorem box36653_0_gram166_run : box36653_0_gram165_left.bind (run row36653Orientation.signs 12 0x80a5a083a3404380a085a05240515480a285405154808250) = box36653_0_gram166_run8 :=
  run_from_eq row36653Orientation.signs 8 4 0x80a5a083a3404380a085a05240515480a285405154808250 box36653_0_gram166_run0_eq (box36653_0_gram166_run8_eq)

def box36653_0_gram166 : Tree 11 := .close 12 0x80a5a083a3404380a085a05240515480a285405154808250
private theorem box36653_0_gram166_checked : box36653_0_gram166.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram165_left = true :=
  Tree.checkToFrom_close_eq box36653_0_gram166_run (by decide +kernel)

private def box36653_0_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram165_right.bind (run row36653Orientation.signs 8 0x5380853053a880a5a083a340438040515480a052405154805310a2854051318082508150))).map Grid.toRows)
private def box36653_0_gram167_run0 : Option (Grid 11) := box36653_0_gram167_run0Rows.map Grid.ofRows
private theorem box36653_0_gram167_run0_eq : (box36653_0_gram165_right.bind (run row36653Orientation.signs 8 0x5380853053a880a5a083a340438040515480a052405154805310a2854051318082508150)) = box36653_0_gram167_run0 := by decide +kernel

private def box36653_0_gram167_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram167_run0.bind (run row36653Orientation.signs 8 0x5380853053a880a5a083a340438040515480a052))).map Grid.toRows)
private def box36653_0_gram167_run8 : Option (Grid 11) := box36653_0_gram167_run8Rows.map Grid.ofRows
private theorem box36653_0_gram167_run8_eq : (box36653_0_gram167_run0.bind (run row36653Orientation.signs 8 0x5380853053a880a5a083a340438040515480a052)) = box36653_0_gram167_run8 := by decide +kernel

private def box36653_0_gram167_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram167_run8.bind (run row36653Orientation.signs 2 0x53808530))).map Grid.toRows)
private def box36653_0_gram167_run16 : Option (Grid 11) := box36653_0_gram167_run16Rows.map Grid.ofRows
private theorem box36653_0_gram167_run16_eq : (box36653_0_gram167_run8.bind (run row36653Orientation.signs 2 0x53808530)) = box36653_0_gram167_run16 := by decide +kernel

private theorem box36653_0_gram167_run : box36653_0_gram165_right.bind (run row36653Orientation.signs 18 0x5380853053a880a5a083a340438040515480a052405154805310a2854051318082508150) = box36653_0_gram167_run16 :=
  run_from_eq row36653Orientation.signs 8 10 0x5380853053a880a5a083a340438040515480a052405154805310a2854051318082508150 box36653_0_gram167_run0_eq (run_from_eq row36653Orientation.signs 8 2 0x5380853053a880a5a083a340438040515480a052 box36653_0_gram167_run8_eq (box36653_0_gram167_run16_eq))

def box36653_0_gram167 : Tree 11 := .close 18 0x5380853053a880a5a083a340438040515480a052405154805310a2854051318082508150
private theorem box36653_0_gram167_checked : box36653_0_gram167.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram165_right = true :=
  Tree.checkToFrom_close_eq box36653_0_gram167_run (by decide +kernel)

def box36653_0_gram165 : Tree 11 := .split 1 0xa083 0 5 (116609310415177) box36653_0_gram166 box36653_0_gram167
private theorem box36653_0_gram165_checked : box36653_0_gram165.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram163_right = true :=
  Tree.checkToFrom_split_eq box36653_0_gram165_run box36653_0_gram165_left_eq box36653_0_gram165_right_eq box36653_0_gram166_checked box36653_0_gram167_checked

def box36653_0_gram163 : Tree 11 := .split 0 0x0 0 8 (38571021834007) box36653_0_gram164 box36653_0_gram165
private theorem box36653_0_gram163_checked : box36653_0_gram163.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram162_left = true :=
  Tree.checkToFrom_split_eq box36653_0_gram163_run box36653_0_gram163_left_eq box36653_0_gram163_right_eq box36653_0_gram164_checked box36653_0_gram165_checked

private def box36653_0_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram162_right.bind (run row36653Orientation.signs 8 0x603254a13210a15454a13140a15442514051548040515480405154a8))).map Grid.toRows)
private def box36653_0_gram168_run0 : Option (Grid 11) := box36653_0_gram168_run0Rows.map Grid.ofRows
private theorem box36653_0_gram168_run0_eq : (box36653_0_gram162_right.bind (run row36653Orientation.signs 8 0x603254a13210a15454a13140a15442514051548040515480405154a8)) = box36653_0_gram168_run0 := by decide +kernel

private def box36653_0_gram168_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram168_run0.bind (run row36653Orientation.signs 6 0x603254a13210a15454a13140))).map Grid.toRows)
private def box36653_0_gram168_run8 : Option (Grid 11) := box36653_0_gram168_run8Rows.map Grid.ofRows
private theorem box36653_0_gram168_run8_eq : (box36653_0_gram168_run0.bind (run row36653Orientation.signs 6 0x603254a13210a15454a13140)) = box36653_0_gram168_run8 := by decide +kernel

private theorem box36653_0_gram168_run : box36653_0_gram162_right.bind (run row36653Orientation.signs 14 0x603254a13210a15454a13140a15442514051548040515480405154a8) = box36653_0_gram168_run8 :=
  run_from_eq row36653Orientation.signs 8 6 0x603254a13210a15454a13140a15442514051548040515480405154a8 box36653_0_gram168_run0_eq (box36653_0_gram168_run8_eq)

private def box36653_0_gram168_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram168_run8 0 0 0 8 (38571021834007) false).map Grid.toRows)
private def box36653_0_gram168_left : Option (Grid 11) := box36653_0_gram168_leftRows.map Grid.ofRows
private theorem box36653_0_gram168_left_eq : splitChild? row36653Orientation.signs box36653_0_gram168_run8 0 0 0 8 (38571021834007) false = box36653_0_gram168_left := by decide +kernel

private def box36653_0_gram168_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram168_run8 0 0 0 8 (38571021834007) true).map Grid.toRows)
private def box36653_0_gram168_right : Option (Grid 11) := box36653_0_gram168_rightRows.map Grid.ofRows
private theorem box36653_0_gram168_right_eq : splitChild? row36653Orientation.signs box36653_0_gram168_run8 0 0 0 8 (38571021834007) true = box36653_0_gram168_right := by decide +kernel

private def box36653_0_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram168_left.bind (run row36653Orientation.signs 8 0x40866084605264506540643065204310608565824051548082508540))).map Grid.toRows)
private def box36653_0_gram169_run0 : Option (Grid 11) := box36653_0_gram169_run0Rows.map Grid.ofRows
private theorem box36653_0_gram169_run0_eq : (box36653_0_gram168_left.bind (run row36653Orientation.signs 8 0x40866084605264506540643065204310608565824051548082508540)) = box36653_0_gram169_run0 := by decide +kernel

private def box36653_0_gram169_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram169_run0.bind (run row36653Orientation.signs 6 0x408660846052645065406430))).map Grid.toRows)
private def box36653_0_gram169_run8 : Option (Grid 11) := box36653_0_gram169_run8Rows.map Grid.ofRows
private theorem box36653_0_gram169_run8_eq : (box36653_0_gram169_run0.bind (run row36653Orientation.signs 6 0x408660846052645065406430)) = box36653_0_gram169_run8 := by decide +kernel

private theorem box36653_0_gram169_run : box36653_0_gram168_left.bind (run row36653Orientation.signs 14 0x40866084605264506540643065204310608565824051548082508540) = box36653_0_gram169_run8 :=
  run_from_eq row36653Orientation.signs 8 6 0x40866084605264506540643065204310608565824051548082508540 box36653_0_gram169_run0_eq (box36653_0_gram169_run8_eq)

def box36653_0_gram169 : Tree 11 := .close 14 0x40866084605264506540643065204310608565824051548082508540
private theorem box36653_0_gram169_checked : box36653_0_gram169.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram168_left = true :=
  Tree.checkToFrom_close_eq box36653_0_gram169_run (by decide +kernel)

private def box36653_0_gram170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram168_right.bind (run row36653Orientation.signs 8 0x5042405154204263324042866483438082504250))).map Grid.toRows)
private def box36653_0_gram170_run0 : Option (Grid 11) := box36653_0_gram170_run0Rows.map Grid.ofRows
private theorem box36653_0_gram170_run0_eq : (box36653_0_gram168_right.bind (run row36653Orientation.signs 8 0x5042405154204263324042866483438082504250)) = box36653_0_gram170_run0 := by decide +kernel

private def box36653_0_gram170_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram170_run0.bind (run row36653Orientation.signs 2 0x50424051))).map Grid.toRows)
private def box36653_0_gram170_run8 : Option (Grid 11) := box36653_0_gram170_run8Rows.map Grid.ofRows
private theorem box36653_0_gram170_run8_eq : (box36653_0_gram170_run0.bind (run row36653Orientation.signs 2 0x50424051)) = box36653_0_gram170_run8 := by decide +kernel

private theorem box36653_0_gram170_run : box36653_0_gram168_right.bind (run row36653Orientation.signs 10 0x5042405154204263324042866483438082504250) = box36653_0_gram170_run8 :=
  run_from_eq row36653Orientation.signs 8 2 0x5042405154204263324042866483438082504250 box36653_0_gram170_run0_eq (box36653_0_gram170_run8_eq)

def box36653_0_gram170 : Tree 11 := .close 10 0x5042405154204263324042866483438082504250
private theorem box36653_0_gram170_checked : box36653_0_gram170.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram168_right = true :=
  Tree.checkToFrom_close_eq box36653_0_gram170_run (by decide +kernel)

def box36653_0_gram168 : Tree 11 := .split 14 0x603254a13210a15454a13140a15442514051548040515480405154a8 0 8 (38571021834007) box36653_0_gram169 box36653_0_gram170
private theorem box36653_0_gram168_checked : box36653_0_gram168.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram162_right = true :=
  Tree.checkToFrom_split_eq box36653_0_gram168_run box36653_0_gram168_left_eq box36653_0_gram168_right_eq box36653_0_gram169_checked box36653_0_gram170_checked

def box36653_0_gram162 : Tree 11 := .split 1 0x2150 5 8 (-38571021834008) box36653_0_gram163 box36653_0_gram168
private theorem box36653_0_gram162_checked : box36653_0_gram162.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram161_left = true :=
  Tree.checkToFrom_split_eq box36653_0_gram162_run box36653_0_gram162_left_eq box36653_0_gram162_right_eq box36653_0_gram163_checked box36653_0_gram168_checked

private def box36653_0_gram171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram161_right.bind (run row36653Orientation.signs 2 0x40512150))).map Grid.toRows)
private def box36653_0_gram171_run0 : Option (Grid 11) := box36653_0_gram171_run0Rows.map Grid.ofRows
private theorem box36653_0_gram171_run0_eq : (box36653_0_gram161_right.bind (run row36653Orientation.signs 2 0x40512150)) = box36653_0_gram171_run0 := by decide +kernel

private theorem box36653_0_gram171_run : box36653_0_gram161_right.bind (run row36653Orientation.signs 2 0x40512150) = box36653_0_gram171_run0 :=
  box36653_0_gram171_run0_eq

private def box36653_0_gram171_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram171_run0 0 0 5 8 (-38571021834008) false).map Grid.toRows)
private def box36653_0_gram171_left : Option (Grid 11) := box36653_0_gram171_leftRows.map Grid.ofRows
private theorem box36653_0_gram171_left_eq : splitChild? row36653Orientation.signs box36653_0_gram171_run0 0 0 5 8 (-38571021834008) false = box36653_0_gram171_left := by decide +kernel

private def box36653_0_gram171_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram171_run0 0 0 5 8 (-38571021834008) true).map Grid.toRows)
private def box36653_0_gram171_right : Option (Grid 11) := box36653_0_gram171_rightRows.map Grid.ofRows
private theorem box36653_0_gram171_right_eq : splitChild? row36653Orientation.signs box36653_0_gram171_run0 0 0 5 8 (-38571021834008) true = box36653_0_gram171_right := by decide +kernel

private theorem box36653_0_gram172_run : box36653_0_gram171_left.bind (run row36653Orientation.signs 0 0x0) = box36653_0_gram171_left :=
  run_from_zero row36653Orientation.signs 0 box36653_0_gram171_left

private def box36653_0_gram172_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram171_left 0 0 0 8 (38571021834007) false).map Grid.toRows)
private def box36653_0_gram172_left : Option (Grid 11) := box36653_0_gram172_leftRows.map Grid.ofRows
private theorem box36653_0_gram172_left_eq : splitChild? row36653Orientation.signs box36653_0_gram171_left 0 0 0 8 (38571021834007) false = box36653_0_gram172_left := by decide +kernel

private def box36653_0_gram172_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram171_left 0 0 0 8 (38571021834007) true).map Grid.toRows)
private def box36653_0_gram172_right : Option (Grid 11) := box36653_0_gram172_rightRows.map Grid.ofRows
private theorem box36653_0_gram172_right_eq : splitChild? row36653Orientation.signs box36653_0_gram171_left 0 0 0 8 (38571021834007) true = box36653_0_gram172_right := by decide +kernel

private def box36653_0_gram173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram172_left.bind (run row36653Orientation.signs 6 0x6052a285a083608365828250))).map Grid.toRows)
private def box36653_0_gram173_run0 : Option (Grid 11) := box36653_0_gram173_run0Rows.map Grid.ofRows
private theorem box36653_0_gram173_run0_eq : (box36653_0_gram172_left.bind (run row36653Orientation.signs 6 0x6052a285a083608365828250)) = box36653_0_gram173_run0 := by decide +kernel

private theorem box36653_0_gram173_run : box36653_0_gram172_left.bind (run row36653Orientation.signs 6 0x6052a285a083608365828250) = box36653_0_gram173_run0 :=
  box36653_0_gram173_run0_eq

private def box36653_0_gram173_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram173_run0 0 0 0 5 (168634836135957) false).map Grid.toRows)
private def box36653_0_gram173_left : Option (Grid 11) := box36653_0_gram173_leftRows.map Grid.ofRows
private theorem box36653_0_gram173_left_eq : splitChild? row36653Orientation.signs box36653_0_gram173_run0 0 0 0 5 (168634836135957) false = box36653_0_gram173_left := by decide +kernel

private def box36653_0_gram173_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram173_run0 0 0 0 5 (168634836135957) true).map Grid.toRows)
private def box36653_0_gram173_right : Option (Grid 11) := box36653_0_gram173_rightRows.map Grid.ofRows
private theorem box36653_0_gram173_right_eq : splitChild? row36653Orientation.signs box36653_0_gram173_run0 0 0 0 5 (168634836135957) true = box36653_0_gram173_right := by decide +kernel

private def box36653_0_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram173_left.bind (run row36653Orientation.signs 8 0x806440516480642054204210428660846052405164a05480a685a0856582a05260524051548082506520))).map Grid.toRows)
private def box36653_0_gram174_run0 : Option (Grid 11) := box36653_0_gram174_run0Rows.map Grid.ofRows
private theorem box36653_0_gram174_run0_eq : (box36653_0_gram173_left.bind (run row36653Orientation.signs 8 0x806440516480642054204210428660846052405164a05480a685a0856582a05260524051548082506520)) = box36653_0_gram174_run0 := by decide +kernel

private def box36653_0_gram174_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram174_run0.bind (run row36653Orientation.signs 8 0x806440516480642054204210428660846052405164a05480a685))).map Grid.toRows)
private def box36653_0_gram174_run8 : Option (Grid 11) := box36653_0_gram174_run8Rows.map Grid.ofRows
private theorem box36653_0_gram174_run8_eq : (box36653_0_gram174_run0.bind (run row36653Orientation.signs 8 0x806440516480642054204210428660846052405164a05480a685)) = box36653_0_gram174_run8 := by decide +kernel

private def box36653_0_gram174_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram174_run8.bind (run row36653Orientation.signs 5 0x80644051648064205420))).map Grid.toRows)
private def box36653_0_gram174_run16 : Option (Grid 11) := box36653_0_gram174_run16Rows.map Grid.ofRows
private theorem box36653_0_gram174_run16_eq : (box36653_0_gram174_run8.bind (run row36653Orientation.signs 5 0x80644051648064205420)) = box36653_0_gram174_run16 := by decide +kernel

private theorem box36653_0_gram174_run : box36653_0_gram173_left.bind (run row36653Orientation.signs 21 0x806440516480642054204210428660846052405164a05480a685a0856582a05260524051548082506520) = box36653_0_gram174_run16 :=
  run_from_eq row36653Orientation.signs 8 13 0x806440516480642054204210428660846052405164a05480a685a0856582a05260524051548082506520 box36653_0_gram174_run0_eq (run_from_eq row36653Orientation.signs 8 5 0x806440516480642054204210428660846052405164a05480a685 box36653_0_gram174_run8_eq (box36653_0_gram174_run16_eq))

def box36653_0_gram174 : Tree 11 := .close 21 0x806440516480642054204210428660846052405164a05480a685a0856582a05260524051548082506520
private theorem box36653_0_gram174_checked : box36653_0_gram174.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram173_left = true :=
  Tree.checkToFrom_close_eq box36653_0_gram174_run (by decide +kernel)

private def box36653_0_gram175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram173_right.bind (run row36653Orientation.signs 8 0x652060856520a0526052a285608565828250))).map Grid.toRows)
private def box36653_0_gram175_run0 : Option (Grid 11) := box36653_0_gram175_run0Rows.map Grid.ofRows
private theorem box36653_0_gram175_run0_eq : (box36653_0_gram173_right.bind (run row36653Orientation.signs 8 0x652060856520a0526052a285608565828250)) = box36653_0_gram175_run0 := by decide +kernel

private def box36653_0_gram175_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram175_run0.bind (run row36653Orientation.signs 1 0x6520))).map Grid.toRows)
private def box36653_0_gram175_run8 : Option (Grid 11) := box36653_0_gram175_run8Rows.map Grid.ofRows
private theorem box36653_0_gram175_run8_eq : (box36653_0_gram175_run0.bind (run row36653Orientation.signs 1 0x6520)) = box36653_0_gram175_run8 := by decide +kernel

private theorem box36653_0_gram175_run : box36653_0_gram173_right.bind (run row36653Orientation.signs 9 0x652060856520a0526052a285608565828250) = box36653_0_gram175_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0x652060856520a0526052a285608565828250 box36653_0_gram175_run0_eq (box36653_0_gram175_run8_eq)

private def box36653_0_gram175_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram175_run8 0 0 5 8 (-64583784694398) false).map Grid.toRows)
private def box36653_0_gram175_left : Option (Grid 11) := box36653_0_gram175_leftRows.map Grid.ofRows
private theorem box36653_0_gram175_left_eq : splitChild? row36653Orientation.signs box36653_0_gram175_run8 0 0 5 8 (-64583784694398) false = box36653_0_gram175_left := by decide +kernel

private def box36653_0_gram175_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram175_run8 0 0 5 8 (-64583784694398) true).map Grid.toRows)
private def box36653_0_gram175_right : Option (Grid 11) := box36653_0_gram175_rightRows.map Grid.ofRows
private theorem box36653_0_gram175_right_eq : splitChild? row36653Orientation.signs box36653_0_gram175_run8 0 0 5 8 (-64583784694398) true = box36653_0_gram175_right := by decide +kernel

private def box36653_0_gram176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram175_left.bind (run row36653Orientation.signs 8 0x5420541042104286408660a46052405164a0a68054a640a6a685a085))).map Grid.toRows)
private def box36653_0_gram176_run0 : Option (Grid 11) := box36653_0_gram176_run0Rows.map Grid.ofRows
private theorem box36653_0_gram176_run0_eq : (box36653_0_gram175_left.bind (run row36653Orientation.signs 8 0x5420541042104286408660a46052405164a0a68054a640a6a685a085)) = box36653_0_gram176_run0 := by decide +kernel

private def box36653_0_gram176_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram176_run0.bind (run row36653Orientation.signs 6 0x5420541042104286408660a4))).map Grid.toRows)
private def box36653_0_gram176_run8 : Option (Grid 11) := box36653_0_gram176_run8Rows.map Grid.ofRows
private theorem box36653_0_gram176_run8_eq : (box36653_0_gram176_run0.bind (run row36653Orientation.signs 6 0x5420541042104286408660a4)) = box36653_0_gram176_run8 := by decide +kernel

private theorem box36653_0_gram176_run : box36653_0_gram175_left.bind (run row36653Orientation.signs 14 0x5420541042104286408660a46052405164a0a68054a640a6a685a085) = box36653_0_gram176_run8 :=
  run_from_eq row36653Orientation.signs 8 6 0x5420541042104286408660a46052405164a0a68054a640a6a685a085 box36653_0_gram176_run0_eq (box36653_0_gram176_run8_eq)

def box36653_0_gram176 : Tree 11 := .close 14 0x5420541042104286408660a46052405164a0a68054a640a6a685a085
private theorem box36653_0_gram176_checked : box36653_0_gram176.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram175_left = true :=
  Tree.checkToFrom_close_eq box36653_0_gram176_run (by decide +kernel)

private def box36653_0_gram177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram175_right.bind (run row36653Orientation.signs 8 0x5041548054a640a6a685a08560526580))).map Grid.toRows)
private def box36653_0_gram177_run0 : Option (Grid 11) := box36653_0_gram177_run0Rows.map Grid.ofRows
private theorem box36653_0_gram177_run0_eq : (box36653_0_gram175_right.bind (run row36653Orientation.signs 8 0x5041548054a640a6a685a08560526580)) = box36653_0_gram177_run0 := by decide +kernel

private theorem box36653_0_gram177_run : box36653_0_gram175_right.bind (run row36653Orientation.signs 8 0x5041548054a640a6a685a08560526580) = box36653_0_gram177_run0 :=
  box36653_0_gram177_run0_eq

def box36653_0_gram177 : Tree 11 := .close 8 0x5041548054a640a6a685a08560526580
private theorem box36653_0_gram177_checked : box36653_0_gram177.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram175_right = true :=
  Tree.checkToFrom_close_eq box36653_0_gram177_run (by decide +kernel)

def box36653_0_gram175 : Tree 11 := .split 9 0x652060856520a0526052a285608565828250 5 8 (-64583784694398) box36653_0_gram176 box36653_0_gram177
private theorem box36653_0_gram175_checked : box36653_0_gram175.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram173_right = true :=
  Tree.checkToFrom_split_eq box36653_0_gram175_run box36653_0_gram175_left_eq box36653_0_gram175_right_eq box36653_0_gram176_checked box36653_0_gram177_checked

def box36653_0_gram173 : Tree 11 := .split 6 0x6052a285a083608365828250 0 5 (168634836135957) box36653_0_gram174 box36653_0_gram175
private theorem box36653_0_gram173_checked : box36653_0_gram173.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram172_left = true :=
  Tree.checkToFrom_split_eq box36653_0_gram173_run box36653_0_gram173_left_eq box36653_0_gram173_right_eq box36653_0_gram174_checked box36653_0_gram175_checked

private theorem box36653_0_gram178_run : box36653_0_gram172_right.bind (run row36653Orientation.signs 0 0x0) = box36653_0_gram172_right :=
  run_from_zero row36653Orientation.signs 0 box36653_0_gram172_right

private def box36653_0_gram178_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram172_right 0 0 0 5 (168634836135957) false).map Grid.toRows)
private def box36653_0_gram178_left : Option (Grid 11) := box36653_0_gram178_leftRows.map Grid.ofRows
private theorem box36653_0_gram178_left_eq : splitChild? row36653Orientation.signs box36653_0_gram172_right 0 0 0 5 (168634836135957) false = box36653_0_gram178_left := by decide +kernel

private def box36653_0_gram178_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram172_right 0 0 0 5 (168634836135957) true).map Grid.toRows)
private def box36653_0_gram178_right : Option (Grid 11) := box36653_0_gram178_rightRows.map Grid.ofRows
private theorem box36653_0_gram178_right_eq : splitChild? row36653Orientation.signs box36653_0_gram172_right 0 0 0 5 (168634836135957) true = box36653_0_gram178_right := by decide +kernel

private theorem box36653_0_gram179_run : box36653_0_gram178_left.bind (run row36653Orientation.signs 0 0x0) = box36653_0_gram178_left :=
  run_from_zero row36653Orientation.signs 0 box36653_0_gram178_left

private def box36653_0_gram179_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram178_left 0 0 0 8 (64583784694397) false).map Grid.toRows)
private def box36653_0_gram179_left : Option (Grid 11) := box36653_0_gram179_leftRows.map Grid.ofRows
private theorem box36653_0_gram179_left_eq : splitChild? row36653Orientation.signs box36653_0_gram178_left 0 0 0 8 (64583784694397) false = box36653_0_gram179_left := by decide +kernel

private def box36653_0_gram179_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram178_left 0 0 0 8 (64583784694397) true).map Grid.toRows)
private def box36653_0_gram179_right : Option (Grid 11) := box36653_0_gram179_rightRows.map Grid.ofRows
private theorem box36653_0_gram179_right_eq : splitChild? row36653Orientation.signs box36653_0_gram178_left 0 0 0 8 (64583784694397) true = box36653_0_gram179_right := by decide +kernel

private def box36653_0_gram180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram179_left.bind (run row36653Orientation.signs 8 0x408680a560a4a083605264a0a3406520a0856043a0526052405154804380a685a285a0836582405154808250))).map Grid.toRows)
private def box36653_0_gram180_run0 : Option (Grid 11) := box36653_0_gram180_run0Rows.map Grid.ofRows
private theorem box36653_0_gram180_run0_eq : (box36653_0_gram179_left.bind (run row36653Orientation.signs 8 0x408680a560a4a083605264a0a3406520a0856043a0526052405154804380a685a285a0836582405154808250)) = box36653_0_gram180_run0 := by decide +kernel

private def box36653_0_gram180_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram180_run0.bind (run row36653Orientation.signs 8 0x408680a560a4a083605264a0a3406520a0856043a052605240515480))).map Grid.toRows)
private def box36653_0_gram180_run8 : Option (Grid 11) := box36653_0_gram180_run8Rows.map Grid.ofRows
private theorem box36653_0_gram180_run8_eq : (box36653_0_gram180_run0.bind (run row36653Orientation.signs 8 0x408680a560a4a083605264a0a3406520a0856043a052605240515480)) = box36653_0_gram180_run8 := by decide +kernel

private def box36653_0_gram180_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram180_run8.bind (run row36653Orientation.signs 6 0x408680a560a4a083605264a0))).map Grid.toRows)
private def box36653_0_gram180_run16 : Option (Grid 11) := box36653_0_gram180_run16Rows.map Grid.ofRows
private theorem box36653_0_gram180_run16_eq : (box36653_0_gram180_run8.bind (run row36653Orientation.signs 6 0x408680a560a4a083605264a0)) = box36653_0_gram180_run16 := by decide +kernel

private theorem box36653_0_gram180_run : box36653_0_gram179_left.bind (run row36653Orientation.signs 22 0x408680a560a4a083605264a0a3406520a0856043a0526052405154804380a685a285a0836582405154808250) = box36653_0_gram180_run16 :=
  run_from_eq row36653Orientation.signs 8 14 0x408680a560a4a083605264a0a3406520a0856043a0526052405154804380a685a285a0836582405154808250 box36653_0_gram180_run0_eq (run_from_eq row36653Orientation.signs 8 6 0x408680a560a4a083605264a0a3406520a0856043a052605240515480 box36653_0_gram180_run8_eq (box36653_0_gram180_run16_eq))

def box36653_0_gram180 : Tree 11 := .close 22 0x408680a560a4a083605264a0a3406520a0856043a0526052405154804380a685a285a0836582405154808250
private theorem box36653_0_gram180_checked : box36653_0_gram180.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram179_left = true :=
  Tree.checkToFrom_close_eq box36653_0_gram180_run (by decide +kernel)

private def box36653_0_gram181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram179_right.bind (run row36653Orientation.signs 7 0xa083a0524380a285408182508150))).map Grid.toRows)
private def box36653_0_gram181_run0 : Option (Grid 11) := box36653_0_gram181_run0Rows.map Grid.ofRows
private theorem box36653_0_gram181_run0_eq : (box36653_0_gram179_right.bind (run row36653Orientation.signs 7 0xa083a0524380a285408182508150)) = box36653_0_gram181_run0 := by decide +kernel

private theorem box36653_0_gram181_run : box36653_0_gram179_right.bind (run row36653Orientation.signs 7 0xa083a0524380a285408182508150) = box36653_0_gram181_run0 :=
  box36653_0_gram181_run0_eq

private def box36653_0_gram181_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram181_run0 0 0 5 8 (-64583784694398) false).map Grid.toRows)
private def box36653_0_gram181_left : Option (Grid 11) := box36653_0_gram181_leftRows.map Grid.ofRows
private theorem box36653_0_gram181_left_eq : splitChild? row36653Orientation.signs box36653_0_gram181_run0 0 0 5 8 (-64583784694398) false = box36653_0_gram181_left := by decide +kernel

private def box36653_0_gram181_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram181_run0 0 0 5 8 (-64583784694398) true).map Grid.toRows)
private def box36653_0_gram181_right : Option (Grid 11) := box36653_0_gram181_rightRows.map Grid.ofRows
private theorem box36653_0_gram181_right_eq : splitChild? row36653Orientation.signs box36653_0_gram181_run0 0 0 5 8 (-64583784694398) true = box36653_0_gram181_right := by decide +kernel

private def box36653_0_gram182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram181_left.bind (run row36653Orientation.signs 6 0x80a5a083a340a085a052a285))).map Grid.toRows)
private def box36653_0_gram182_run0 : Option (Grid 11) := box36653_0_gram182_run0Rows.map Grid.ofRows
private theorem box36653_0_gram182_run0_eq : (box36653_0_gram181_left.bind (run row36653Orientation.signs 6 0x80a5a083a340a085a052a285)) = box36653_0_gram182_run0 := by decide +kernel

private theorem box36653_0_gram182_run : box36653_0_gram181_left.bind (run row36653Orientation.signs 6 0x80a5a083a340a085a052a285) = box36653_0_gram182_run0 :=
  box36653_0_gram182_run0_eq

def box36653_0_gram182 : Tree 11 := .close 6 0x80a5a083a340a085a052a285
private theorem box36653_0_gram182_checked : box36653_0_gram182.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram181_left = true :=
  Tree.checkToFrom_close_eq box36653_0_gram182_run (by decide +kernel)

private def box36653_0_gram183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram181_right.bind (run row36653Orientation.signs 8 0x652065a860a850a880a5a085a083a643a0524380a340a28540515480))).map Grid.toRows)
private def box36653_0_gram183_run0 : Option (Grid 11) := box36653_0_gram183_run0Rows.map Grid.ofRows
private theorem box36653_0_gram183_run0_eq : (box36653_0_gram181_right.bind (run row36653Orientation.signs 8 0x652065a860a850a880a5a085a083a643a0524380a340a28540515480)) = box36653_0_gram183_run0 := by decide +kernel

private def box36653_0_gram183_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram183_run0.bind (run row36653Orientation.signs 6 0x652065a860a850a880a5a085))).map Grid.toRows)
private def box36653_0_gram183_run8 : Option (Grid 11) := box36653_0_gram183_run8Rows.map Grid.ofRows
private theorem box36653_0_gram183_run8_eq : (box36653_0_gram183_run0.bind (run row36653Orientation.signs 6 0x652065a860a850a880a5a085)) = box36653_0_gram183_run8 := by decide +kernel

private theorem box36653_0_gram183_run : box36653_0_gram181_right.bind (run row36653Orientation.signs 14 0x652065a860a850a880a5a085a083a643a0524380a340a28540515480) = box36653_0_gram183_run8 :=
  run_from_eq row36653Orientation.signs 8 6 0x652065a860a850a880a5a085a083a643a0524380a340a28540515480 box36653_0_gram183_run0_eq (box36653_0_gram183_run8_eq)

def box36653_0_gram183 : Tree 11 := .close 14 0x652065a860a850a880a5a085a083a643a0524380a340a28540515480
private theorem box36653_0_gram183_checked : box36653_0_gram183.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram181_right = true :=
  Tree.checkToFrom_close_eq box36653_0_gram183_run (by decide +kernel)

def box36653_0_gram181 : Tree 11 := .split 7 0xa083a0524380a285408182508150 5 8 (-64583784694398) box36653_0_gram182 box36653_0_gram183
private theorem box36653_0_gram181_checked : box36653_0_gram181.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram179_right = true :=
  Tree.checkToFrom_split_eq box36653_0_gram181_run box36653_0_gram181_left_eq box36653_0_gram181_right_eq box36653_0_gram182_checked box36653_0_gram183_checked

def box36653_0_gram179 : Tree 11 := .split 0 0x0 0 8 (64583784694397) box36653_0_gram180 box36653_0_gram181
private theorem box36653_0_gram179_checked : box36653_0_gram179.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram178_left = true :=
  Tree.checkToFrom_split_eq box36653_0_gram179_run box36653_0_gram179_left_eq box36653_0_gram179_right_eq box36653_0_gram180_checked box36653_0_gram181_checked

private def box36653_0_gram184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram178_right.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_0_gram184_run0 : Option (Grid 11) := box36653_0_gram184_run0Rows.map Grid.ofRows
private theorem box36653_0_gram184_run0_eq : (box36653_0_gram178_right.bind (run row36653Orientation.signs 1 0x2150)) = box36653_0_gram184_run0 := by decide +kernel

private theorem box36653_0_gram184_run : box36653_0_gram178_right.bind (run row36653Orientation.signs 1 0x2150) = box36653_0_gram184_run0 :=
  box36653_0_gram184_run0_eq

private def box36653_0_gram184_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram184_run0 0 0 0 8 (64583784694397) false).map Grid.toRows)
private def box36653_0_gram184_left : Option (Grid 11) := box36653_0_gram184_leftRows.map Grid.ofRows
private theorem box36653_0_gram184_left_eq : splitChild? row36653Orientation.signs box36653_0_gram184_run0 0 0 0 8 (64583784694397) false = box36653_0_gram184_left := by decide +kernel

private def box36653_0_gram184_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram184_run0 0 0 0 8 (64583784694397) true).map Grid.toRows)
private def box36653_0_gram184_right : Option (Grid 11) := box36653_0_gram184_rightRows.map Grid.ofRows
private theorem box36653_0_gram184_right_eq : splitChild? row36653Orientation.signs box36653_0_gram184_run0 0 0 0 8 (64583784694397) true = box36653_0_gram184_right := by decide +kernel

private def box36653_0_gram185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram184_left.bind (run row36653Orientation.signs 3 0x531031808150))).map Grid.toRows)
private def box36653_0_gram185_run0 : Option (Grid 11) := box36653_0_gram185_run0Rows.map Grid.ofRows
private theorem box36653_0_gram185_run0_eq : (box36653_0_gram184_left.bind (run row36653Orientation.signs 3 0x531031808150)) = box36653_0_gram185_run0 := by decide +kernel

private theorem box36653_0_gram185_run : box36653_0_gram184_left.bind (run row36653Orientation.signs 3 0x531031808150) = box36653_0_gram185_run0 :=
  box36653_0_gram185_run0_eq

private def box36653_0_gram185_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram185_run0 0 0 5 8 (-64583784694398) false).map Grid.toRows)
private def box36653_0_gram185_left : Option (Grid 11) := box36653_0_gram185_leftRows.map Grid.ofRows
private theorem box36653_0_gram185_left_eq : splitChild? row36653Orientation.signs box36653_0_gram185_run0 0 0 5 8 (-64583784694398) false = box36653_0_gram185_left := by decide +kernel

private def box36653_0_gram185_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram185_run0 0 0 5 8 (-64583784694398) true).map Grid.toRows)
private def box36653_0_gram185_right : Option (Grid 11) := box36653_0_gram185_rightRows.map Grid.ofRows
private theorem box36653_0_gram185_right_eq : splitChild? row36653Orientation.signs box36653_0_gram185_run0 0 0 5 8 (-64583784694398) true = box36653_0_gram185_right := by decide +kernel

private def box36653_0_gram186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram185_left.bind (run row36653Orientation.signs 8 0x4321438031808140321043a640a64286218681a561a5a685316561846052a142405164a042a05480652061205410421053a840a6428660a4a083405164a0a085a365a083a052605254a1a386a685a285a185658253808250))).map Grid.toRows)
private def box36653_0_gram186_run0 : Option (Grid 11) := box36653_0_gram186_run0Rows.map Grid.ofRows
private theorem box36653_0_gram186_run0_eq : (box36653_0_gram185_left.bind (run row36653Orientation.signs 8 0x4321438031808140321043a640a64286218681a561a5a685316561846052a142405164a042a05480652061205410421053a840a6428660a4a083405164a0a085a365a083a052605254a1a386a685a285a185658253808250)) = box36653_0_gram186_run0 := by decide +kernel

private def box36653_0_gram186_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram186_run0.bind (run row36653Orientation.signs 8 0x4321438031808140321043a640a64286218681a561a5a685316561846052a142405164a042a05480652061205410421053a840a6428660a4a083405164a0a085a365a083a0526052))).map Grid.toRows)
private def box36653_0_gram186_run8 : Option (Grid 11) := box36653_0_gram186_run8Rows.map Grid.ofRows
private theorem box36653_0_gram186_run8_eq : (box36653_0_gram186_run0.bind (run row36653Orientation.signs 8 0x4321438031808140321043a640a64286218681a561a5a685316561846052a142405164a042a05480652061205410421053a840a6428660a4a083405164a0a085a365a083a0526052)) = box36653_0_gram186_run8 := by decide +kernel

private def box36653_0_gram186_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram186_run8.bind (run row36653Orientation.signs 8 0x4321438031808140321043a640a64286218681a561a5a685316561846052a142405164a042a05480652061205410421053a840a6428660a4))).map Grid.toRows)
private def box36653_0_gram186_run16 : Option (Grid 11) := box36653_0_gram186_run16Rows.map Grid.ofRows
private theorem box36653_0_gram186_run16_eq : (box36653_0_gram186_run8.bind (run row36653Orientation.signs 8 0x4321438031808140321043a640a64286218681a561a5a685316561846052a142405164a042a05480652061205410421053a840a6428660a4)) = box36653_0_gram186_run16 := by decide +kernel

private def box36653_0_gram186_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram186_run16.bind (run row36653Orientation.signs 8 0x4321438031808140321043a640a64286218681a561a5a685316561846052a142405164a042a05480))).map Grid.toRows)
private def box36653_0_gram186_run24 : Option (Grid 11) := box36653_0_gram186_run24Rows.map Grid.ofRows
private theorem box36653_0_gram186_run24_eq : (box36653_0_gram186_run16.bind (run row36653Orientation.signs 8 0x4321438031808140321043a640a64286218681a561a5a685316561846052a142405164a042a05480)) = box36653_0_gram186_run24 := by decide +kernel

private def box36653_0_gram186_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram186_run24.bind (run row36653Orientation.signs 8 0x4321438031808140321043a640a64286218681a561a5a685))).map Grid.toRows)
private def box36653_0_gram186_run32 : Option (Grid 11) := box36653_0_gram186_run32Rows.map Grid.ofRows
private theorem box36653_0_gram186_run32_eq : (box36653_0_gram186_run24.bind (run row36653Orientation.signs 8 0x4321438031808140321043a640a64286218681a561a5a685)) = box36653_0_gram186_run32 := by decide +kernel

private def box36653_0_gram186_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram186_run32.bind (run row36653Orientation.signs 4 0x4321438031808140))).map Grid.toRows)
private def box36653_0_gram186_run40 : Option (Grid 11) := box36653_0_gram186_run40Rows.map Grid.ofRows
private theorem box36653_0_gram186_run40_eq : (box36653_0_gram186_run32.bind (run row36653Orientation.signs 4 0x4321438031808140)) = box36653_0_gram186_run40 := by decide +kernel

private theorem box36653_0_gram186_run : box36653_0_gram185_left.bind (run row36653Orientation.signs 44 0x4321438031808140321043a640a64286218681a561a5a685316561846052a142405164a042a05480652061205410421053a840a6428660a4a083405164a0a085a365a083a052605254a1a386a685a285a185658253808250) = box36653_0_gram186_run40 :=
  run_from_eq row36653Orientation.signs 8 36 0x4321438031808140321043a640a64286218681a561a5a685316561846052a142405164a042a05480652061205410421053a840a6428660a4a083405164a0a085a365a083a052605254a1a386a685a285a185658253808250 box36653_0_gram186_run0_eq (run_from_eq row36653Orientation.signs 8 28 0x4321438031808140321043a640a64286218681a561a5a685316561846052a142405164a042a05480652061205410421053a840a6428660a4a083405164a0a085a365a083a0526052 box36653_0_gram186_run8_eq (run_from_eq row36653Orientation.signs 8 20 0x4321438031808140321043a640a64286218681a561a5a685316561846052a142405164a042a05480652061205410421053a840a6428660a4 box36653_0_gram186_run16_eq (run_from_eq row36653Orientation.signs 8 12 0x4321438031808140321043a640a64286218681a561a5a685316561846052a142405164a042a05480 box36653_0_gram186_run24_eq (run_from_eq row36653Orientation.signs 8 4 0x4321438031808140321043a640a64286218681a561a5a685 box36653_0_gram186_run32_eq (box36653_0_gram186_run40_eq)))))

def box36653_0_gram186 : Tree 11 := .close 44 0x4321438031808140321043a640a64286218681a561a5a685316561846052a142405164a042a05480652061205410421053a840a6428660a4a083405164a0a085a365a083a052605254a1a386a685a285a185658253808250
private theorem box36653_0_gram186_checked : box36653_0_gram186.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram185_left = true :=
  Tree.checkToFrom_close_eq box36653_0_gram186_run (by decide +kernel)

private def box36653_0_gram187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram185_right.bind (run row36653Orientation.signs 8 0x60426051405165205420612042104286618460846453605254a1405154804380a185658240515480538082508150))).map Grid.toRows)
private def box36653_0_gram187_run0 : Option (Grid 11) := box36653_0_gram187_run0Rows.map Grid.ofRows
private theorem box36653_0_gram187_run0_eq : (box36653_0_gram185_right.bind (run row36653Orientation.signs 8 0x60426051405165205420612042104286618460846453605254a1405154804380a185658240515480538082508150)) = box36653_0_gram187_run0 := by decide +kernel

private def box36653_0_gram187_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram187_run0.bind (run row36653Orientation.signs 8 0x60426051405165205420612042104286618460846453605254a140515480))).map Grid.toRows)
private def box36653_0_gram187_run8 : Option (Grid 11) := box36653_0_gram187_run8Rows.map Grid.ofRows
private theorem box36653_0_gram187_run8_eq : (box36653_0_gram187_run0.bind (run row36653Orientation.signs 8 0x60426051405165205420612042104286618460846453605254a140515480)) = box36653_0_gram187_run8 := by decide +kernel

private def box36653_0_gram187_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram187_run8.bind (run row36653Orientation.signs 7 0x6042605140516520542061204210))).map Grid.toRows)
private def box36653_0_gram187_run16 : Option (Grid 11) := box36653_0_gram187_run16Rows.map Grid.ofRows
private theorem box36653_0_gram187_run16_eq : (box36653_0_gram187_run8.bind (run row36653Orientation.signs 7 0x6042605140516520542061204210)) = box36653_0_gram187_run16 := by decide +kernel

private theorem box36653_0_gram187_run : box36653_0_gram185_right.bind (run row36653Orientation.signs 23 0x60426051405165205420612042104286618460846453605254a1405154804380a185658240515480538082508150) = box36653_0_gram187_run16 :=
  run_from_eq row36653Orientation.signs 8 15 0x60426051405165205420612042104286618460846453605254a1405154804380a185658240515480538082508150 box36653_0_gram187_run0_eq (run_from_eq row36653Orientation.signs 8 7 0x60426051405165205420612042104286618460846453605254a140515480 box36653_0_gram187_run8_eq (box36653_0_gram187_run16_eq))

def box36653_0_gram187 : Tree 11 := .close 23 0x60426051405165205420612042104286618460846453605254a1405154804380a185658240515480538082508150
private theorem box36653_0_gram187_checked : box36653_0_gram187.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram185_right = true :=
  Tree.checkToFrom_close_eq box36653_0_gram187_run (by decide +kernel)

def box36653_0_gram185 : Tree 11 := .split 3 0x531031808150 5 8 (-64583784694398) box36653_0_gram186 box36653_0_gram187
private theorem box36653_0_gram185_checked : box36653_0_gram185.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram184_left = true :=
  Tree.checkToFrom_split_eq box36653_0_gram185_run box36653_0_gram185_left_eq box36653_0_gram185_right_eq box36653_0_gram186_checked box36653_0_gram187_checked

private def box36653_0_gram188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram184_right.bind (run row36653Orientation.signs 3 0x531031808150))).map Grid.toRows)
private def box36653_0_gram188_run0 : Option (Grid 11) := box36653_0_gram188_run0Rows.map Grid.ofRows
private theorem box36653_0_gram188_run0_eq : (box36653_0_gram184_right.bind (run row36653Orientation.signs 3 0x531031808150)) = box36653_0_gram188_run0 := by decide +kernel

private theorem box36653_0_gram188_run : box36653_0_gram184_right.bind (run row36653Orientation.signs 3 0x531031808150) = box36653_0_gram188_run0 :=
  box36653_0_gram188_run0_eq

private def box36653_0_gram188_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram188_run0 0 0 5 8 (-64583784694398) false).map Grid.toRows)
private def box36653_0_gram188_left : Option (Grid 11) := box36653_0_gram188_leftRows.map Grid.ofRows
private theorem box36653_0_gram188_left_eq : splitChild? row36653Orientation.signs box36653_0_gram188_run0 0 0 5 8 (-64583784694398) false = box36653_0_gram188_left := by decide +kernel

private def box36653_0_gram188_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram188_run0 0 0 5 8 (-64583784694398) true).map Grid.toRows)
private def box36653_0_gram188_right : Option (Grid 11) := box36653_0_gram188_rightRows.map Grid.ofRows
private theorem box36653_0_gram188_right_eq : splitChild? row36653Orientation.signs box36653_0_gram188_run0 0 0 5 8 (-64583784694398) true = box36653_0_gram188_right := by decide +kernel

private theorem box36653_0_gram189_run : box36653_0_gram188_left.bind (run row36653Orientation.signs 0 0x0) = box36653_0_gram188_left :=
  run_from_zero row36653Orientation.signs 0 box36653_0_gram188_left

private def box36653_0_gram189_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram188_left 0 0 0 5 (181641217566152) false).map Grid.toRows)
private def box36653_0_gram189_left : Option (Grid 11) := box36653_0_gram189_leftRows.map Grid.ofRows
private theorem box36653_0_gram189_left_eq : splitChild? row36653Orientation.signs box36653_0_gram188_left 0 0 0 5 (181641217566152) false = box36653_0_gram189_left := by decide +kernel

private def box36653_0_gram189_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram188_left 0 0 0 5 (181641217566152) true).map Grid.toRows)
private def box36653_0_gram189_right : Option (Grid 11) := box36653_0_gram189_rightRows.map Grid.ofRows
private theorem box36653_0_gram189_right_eq : splitChild? row36653Orientation.signs box36653_0_gram188_left 0 0 0 5 (181641217566152) true = box36653_0_gram189_right := by decide +kernel

private def box36653_0_gram190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram189_left.bind (run row36653Orientation.signs 7 0x853053a8a365a685658253808250))).map Grid.toRows)
private def box36653_0_gram190_run0 : Option (Grid 11) := box36653_0_gram190_run0Rows.map Grid.ofRows
private theorem box36653_0_gram190_run0_eq : (box36653_0_gram189_left.bind (run row36653Orientation.signs 7 0x853053a8a365a685658253808250)) = box36653_0_gram190_run0 := by decide +kernel

private theorem box36653_0_gram190_run : box36653_0_gram189_left.bind (run row36653Orientation.signs 7 0x853053a8a365a685658253808250) = box36653_0_gram190_run0 :=
  box36653_0_gram190_run0_eq

def box36653_0_gram190 : Tree 11 := .close 7 0x853053a8a365a685658253808250
private theorem box36653_0_gram190_checked : box36653_0_gram190.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram189_left = true :=
  Tree.checkToFrom_close_eq box36653_0_gram190_run (by decide +kernel)

private def box36653_0_gram191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram189_right.bind (run row36653Orientation.signs 6 0x4210405154a1a18581502150))).map Grid.toRows)
private def box36653_0_gram191_run0 : Option (Grid 11) := box36653_0_gram191_run0Rows.map Grid.ofRows
private theorem box36653_0_gram191_run0_eq : (box36653_0_gram189_right.bind (run row36653Orientation.signs 6 0x4210405154a1a18581502150)) = box36653_0_gram191_run0 := by decide +kernel

private theorem box36653_0_gram191_run : box36653_0_gram189_right.bind (run row36653Orientation.signs 6 0x4210405154a1a18581502150) = box36653_0_gram191_run0 :=
  box36653_0_gram191_run0_eq

private def box36653_0_gram191_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram191_run0 0 0 0 8 (77590166124592) false).map Grid.toRows)
private def box36653_0_gram191_left : Option (Grid 11) := box36653_0_gram191_leftRows.map Grid.ofRows
private theorem box36653_0_gram191_left_eq : splitChild? row36653Orientation.signs box36653_0_gram191_run0 0 0 0 8 (77590166124592) false = box36653_0_gram191_left := by decide +kernel

private def box36653_0_gram191_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram191_run0 0 0 0 8 (77590166124592) true).map Grid.toRows)
private def box36653_0_gram191_right : Option (Grid 11) := box36653_0_gram191_rightRows.map Grid.ofRows
private theorem box36653_0_gram191_right_eq : splitChild? row36653Orientation.signs box36653_0_gram191_run0 0 0 0 8 (77590166124592) true = box36653_0_gram191_right := by decide +kernel

private def box36653_0_gram192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram191_left.bind (run row36653Orientation.signs 8 0x106331626152603232414380321043a64286a685618464536582408153804380318082508150))).map Grid.toRows)
private def box36653_0_gram192_run0 : Option (Grid 11) := box36653_0_gram192_run0Rows.map Grid.ofRows
private theorem box36653_0_gram192_run0_eq : (box36653_0_gram191_left.bind (run row36653Orientation.signs 8 0x106331626152603232414380321043a64286a685618464536582408153804380318082508150)) = box36653_0_gram192_run0 := by decide +kernel

private def box36653_0_gram192_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram192_run0.bind (run row36653Orientation.signs 8 0x106331626152603232414380321043a64286a6856184))).map Grid.toRows)
private def box36653_0_gram192_run8 : Option (Grid 11) := box36653_0_gram192_run8Rows.map Grid.ofRows
private theorem box36653_0_gram192_run8_eq : (box36653_0_gram192_run0.bind (run row36653Orientation.signs 8 0x106331626152603232414380321043a64286a6856184)) = box36653_0_gram192_run8 := by decide +kernel

private def box36653_0_gram192_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram192_run8.bind (run row36653Orientation.signs 3 0x106331626152))).map Grid.toRows)
private def box36653_0_gram192_run16 : Option (Grid 11) := box36653_0_gram192_run16Rows.map Grid.ofRows
private theorem box36653_0_gram192_run16_eq : (box36653_0_gram192_run8.bind (run row36653Orientation.signs 3 0x106331626152)) = box36653_0_gram192_run16 := by decide +kernel

private theorem box36653_0_gram192_run : box36653_0_gram191_left.bind (run row36653Orientation.signs 19 0x106331626152603232414380321043a64286a685618464536582408153804380318082508150) = box36653_0_gram192_run16 :=
  run_from_eq row36653Orientation.signs 8 11 0x106331626152603232414380321043a64286a685618464536582408153804380318082508150 box36653_0_gram192_run0_eq (run_from_eq row36653Orientation.signs 8 3 0x106331626152603232414380321043a64286a6856184 box36653_0_gram192_run8_eq (box36653_0_gram192_run16_eq))

def box36653_0_gram192 : Tree 11 := .close 19 0x106331626152603232414380321043a64286a685618464536582408153804380318082508150
private theorem box36653_0_gram192_checked : box36653_0_gram192.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram191_left = true :=
  Tree.checkToFrom_close_eq box36653_0_gram192_run (by decide +kernel)

private def box36653_0_gram193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram191_right.bind (run row36653Orientation.signs 8 0xa1656184a154546364536153a64365826152a14282414231548043804286a685a28564536582408153804380318082508150))).map Grid.toRows)
private def box36653_0_gram193_run0 : Option (Grid 11) := box36653_0_gram193_run0Rows.map Grid.ofRows
private theorem box36653_0_gram193_run0_eq : (box36653_0_gram191_right.bind (run row36653Orientation.signs 8 0xa1656184a154546364536153a64365826152a14282414231548043804286a685a28564536582408153804380318082508150)) = box36653_0_gram193_run0 := by decide +kernel

private def box36653_0_gram193_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram193_run0.bind (run row36653Orientation.signs 8 0xa1656184a154546364536153a64365826152a14282414231548043804286a685a285))).map Grid.toRows)
private def box36653_0_gram193_run8 : Option (Grid 11) := box36653_0_gram193_run8Rows.map Grid.ofRows
private theorem box36653_0_gram193_run8_eq : (box36653_0_gram193_run0.bind (run row36653Orientation.signs 8 0xa1656184a154546364536153a64365826152a14282414231548043804286a685a285)) = box36653_0_gram193_run8 := by decide +kernel

private def box36653_0_gram193_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram193_run8.bind (run row36653Orientation.signs 8 0xa1656184a154546364536153a64365826152))).map Grid.toRows)
private def box36653_0_gram193_run16 : Option (Grid 11) := box36653_0_gram193_run16Rows.map Grid.ofRows
private theorem box36653_0_gram193_run16_eq : (box36653_0_gram193_run8.bind (run row36653Orientation.signs 8 0xa1656184a154546364536153a64365826152)) = box36653_0_gram193_run16 := by decide +kernel

private def box36653_0_gram193_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram193_run16.bind (run row36653Orientation.signs 1 0xa165))).map Grid.toRows)
private def box36653_0_gram193_run24 : Option (Grid 11) := box36653_0_gram193_run24Rows.map Grid.ofRows
private theorem box36653_0_gram193_run24_eq : (box36653_0_gram193_run16.bind (run row36653Orientation.signs 1 0xa165)) = box36653_0_gram193_run24 := by decide +kernel

private theorem box36653_0_gram193_run : box36653_0_gram191_right.bind (run row36653Orientation.signs 25 0xa1656184a154546364536153a64365826152a14282414231548043804286a685a28564536582408153804380318082508150) = box36653_0_gram193_run24 :=
  run_from_eq row36653Orientation.signs 8 17 0xa1656184a154546364536153a64365826152a14282414231548043804286a685a28564536582408153804380318082508150 box36653_0_gram193_run0_eq (run_from_eq row36653Orientation.signs 8 9 0xa1656184a154546364536153a64365826152a14282414231548043804286a685a285 box36653_0_gram193_run8_eq (run_from_eq row36653Orientation.signs 8 1 0xa1656184a154546364536153a64365826152 box36653_0_gram193_run16_eq (box36653_0_gram193_run24_eq)))

def box36653_0_gram193 : Tree 11 := .close 25 0xa1656184a154546364536153a64365826152a14282414231548043804286a685a28564536582408153804380318082508150
private theorem box36653_0_gram193_checked : box36653_0_gram193.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram191_right = true :=
  Tree.checkToFrom_close_eq box36653_0_gram193_run (by decide +kernel)

def box36653_0_gram191 : Tree 11 := .split 6 0x4210405154a1a18581502150 0 8 (77590166124592) box36653_0_gram192 box36653_0_gram193
private theorem box36653_0_gram191_checked : box36653_0_gram191.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram189_right = true :=
  Tree.checkToFrom_split_eq box36653_0_gram191_run box36653_0_gram191_left_eq box36653_0_gram191_right_eq box36653_0_gram192_checked box36653_0_gram193_checked

def box36653_0_gram189 : Tree 11 := .split 0 0x0 0 5 (181641217566152) box36653_0_gram190 box36653_0_gram191
private theorem box36653_0_gram189_checked : box36653_0_gram189.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram188_left = true :=
  Tree.checkToFrom_split_eq box36653_0_gram189_run box36653_0_gram189_left_eq box36653_0_gram189_right_eq box36653_0_gram190_checked box36653_0_gram191_checked

private def box36653_0_gram194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram188_right.bind (run row36653Orientation.signs 8 0x63213160324061204210428661846453605243806520654360434051438053a8546340514380a34053a854634051a34053a854634380a34053a84051a340a052605254a1405154804380a285a185a08565824081538082508150))).map Grid.toRows)
private def box36653_0_gram194_run0 : Option (Grid 11) := box36653_0_gram194_run0Rows.map Grid.ofRows
private theorem box36653_0_gram194_run0_eq : (box36653_0_gram188_right.bind (run row36653Orientation.signs 8 0x63213160324061204210428661846453605243806520654360434051438053a8546340514380a34053a854634051a34053a854634380a34053a84051a340a052605254a1405154804380a285a185a08565824081538082508150)) = box36653_0_gram194_run0 := by decide +kernel

private def box36653_0_gram194_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram194_run0.bind (run row36653Orientation.signs 8 0x63213160324061204210428661846453605243806520654360434051438053a8546340514380a34053a854634051a34053a854634380a34053a84051a340a052605254a1405154804380))).map Grid.toRows)
private def box36653_0_gram194_run8 : Option (Grid 11) := box36653_0_gram194_run8Rows.map Grid.ofRows
private theorem box36653_0_gram194_run8_eq : (box36653_0_gram194_run0.bind (run row36653Orientation.signs 8 0x63213160324061204210428661846453605243806520654360434051438053a8546340514380a34053a854634051a34053a854634380a34053a84051a340a052605254a1405154804380)) = box36653_0_gram194_run8 := by decide +kernel

private def box36653_0_gram194_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram194_run8.bind (run row36653Orientation.signs 8 0x63213160324061204210428661846453605243806520654360434051438053a8546340514380a34053a854634051a34053a854634380a34053a8))).map Grid.toRows)
private def box36653_0_gram194_run16 : Option (Grid 11) := box36653_0_gram194_run16Rows.map Grid.ofRows
private theorem box36653_0_gram194_run16_eq : (box36653_0_gram194_run8.bind (run row36653Orientation.signs 8 0x63213160324061204210428661846453605243806520654360434051438053a8546340514380a34053a854634051a34053a854634380a34053a8)) = box36653_0_gram194_run16 := by decide +kernel

private def box36653_0_gram194_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram194_run16.bind (run row36653Orientation.signs 8 0x63213160324061204210428661846453605243806520654360434051438053a8546340514380a34053a8))).map Grid.toRows)
private def box36653_0_gram194_run24 : Option (Grid 11) := box36653_0_gram194_run24Rows.map Grid.ofRows
private theorem box36653_0_gram194_run24_eq : (box36653_0_gram194_run16.bind (run row36653Orientation.signs 8 0x63213160324061204210428661846453605243806520654360434051438053a8546340514380a34053a8)) = box36653_0_gram194_run24 := by decide +kernel

private def box36653_0_gram194_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram194_run24.bind (run row36653Orientation.signs 8 0x6321316032406120421042866184645360524380652065436043))).map Grid.toRows)
private def box36653_0_gram194_run32 : Option (Grid 11) := box36653_0_gram194_run32Rows.map Grid.ofRows
private theorem box36653_0_gram194_run32_eq : (box36653_0_gram194_run24.bind (run row36653Orientation.signs 8 0x6321316032406120421042866184645360524380652065436043)) = box36653_0_gram194_run32 := by decide +kernel

private def box36653_0_gram194_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram194_run32.bind (run row36653Orientation.signs 5 0x63213160324061204210))).map Grid.toRows)
private def box36653_0_gram194_run40 : Option (Grid 11) := box36653_0_gram194_run40Rows.map Grid.ofRows
private theorem box36653_0_gram194_run40_eq : (box36653_0_gram194_run32.bind (run row36653Orientation.signs 5 0x63213160324061204210)) = box36653_0_gram194_run40 := by decide +kernel

private theorem box36653_0_gram194_run : box36653_0_gram188_right.bind (run row36653Orientation.signs 45 0x63213160324061204210428661846453605243806520654360434051438053a8546340514380a34053a854634051a34053a854634380a34053a84051a340a052605254a1405154804380a285a185a08565824081538082508150) = box36653_0_gram194_run40 :=
  run_from_eq row36653Orientation.signs 8 37 0x63213160324061204210428661846453605243806520654360434051438053a8546340514380a34053a854634051a34053a854634380a34053a84051a340a052605254a1405154804380a285a185a08565824081538082508150 box36653_0_gram194_run0_eq (run_from_eq row36653Orientation.signs 8 29 0x63213160324061204210428661846453605243806520654360434051438053a8546340514380a34053a854634051a34053a854634380a34053a84051a340a052605254a1405154804380 box36653_0_gram194_run8_eq (run_from_eq row36653Orientation.signs 8 21 0x63213160324061204210428661846453605243806520654360434051438053a8546340514380a34053a854634051a34053a854634380a34053a8 box36653_0_gram194_run16_eq (run_from_eq row36653Orientation.signs 8 13 0x63213160324061204210428661846453605243806520654360434051438053a8546340514380a34053a8 box36653_0_gram194_run24_eq (run_from_eq row36653Orientation.signs 8 5 0x6321316032406120421042866184645360524380652065436043 box36653_0_gram194_run32_eq (box36653_0_gram194_run40_eq)))))

def box36653_0_gram194 : Tree 11 := .close 45 0x63213160324061204210428661846453605243806520654360434051438053a8546340514380a34053a854634051a34053a854634380a34053a84051a340a052605254a1405154804380a285a185a08565824081538082508150
private theorem box36653_0_gram194_checked : box36653_0_gram194.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram188_right = true :=
  Tree.checkToFrom_close_eq box36653_0_gram194_run (by decide +kernel)

def box36653_0_gram188 : Tree 11 := .split 3 0x531031808150 5 8 (-64583784694398) box36653_0_gram189 box36653_0_gram194
private theorem box36653_0_gram188_checked : box36653_0_gram188.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram184_right = true :=
  Tree.checkToFrom_split_eq box36653_0_gram188_run box36653_0_gram188_left_eq box36653_0_gram188_right_eq box36653_0_gram189_checked box36653_0_gram194_checked

def box36653_0_gram184 : Tree 11 := .split 1 0x2150 0 8 (64583784694397) box36653_0_gram185 box36653_0_gram188
private theorem box36653_0_gram184_checked : box36653_0_gram184.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram178_right = true :=
  Tree.checkToFrom_split_eq box36653_0_gram184_run box36653_0_gram184_left_eq box36653_0_gram184_right_eq box36653_0_gram185_checked box36653_0_gram188_checked

def box36653_0_gram178 : Tree 11 := .split 0 0x0 0 5 (168634836135957) box36653_0_gram179 box36653_0_gram184
private theorem box36653_0_gram178_checked : box36653_0_gram178.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram172_right = true :=
  Tree.checkToFrom_split_eq box36653_0_gram178_run box36653_0_gram178_left_eq box36653_0_gram178_right_eq box36653_0_gram179_checked box36653_0_gram184_checked

def box36653_0_gram172 : Tree 11 := .split 0 0x0 0 8 (38571021834007) box36653_0_gram173 box36653_0_gram178
private theorem box36653_0_gram172_checked : box36653_0_gram172.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram171_left = true :=
  Tree.checkToFrom_split_eq box36653_0_gram172_run box36653_0_gram172_left_eq box36653_0_gram172_right_eq box36653_0_gram173_checked box36653_0_gram178_checked

private def box36653_0_gram195_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram171_right.bind (run row36653Orientation.signs 8 0x40515480405154806052405154a865828250))).map Grid.toRows)
private def box36653_0_gram195_run0 : Option (Grid 11) := box36653_0_gram195_run0Rows.map Grid.ofRows
private theorem box36653_0_gram195_run0_eq : (box36653_0_gram171_right.bind (run row36653Orientation.signs 8 0x40515480405154806052405154a865828250)) = box36653_0_gram195_run0 := by decide +kernel

private def box36653_0_gram195_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram195_run0.bind (run row36653Orientation.signs 1 0x4051))).map Grid.toRows)
private def box36653_0_gram195_run8 : Option (Grid 11) := box36653_0_gram195_run8Rows.map Grid.ofRows
private theorem box36653_0_gram195_run8_eq : (box36653_0_gram195_run0.bind (run row36653Orientation.signs 1 0x4051)) = box36653_0_gram195_run8 := by decide +kernel

private theorem box36653_0_gram195_run : box36653_0_gram171_right.bind (run row36653Orientation.signs 9 0x40515480405154806052405154a865828250) = box36653_0_gram195_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0x40515480405154806052405154a865828250 box36653_0_gram195_run0_eq (box36653_0_gram195_run8_eq)

private def box36653_0_gram195_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram195_run8 0 0 0 8 (38571021834007) false).map Grid.toRows)
private def box36653_0_gram195_left : Option (Grid 11) := box36653_0_gram195_leftRows.map Grid.ofRows
private theorem box36653_0_gram195_left_eq : splitChild? row36653Orientation.signs box36653_0_gram195_run8 0 0 0 8 (38571021834007) false = box36653_0_gram195_left := by decide +kernel

private def box36653_0_gram195_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram195_run8 0 0 0 8 (38571021834007) true).map Grid.toRows)
private def box36653_0_gram195_right : Option (Grid 11) := box36653_0_gram195_rightRows.map Grid.ofRows
private theorem box36653_0_gram195_right_eq : splitChild? row36653Orientation.signs box36653_0_gram195_run8 0 0 0 8 (38571021834007) true = box36653_0_gram195_right := by decide +kernel

private def box36653_0_gram196_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram195_left.bind (run row36653Orientation.signs 8 0x648064306084645360524380541053106582405154805380318082508150))).map Grid.toRows)
private def box36653_0_gram196_run0 : Option (Grid 11) := box36653_0_gram196_run0Rows.map Grid.ofRows
private theorem box36653_0_gram196_run0_eq : (box36653_0_gram195_left.bind (run row36653Orientation.signs 8 0x648064306084645360524380541053106582405154805380318082508150)) = box36653_0_gram196_run0 := by decide +kernel

private def box36653_0_gram196_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram196_run0.bind (run row36653Orientation.signs 7 0x6480643060846453605243805410))).map Grid.toRows)
private def box36653_0_gram196_run8 : Option (Grid 11) := box36653_0_gram196_run8Rows.map Grid.ofRows
private theorem box36653_0_gram196_run8_eq : (box36653_0_gram196_run0.bind (run row36653Orientation.signs 7 0x6480643060846453605243805410)) = box36653_0_gram196_run8 := by decide +kernel

private theorem box36653_0_gram196_run : box36653_0_gram195_left.bind (run row36653Orientation.signs 15 0x648064306084645360524380541053106582405154805380318082508150) = box36653_0_gram196_run8 :=
  run_from_eq row36653Orientation.signs 8 7 0x648064306084645360524380541053106582405154805380318082508150 box36653_0_gram196_run0_eq (box36653_0_gram196_run8_eq)

def box36653_0_gram196 : Tree 11 := .close 15 0x648064306084645360524380541053106582405154805380318082508150
private theorem box36653_0_gram196_checked : box36653_0_gram196.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram195_left = true :=
  Tree.checkToFrom_close_eq box36653_0_gram196_run (by decide +kernel)

private def box36653_0_gram197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram195_right.bind (run row36653Orientation.signs 8 0x50415420426340513240542042636432324042104286405132606430605254a143806520a185604340515480438082508150))).map Grid.toRows)
private def box36653_0_gram197_run0 : Option (Grid 11) := box36653_0_gram197_run0Rows.map Grid.ofRows
private theorem box36653_0_gram197_run0_eq : (box36653_0_gram195_right.bind (run row36653Orientation.signs 8 0x50415420426340513240542042636432324042104286405132606430605254a143806520a185604340515480438082508150)) = box36653_0_gram197_run0 := by decide +kernel

private def box36653_0_gram197_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram197_run0.bind (run row36653Orientation.signs 8 0x50415420426340513240542042636432324042104286405132606430605254a14380))).map Grid.toRows)
private def box36653_0_gram197_run8 : Option (Grid 11) := box36653_0_gram197_run8Rows.map Grid.ofRows
private theorem box36653_0_gram197_run8_eq : (box36653_0_gram197_run0.bind (run row36653Orientation.signs 8 0x50415420426340513240542042636432324042104286405132606430605254a14380)) = box36653_0_gram197_run8 := by decide +kernel

private def box36653_0_gram197_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram197_run8.bind (run row36653Orientation.signs 8 0x504154204263405132405420426364323240))).map Grid.toRows)
private def box36653_0_gram197_run16 : Option (Grid 11) := box36653_0_gram197_run16Rows.map Grid.ofRows
private theorem box36653_0_gram197_run16_eq : (box36653_0_gram197_run8.bind (run row36653Orientation.signs 8 0x504154204263405132405420426364323240)) = box36653_0_gram197_run16 := by decide +kernel

private def box36653_0_gram197_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram197_run16.bind (run row36653Orientation.signs 1 0x5041))).map Grid.toRows)
private def box36653_0_gram197_run24 : Option (Grid 11) := box36653_0_gram197_run24Rows.map Grid.ofRows
private theorem box36653_0_gram197_run24_eq : (box36653_0_gram197_run16.bind (run row36653Orientation.signs 1 0x5041)) = box36653_0_gram197_run24 := by decide +kernel

private theorem box36653_0_gram197_run : box36653_0_gram195_right.bind (run row36653Orientation.signs 25 0x50415420426340513240542042636432324042104286405132606430605254a143806520a185604340515480438082508150) = box36653_0_gram197_run24 :=
  run_from_eq row36653Orientation.signs 8 17 0x50415420426340513240542042636432324042104286405132606430605254a143806520a185604340515480438082508150 box36653_0_gram197_run0_eq (run_from_eq row36653Orientation.signs 8 9 0x50415420426340513240542042636432324042104286405132606430605254a14380 box36653_0_gram197_run8_eq (run_from_eq row36653Orientation.signs 8 1 0x504154204263405132405420426364323240 box36653_0_gram197_run16_eq (box36653_0_gram197_run24_eq)))

def box36653_0_gram197 : Tree 11 := .close 25 0x50415420426340513240542042636432324042104286405132606430605254a143806520a185604340515480438082508150
private theorem box36653_0_gram197_checked : box36653_0_gram197.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram195_right = true :=
  Tree.checkToFrom_close_eq box36653_0_gram197_run (by decide +kernel)

def box36653_0_gram195 : Tree 11 := .split 9 0x40515480405154806052405154a865828250 0 8 (38571021834007) box36653_0_gram196 box36653_0_gram197
private theorem box36653_0_gram195_checked : box36653_0_gram195.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram171_right = true :=
  Tree.checkToFrom_split_eq box36653_0_gram195_run box36653_0_gram195_left_eq box36653_0_gram195_right_eq box36653_0_gram196_checked box36653_0_gram197_checked

def box36653_0_gram171 : Tree 11 := .split 2 0x40512150 5 8 (-38571021834008) box36653_0_gram172 box36653_0_gram195
private theorem box36653_0_gram171_checked : box36653_0_gram171.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram161_right = true :=
  Tree.checkToFrom_split_eq box36653_0_gram171_run box36653_0_gram171_left_eq box36653_0_gram171_right_eq box36653_0_gram172_checked box36653_0_gram195_checked

def box36653_0_gram161 : Tree 11 := .split 0 0x0 0 5 (142622073275567) box36653_0_gram162 box36653_0_gram171
theorem box36653_0_gram161_checked : box36653_0_gram161.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram97_right = true :=
  Tree.checkToFrom_split_eq box36653_0_gram161_run box36653_0_gram161_left_eq box36653_0_gram161_right_eq box36653_0_gram162_checked box36653_0_gram171_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
