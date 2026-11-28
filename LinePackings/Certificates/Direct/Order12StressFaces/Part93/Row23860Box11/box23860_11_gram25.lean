module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box11.Bounds

/-! # Gram checks for row 23860 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box23860_11_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_11_gram7_right.bind (run row23860Orientation.signs 1 0x54b1))).map Grid.toRows)
private def box23860_11_gram25_run0 : Option (Grid 12) := box23860_11_gram25_run0Rows.map Grid.ofRows
private theorem box23860_11_gram25_run0_eq : (box23860_11_gram7_right.bind (run row23860Orientation.signs 1 0x54b1)) = box23860_11_gram25_run0 := by decide +kernel

private theorem box23860_11_gram25_run : box23860_11_gram7_right.bind (run row23860Orientation.signs 1 0x54b1) = box23860_11_gram25_run0 :=
  box23860_11_gram25_run0_eq

private def box23860_11_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_11_gram25_run0 0 0 0 5 (185419257365096) false).map Grid.toRows)
private def box23860_11_gram25_left : Option (Grid 12) := box23860_11_gram25_leftRows.map Grid.ofRows
private theorem box23860_11_gram25_left_eq : splitChild? row23860Orientation.signs box23860_11_gram25_run0 0 0 0 5 (185419257365096) false = box23860_11_gram25_left := by decide +kernel

private def box23860_11_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_11_gram25_run0 0 0 0 5 (185419257365096) true).map Grid.toRows)
private def box23860_11_gram25_right : Option (Grid 12) := box23860_11_gram25_rightRows.map Grid.ofRows
private theorem box23860_11_gram25_right_eq : splitChild? row23860Orientation.signs box23860_11_gram25_run0 0 0 0 5 (185419257365096) true = box23860_11_gram25_right := by decide +kernel

private def box23860_11_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_11_gram25_left.bind (run row23860Orientation.signs 27 0x738521303210215375322130321073852153753221303210738575322130321073852153753243103210738560524051215065405310))).map Grid.toRows)
private def box23860_11_gram26_run0 : Option (Grid 12) := box23860_11_gram26_run0Rows.map Grid.ofRows
private theorem box23860_11_gram26_run0_eq : (box23860_11_gram25_left.bind (run row23860Orientation.signs 27 0x738521303210215375322130321073852153753221303210738575322130321073852153753243103210738560524051215065405310)) = box23860_11_gram26_run0 := by decide +kernel

private theorem box23860_11_gram26_run : box23860_11_gram25_left.bind (run row23860Orientation.signs 27 0x738521303210215375322130321073852153753221303210738575322130321073852153753243103210738560524051215065405310) = box23860_11_gram26_run0 :=
  box23860_11_gram26_run0_eq

private def box23860_11_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_11_gram26_run0 0 0 1 11 (101108986783525) false).map Grid.toRows)
private def box23860_11_gram26_left : Option (Grid 12) := box23860_11_gram26_leftRows.map Grid.ofRows
private theorem box23860_11_gram26_left_eq : splitChild? row23860Orientation.signs box23860_11_gram26_run0 0 0 1 11 (101108986783525) false = box23860_11_gram26_left := by decide +kernel

private def box23860_11_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_11_gram26_run0 0 0 1 11 (101108986783525) true).map Grid.toRows)
private def box23860_11_gram26_right : Option (Grid 12) := box23860_11_gram26_rightRows.map Grid.ofRows
private theorem box23860_11_gram26_right_eq : splitChild? row23860Orientation.signs box23860_11_gram26_run0 0 0 1 11 (101108986783525) true = box23860_11_gram26_right := by decide +kernel

private def box23860_11_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_11_gram26_left.bind (run row23860Orientation.signs 12 0x97a49460742095b6425370534351405164b0b96054b1b051))).map Grid.toRows)
private def box23860_11_gram27_run0 : Option (Grid 12) := box23860_11_gram27_run0Rows.map Grid.ofRows
private theorem box23860_11_gram27_run0_eq : (box23860_11_gram26_left.bind (run row23860Orientation.signs 12 0x97a49460742095b6425370534351405164b0b96054b1b051)) = box23860_11_gram27_run0 := by decide +kernel

private theorem box23860_11_gram27_run : box23860_11_gram26_left.bind (run row23860Orientation.signs 12 0x97a49460742095b6425370534351405164b0b96054b1b051) = box23860_11_gram27_run0 :=
  box23860_11_gram27_run0_eq

private def box23860_11_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_11_gram27_run0 0 0 0 5 (175126636757589) false).map Grid.toRows)
private def box23860_11_gram27_left : Option (Grid 12) := box23860_11_gram27_leftRows.map Grid.ofRows
private theorem box23860_11_gram27_left_eq : splitChild? row23860Orientation.signs box23860_11_gram27_run0 0 0 0 5 (175126636757589) false = box23860_11_gram27_left := by decide +kernel

private def box23860_11_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_11_gram27_run0 0 0 0 5 (175126636757589) true).map Grid.toRows)
private def box23860_11_gram27_right : Option (Grid 12) := box23860_11_gram27_rightRows.map Grid.ofRows
private theorem box23860_11_gram27_right_eq : splitChild? row23860Orientation.signs box23860_11_gram27_run0 0 0 0 5 (175126636757589) true = box23860_11_gram27_right := by decide +kernel

private def box23860_11_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_11_gram27_left.bind (run row23860Orientation.signs 22 0x94a797a49753753294b0b9609560742074a994a7738597534253605275324351b05140519560954065405310))).map Grid.toRows)
private def box23860_11_gram28_run0 : Option (Grid 12) := box23860_11_gram28_run0Rows.map Grid.ofRows
private theorem box23860_11_gram28_run0_eq : (box23860_11_gram27_left.bind (run row23860Orientation.signs 22 0x94a797a49753753294b0b9609560742074a994a7738597534253605275324351b05140519560954065405310)) = box23860_11_gram28_run0 := by decide +kernel

private theorem box23860_11_gram28_run : box23860_11_gram27_left.bind (run row23860Orientation.signs 22 0x94a797a49753753294b0b9609560742074a994a7738597534253605275324351b05140519560954065405310) = box23860_11_gram28_run0 :=
  box23860_11_gram28_run0_eq

def box23860_11_gram28 : Tree 12 := .close 22 0x94a797a49753753294b0b9609560742074a994a7738597534253605275324351b05140519560954065405310
private theorem box23860_11_gram28_checked : box23860_11_gram28.checkToFrom row23860Orientation.signs (fun _ => false) box23860_11_gram27_left = true :=
  Tree.checkToFrom_close_eq box23860_11_gram28_run (by decide +kernel)

private def box23860_11_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_11_gram27_right.bind (run row23860Orientation.signs 28 0x94a797a4975375329540742074a994a795b6738597a497534253753294b0b960742032107385425375324351b05140513250215095305310))).map Grid.toRows)
private def box23860_11_gram29_run0 : Option (Grid 12) := box23860_11_gram29_run0Rows.map Grid.ofRows
private theorem box23860_11_gram29_run0_eq : (box23860_11_gram27_right.bind (run row23860Orientation.signs 28 0x94a797a4975375329540742074a994a795b6738597a497534253753294b0b960742032107385425375324351b05140513250215095305310)) = box23860_11_gram29_run0 := by decide +kernel

private theorem box23860_11_gram29_run : box23860_11_gram27_right.bind (run row23860Orientation.signs 28 0x94a797a4975375329540742074a994a795b6738597a497534253753294b0b960742032107385425375324351b05140513250215095305310) = box23860_11_gram29_run0 :=
  box23860_11_gram29_run0_eq

def box23860_11_gram29 : Tree 12 := .close 28 0x94a797a4975375329540742074a994a795b6738597a497534253753294b0b960742032107385425375324351b05140513250215095305310
private theorem box23860_11_gram29_checked : box23860_11_gram29.checkToFrom row23860Orientation.signs (fun _ => false) box23860_11_gram27_right = true :=
  Tree.checkToFrom_close_eq box23860_11_gram29_run (by decide +kernel)

def box23860_11_gram27 : Tree 12 := .split 12 0x97a49460742095b6425370534351405164b0b96054b1b051 0 5 (175126636757589) box23860_11_gram28 box23860_11_gram29
private theorem box23860_11_gram27_checked : box23860_11_gram27.checkToFrom row23860Orientation.signs (fun _ => false) box23860_11_gram26_left = true :=
  Tree.checkToFrom_split_eq box23860_11_gram27_run box23860_11_gram27_left_eq box23860_11_gram27_right_eq box23860_11_gram28_checked box23860_11_gram29_checked

private def box23860_11_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_11_gram26_right.bind (run row23860Orientation.signs 32 0x539795b6739597a495739543b94074a994a797a49753954074a994a795b697a497537532b96094609540742074a994a797a4975342609540742074a994a795b6738597a497536052753264b0b9609460426095406540742074a995b6738597a497536052753264b0b9609460426095406540742095b67385425370536052753294b064b0b960946042606540431073856052753243514051654164b061b061b57385753254b1b0513210))).map Grid.toRows)
private def box23860_11_gram30_run0 : Option (Grid 12) := box23860_11_gram30_run0Rows.map Grid.ofRows
private theorem box23860_11_gram30_run0_eq : (box23860_11_gram26_right.bind (run row23860Orientation.signs 32 0x539795b6739597a495739543b94074a994a797a49753954074a994a795b697a497537532b96094609540742074a994a797a4975342609540742074a994a795b6738597a497536052753264b0b9609460426095406540742074a995b6738597a497536052753264b0b9609460426095406540742095b67385425370536052753294b064b0b960946042606540431073856052753243514051654164b061b061b57385753254b1b0513210)) = box23860_11_gram30_run0 := by decide +kernel

private def box23860_11_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_11_gram30_run0.bind (run row23860Orientation.signs 32 0x539795b6739597a495739543b94074a994a797a49753954074a994a795b697a497537532b96094609540742074a994a797a4975342609540742074a994a795b6738597a497536052753264b0b9609460426095406540742074a995b6738597a497536052753264b0b960))).map Grid.toRows)
private def box23860_11_gram30_run32 : Option (Grid 12) := box23860_11_gram30_run32Rows.map Grid.ofRows
private theorem box23860_11_gram30_run32_eq : (box23860_11_gram30_run0.bind (run row23860Orientation.signs 32 0x539795b6739597a495739543b94074a994a797a49753954074a994a795b697a497537532b96094609540742074a994a797a4975342609540742074a994a795b6738597a497536052753264b0b9609460426095406540742074a995b6738597a497536052753264b0b960)) = box23860_11_gram30_run32 := by decide +kernel

private def box23860_11_gram30_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_11_gram30_run32.bind (run row23860Orientation.signs 21 0x539795b6739597a495739543b94074a994a797a49753954074a994a795b697a497537532b96094609540))).map Grid.toRows)
private def box23860_11_gram30_run64 : Option (Grid 12) := box23860_11_gram30_run64Rows.map Grid.ofRows
private theorem box23860_11_gram30_run64_eq : (box23860_11_gram30_run32.bind (run row23860Orientation.signs 21 0x539795b6739597a495739543b94074a994a797a49753954074a994a795b697a497537532b96094609540)) = box23860_11_gram30_run64 := by decide +kernel

private theorem box23860_11_gram30_run : box23860_11_gram26_right.bind (run row23860Orientation.signs 85 0x539795b6739597a495739543b94074a994a797a49753954074a994a795b697a497537532b96094609540742074a994a797a4975342609540742074a994a795b6738597a497536052753264b0b9609460426095406540742074a995b6738597a497536052753264b0b9609460426095406540742095b67385425370536052753294b064b0b960946042606540431073856052753243514051654164b061b061b57385753254b1b0513210) = box23860_11_gram30_run64 :=
  run_from_eq row23860Orientation.signs 32 53 0x539795b6739597a495739543b94074a994a797a49753954074a994a795b697a497537532b96094609540742074a994a797a4975342609540742074a994a795b6738597a497536052753264b0b9609460426095406540742074a995b6738597a497536052753264b0b9609460426095406540742095b67385425370536052753294b064b0b960946042606540431073856052753243514051654164b061b061b57385753254b1b0513210 box23860_11_gram30_run0_eq (run_from_eq row23860Orientation.signs 32 21 0x539795b6739597a495739543b94074a994a797a49753954074a994a795b697a497537532b96094609540742074a994a797a4975342609540742074a994a795b6738597a497536052753264b0b9609460426095406540742074a995b6738597a497536052753264b0b960 box23860_11_gram30_run32_eq (box23860_11_gram30_run64_eq))

def box23860_11_gram30 : Tree 12 := .close 85 0x539795b6739597a495739543b94074a994a797a49753954074a994a795b697a497537532b96094609540742074a994a797a4975342609540742074a994a795b6738597a497536052753264b0b9609460426095406540742074a995b6738597a497536052753264b0b9609460426095406540742095b67385425370536052753294b064b0b960946042606540431073856052753243514051654164b061b061b57385753254b1b0513210
private theorem box23860_11_gram30_checked : box23860_11_gram30.checkToFrom row23860Orientation.signs (fun _ => false) box23860_11_gram26_right = true :=
  Tree.checkToFrom_close_eq box23860_11_gram30_run (by decide +kernel)

def box23860_11_gram26 : Tree 12 := .split 27 0x738521303210215375322130321073852153753221303210738575322130321073852153753243103210738560524051215065405310 1 11 (101108986783525) box23860_11_gram27 box23860_11_gram30
private theorem box23860_11_gram26_checked : box23860_11_gram26.checkToFrom row23860Orientation.signs (fun _ => false) box23860_11_gram25_left = true :=
  Tree.checkToFrom_split_eq box23860_11_gram26_run box23860_11_gram26_left_eq box23860_11_gram26_right_eq box23860_11_gram27_checked box23860_11_gram30_checked

private theorem box23860_11_gram31_run : box23860_11_gram25_right.bind (run row23860Orientation.signs 0 0x0) = box23860_11_gram25_right :=
  run_from_zero row23860Orientation.signs 0 box23860_11_gram25_right

private def box23860_11_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_11_gram25_right 0 0 1 11 (101108986783525) false).map Grid.toRows)
private def box23860_11_gram31_left : Option (Grid 12) := box23860_11_gram31_leftRows.map Grid.ofRows
private theorem box23860_11_gram31_left_eq : splitChild? row23860Orientation.signs box23860_11_gram25_right 0 0 1 11 (101108986783525) false = box23860_11_gram31_left := by decide +kernel

private def box23860_11_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_11_gram25_right 0 0 1 11 (101108986783525) true).map Grid.toRows)
private def box23860_11_gram31_right : Option (Grid 12) := box23860_11_gram31_rightRows.map Grid.ofRows
private theorem box23860_11_gram31_right_eq : splitChild? row23860Orientation.signs box23860_11_gram25_right 0 0 1 11 (101108986783525) true = box23860_11_gram31_right := by decide +kernel

private def box23860_11_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_11_gram31_left.bind (run row23860Orientation.signs 1 0x54b1))).map Grid.toRows)
private def box23860_11_gram32_run0 : Option (Grid 12) := box23860_11_gram32_run0Rows.map Grid.ofRows
private theorem box23860_11_gram32_run0_eq : (box23860_11_gram31_left.bind (run row23860Orientation.signs 1 0x54b1)) = box23860_11_gram32_run0 := by decide +kernel

private theorem box23860_11_gram32_run : box23860_11_gram31_left.bind (run row23860Orientation.signs 1 0x54b1) = box23860_11_gram32_run0 :=
  box23860_11_gram32_run0_eq

private def box23860_11_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_11_gram32_run0 0 0 0 5 (195711877972603) false).map Grid.toRows)
private def box23860_11_gram32_left : Option (Grid 12) := box23860_11_gram32_leftRows.map Grid.ofRows
private theorem box23860_11_gram32_left_eq : splitChild? row23860Orientation.signs box23860_11_gram32_run0 0 0 0 5 (195711877972603) false = box23860_11_gram32_left := by decide +kernel

private def box23860_11_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_11_gram32_run0 0 0 0 5 (195711877972603) true).map Grid.toRows)
private def box23860_11_gram32_right : Option (Grid 12) := box23860_11_gram32_rightRows.map Grid.ofRows
private theorem box23860_11_gram32_right_eq : splitChild? row23860Orientation.signs box23860_11_gram32_run0 0 0 0 5 (195711877972603) true = box23860_11_gram32_right := by decide +kernel

private def box23860_11_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_11_gram32_left.bind (run row23860Orientation.signs 32 0xa387a39673a5a8957385a875a39498b3a693a5439543a5327532954194b091b0b9a094a0ba40a6403240a3b963a943a9a37590a4a543a372a0727532a54194a0ba40a640a340a240a0b973857532a0b17385a1b47532ba407385a07275327385a24375326340a3944253705394b064b0b9603210738560527032b3514351b0514051215065405310))).map Grid.toRows)
private def box23860_11_gram33_run0 : Option (Grid 12) := box23860_11_gram33_run0Rows.map Grid.ofRows
private theorem box23860_11_gram33_run0_eq : (box23860_11_gram32_left.bind (run row23860Orientation.signs 32 0xa387a39673a5a8957385a875a39498b3a693a5439543a5327532954194b091b0b9a094a0ba40a6403240a3b963a943a9a37590a4a543a372a0727532a54194a0ba40a640a340a240a0b973857532a0b17385a1b47532ba407385a07275327385a24375326340a3944253705394b064b0b9603210738560527032b3514351b0514051215065405310)) = box23860_11_gram33_run0 := by decide +kernel

private def box23860_11_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_11_gram33_run0.bind (run row23860Orientation.signs 32 0xa387a39673a5a8957385a875a39498b3a693a5439543a5327532954194b091b0b9a094a0ba40a6403240a3b963a943a9a37590a4a543a372a0727532a54194a0ba40a640a340a240))).map Grid.toRows)
private def box23860_11_gram33_run32 : Option (Grid 12) := box23860_11_gram33_run32Rows.map Grid.ofRows
private theorem box23860_11_gram33_run32_eq : (box23860_11_gram33_run0.bind (run row23860Orientation.signs 32 0xa387a39673a5a8957385a875a39498b3a693a5439543a5327532954194b091b0b9a094a0ba40a6403240a3b963a943a9a37590a4a543a372a0727532a54194a0ba40a640a340a240)) = box23860_11_gram33_run32 := by decide +kernel

private def box23860_11_gram33_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_11_gram33_run32.bind (run row23860Orientation.signs 4 0xa387a39673a5a895))).map Grid.toRows)
private def box23860_11_gram33_run64 : Option (Grid 12) := box23860_11_gram33_run64Rows.map Grid.ofRows
private theorem box23860_11_gram33_run64_eq : (box23860_11_gram33_run32.bind (run row23860Orientation.signs 4 0xa387a39673a5a895)) = box23860_11_gram33_run64 := by decide +kernel

private theorem box23860_11_gram33_run : box23860_11_gram32_left.bind (run row23860Orientation.signs 68 0xa387a39673a5a8957385a875a39498b3a693a5439543a5327532954194b091b0b9a094a0ba40a6403240a3b963a943a9a37590a4a543a372a0727532a54194a0ba40a640a340a240a0b973857532a0b17385a1b47532ba407385a07275327385a24375326340a3944253705394b064b0b9603210738560527032b3514351b0514051215065405310) = box23860_11_gram33_run64 :=
  run_from_eq row23860Orientation.signs 32 36 0xa387a39673a5a8957385a875a39498b3a693a5439543a5327532954194b091b0b9a094a0ba40a6403240a3b963a943a9a37590a4a543a372a0727532a54194a0ba40a640a340a240a0b973857532a0b17385a1b47532ba407385a07275327385a24375326340a3944253705394b064b0b9603210738560527032b3514351b0514051215065405310 box23860_11_gram33_run0_eq (run_from_eq row23860Orientation.signs 32 4 0xa387a39673a5a8957385a875a39498b3a693a5439543a5327532954194b091b0b9a094a0ba40a6403240a3b963a943a9a37590a4a543a372a0727532a54194a0ba40a640a340a240 box23860_11_gram33_run32_eq (box23860_11_gram33_run64_eq))

def box23860_11_gram33 : Tree 12 := .close 68 0xa387a39673a5a8957385a875a39498b3a693a5439543a5327532954194b091b0b9a094a0ba40a6403240a3b963a943a9a37590a4a543a372a0727532a54194a0ba40a640a340a240a0b973857532a0b17385a1b47532ba407385a07275327385a24375326340a3944253705394b064b0b9603210738560527032b3514351b0514051215065405310
private theorem box23860_11_gram33_checked : box23860_11_gram33.checkToFrom row23860Orientation.signs (fun _ => false) box23860_11_gram32_left = true :=
  Tree.checkToFrom_close_eq box23860_11_gram33_run (by decide +kernel)

private def box23860_11_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_11_gram32_right.bind (run row23860Orientation.signs 21 0xa07297a4a2437420a394ba6442537032a54194b064b0b96032107385a1434351b0514051215095305310))).map Grid.toRows)
private def box23860_11_gram34_run0 : Option (Grid 12) := box23860_11_gram34_run0Rows.map Grid.ofRows
private theorem box23860_11_gram34_run0_eq : (box23860_11_gram32_right.bind (run row23860Orientation.signs 21 0xa07297a4a2437420a394ba6442537032a54194b064b0b96032107385a1434351b0514051215095305310)) = box23860_11_gram34_run0 := by decide +kernel

private theorem box23860_11_gram34_run : box23860_11_gram32_right.bind (run row23860Orientation.signs 21 0xa07297a4a2437420a394ba6442537032a54194b064b0b96032107385a1434351b0514051215095305310) = box23860_11_gram34_run0 :=
  box23860_11_gram34_run0_eq

private def box23860_11_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_11_gram34_run0 0 0 1 11 (95281458350381) false).map Grid.toRows)
private def box23860_11_gram34_left : Option (Grid 12) := box23860_11_gram34_leftRows.map Grid.ofRows
private theorem box23860_11_gram34_left_eq : splitChild? row23860Orientation.signs box23860_11_gram34_run0 0 0 1 11 (95281458350381) false = box23860_11_gram34_left := by decide +kernel

private def box23860_11_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_11_gram34_run0 0 0 1 11 (95281458350381) true).map Grid.toRows)
private def box23860_11_gram34_right : Option (Grid 12) := box23860_11_gram34_rightRows.map Grid.ofRows
private theorem box23860_11_gram34_right_eq : splitChild? row23860Orientation.signs box23860_11_gram34_run0 0 0 1 11 (95281458350381) true = box23860_11_gram34_right := by decide +kernel

private def box23860_11_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_11_gram34_left.bind (run row23860Orientation.signs 24 0x94a7978597a498b3954375327432435194b0b960324074a994a79785738598b395b3425385b154b1b351b051953191b0))).map Grid.toRows)
private def box23860_11_gram35_run0 : Option (Grid 12) := box23860_11_gram35_run0Rows.map Grid.ofRows
private theorem box23860_11_gram35_run0_eq : (box23860_11_gram34_left.bind (run row23860Orientation.signs 24 0x94a7978597a498b3954375327432435194b0b960324074a994a79785738598b395b3425385b154b1b351b051953191b0)) = box23860_11_gram35_run0 := by decide +kernel

private theorem box23860_11_gram35_run : box23860_11_gram34_left.bind (run row23860Orientation.signs 24 0x94a7978597a498b3954375327432435194b0b960324074a994a79785738598b395b3425385b154b1b351b051953191b0) = box23860_11_gram35_run0 :=
  box23860_11_gram35_run0_eq

def box23860_11_gram35 : Tree 12 := .close 24 0x94a7978597a498b3954375327432435194b0b960324074a994a79785738598b395b3425385b154b1b351b051953191b0
private theorem box23860_11_gram35_checked : box23860_11_gram35.checkToFrom row23860Orientation.signs (fun _ => false) box23860_11_gram34_left = true :=
  Tree.checkToFrom_close_eq box23860_11_gram35_run (by decide +kernel)

private def box23860_11_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_11_gram34_right.bind (run row23860Orientation.signs 24 0x43a9a3b894a7a8959785a87598b3a543954375327432435194b0b960ba403240a3957385a543954385b154b1b351b051))).map Grid.toRows)
private def box23860_11_gram36_run0 : Option (Grid 12) := box23860_11_gram36_run0Rows.map Grid.ofRows
private theorem box23860_11_gram36_run0_eq : (box23860_11_gram34_right.bind (run row23860Orientation.signs 24 0x43a9a3b894a7a8959785a87598b3a543954375327432435194b0b960ba403240a3957385a543954385b154b1b351b051)) = box23860_11_gram36_run0 := by decide +kernel

private theorem box23860_11_gram36_run : box23860_11_gram34_right.bind (run row23860Orientation.signs 24 0x43a9a3b894a7a8959785a87598b3a543954375327432435194b0b960ba403240a3957385a543954385b154b1b351b051) = box23860_11_gram36_run0 :=
  box23860_11_gram36_run0_eq

def box23860_11_gram36 : Tree 12 := .close 24 0x43a9a3b894a7a8959785a87598b3a543954375327432435194b0b960ba403240a3957385a543954385b154b1b351b051
private theorem box23860_11_gram36_checked : box23860_11_gram36.checkToFrom row23860Orientation.signs (fun _ => false) box23860_11_gram34_right = true :=
  Tree.checkToFrom_close_eq box23860_11_gram36_run (by decide +kernel)

def box23860_11_gram34 : Tree 12 := .split 21 0xa07297a4a2437420a394ba6442537032a54194b064b0b96032107385a1434351b0514051215095305310 1 11 (95281458350381) box23860_11_gram35 box23860_11_gram36
private theorem box23860_11_gram34_checked : box23860_11_gram34.checkToFrom row23860Orientation.signs (fun _ => false) box23860_11_gram32_right = true :=
  Tree.checkToFrom_split_eq box23860_11_gram34_run box23860_11_gram34_left_eq box23860_11_gram34_right_eq box23860_11_gram35_checked box23860_11_gram36_checked

def box23860_11_gram32 : Tree 12 := .split 1 0x54b1 0 5 (195711877972603) box23860_11_gram33 box23860_11_gram34
private theorem box23860_11_gram32_checked : box23860_11_gram32.checkToFrom row23860Orientation.signs (fun _ => false) box23860_11_gram31_left = true :=
  Tree.checkToFrom_split_eq box23860_11_gram32_run box23860_11_gram32_left_eq box23860_11_gram32_right_eq box23860_11_gram33_checked box23860_11_gram34_checked

private def box23860_11_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_11_gram31_right.bind (run row23860Orientation.signs 5 0x94b04051b96054b1b051))).map Grid.toRows)
private def box23860_11_gram37_run0 : Option (Grid 12) := box23860_11_gram37_run0Rows.map Grid.ofRows
private theorem box23860_11_gram37_run0_eq : (box23860_11_gram31_right.bind (run row23860Orientation.signs 5 0x94b04051b96054b1b051)) = box23860_11_gram37_run0 := by decide +kernel

private theorem box23860_11_gram37_run : box23860_11_gram31_right.bind (run row23860Orientation.signs 5 0x94b04051b96054b1b051) = box23860_11_gram37_run0 :=
  box23860_11_gram37_run0_eq

private def box23860_11_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_11_gram37_run0 0 0 0 5 (195711877972603) false).map Grid.toRows)
private def box23860_11_gram37_left : Option (Grid 12) := box23860_11_gram37_leftRows.map Grid.ofRows
private theorem box23860_11_gram37_left_eq : splitChild? row23860Orientation.signs box23860_11_gram37_run0 0 0 0 5 (195711877972603) false = box23860_11_gram37_left := by decide +kernel

private def box23860_11_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_11_gram37_run0 0 0 0 5 (195711877972603) true).map Grid.toRows)
private def box23860_11_gram37_right : Option (Grid 12) := box23860_11_gram37_rightRows.map Grid.ofRows
private theorem box23860_11_gram37_right_eq : splitChild? row23860Orientation.signs box23860_11_gram37_run0 0 0 0 5 (195711877972603) true = box23860_11_gram37_right := by decide +kernel

private def box23860_11_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_11_gram37_left.bind (run row23860Orientation.signs 32 0x90a440939043a07294a0943043a9a37590a4a543a243a0727532a3957385a375a543a24375327385a5b4a3944253705375329541953194b091b0b96032107385605270324351b05140512150654095305310))).map Grid.toRows)
private def box23860_11_gram38_run0 : Option (Grid 12) := box23860_11_gram38_run0Rows.map Grid.ofRows
private theorem box23860_11_gram38_run0_eq : (box23860_11_gram37_left.bind (run row23860Orientation.signs 32 0x90a440939043a07294a0943043a9a37590a4a543a243a0727532a3957385a375a543a24375327385a5b4a3944253705375329541953194b091b0b96032107385605270324351b05140512150654095305310)) = box23860_11_gram38_run0 := by decide +kernel

private def box23860_11_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_11_gram38_run0.bind (run row23860Orientation.signs 9 0x90a440939043a07294a0943043a9a37590a4))).map Grid.toRows)
private def box23860_11_gram38_run32 : Option (Grid 12) := box23860_11_gram38_run32Rows.map Grid.ofRows
private theorem box23860_11_gram38_run32_eq : (box23860_11_gram38_run0.bind (run row23860Orientation.signs 9 0x90a440939043a07294a0943043a9a37590a4)) = box23860_11_gram38_run32 := by decide +kernel

private theorem box23860_11_gram38_run : box23860_11_gram37_left.bind (run row23860Orientation.signs 41 0x90a440939043a07294a0943043a9a37590a4a543a243a0727532a3957385a375a543a24375327385a5b4a3944253705375329541953194b091b0b96032107385605270324351b05140512150654095305310) = box23860_11_gram38_run32 :=
  run_from_eq row23860Orientation.signs 32 9 0x90a440939043a07294a0943043a9a37590a4a543a243a0727532a3957385a375a543a24375327385a5b4a3944253705375329541953194b091b0b96032107385605270324351b05140512150654095305310 box23860_11_gram38_run0_eq (box23860_11_gram38_run32_eq)

def box23860_11_gram38 : Tree 12 := .close 41 0x90a440939043a07294a0943043a9a37590a4a543a243a0727532a3957385a375a543a24375327385a5b4a3944253705375329541953194b091b0b96032107385605270324351b05140512150654095305310
private theorem box23860_11_gram38_checked : box23860_11_gram38.checkToFrom row23860Orientation.signs (fun _ => false) box23860_11_gram37_left = true :=
  Tree.checkToFrom_close_eq box23860_11_gram38_run (by decide +kernel)

private def box23860_11_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_11_gram37_right.bind (run row23860Orientation.signs 32 0xa59895a7a587958798a597a5a8959785a875a5439543a532954191b094a0a3b9a0b9a39590a4a543a0727032ba403210a395a375ba64a0542153a543a243a072a39498b34253a2437032a541954194b064b091b0b96032107385a39442532153b3514351b0514051215095305310))).map Grid.toRows)
private def box23860_11_gram39_run0 : Option (Grid 12) := box23860_11_gram39_run0Rows.map Grid.ofRows
private theorem box23860_11_gram39_run0_eq : (box23860_11_gram37_right.bind (run row23860Orientation.signs 32 0xa59895a7a587958798a597a5a8959785a875a5439543a532954191b094a0a3b9a0b9a39590a4a543a0727032ba403210a395a375ba64a0542153a543a243a072a39498b34253a2437032a541954194b064b091b0b96032107385a39442532153b3514351b0514051215095305310)) = box23860_11_gram39_run0 := by decide +kernel

private def box23860_11_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_11_gram39_run0.bind (run row23860Orientation.signs 23 0xa59895a7a587958798a597a5a8959785a875a5439543a532954191b094a0a3b9a0b9a39590a4a543a0727032ba40))).map Grid.toRows)
private def box23860_11_gram39_run32 : Option (Grid 12) := box23860_11_gram39_run32Rows.map Grid.ofRows
private theorem box23860_11_gram39_run32_eq : (box23860_11_gram39_run0.bind (run row23860Orientation.signs 23 0xa59895a7a587958798a597a5a8959785a875a5439543a532954191b094a0a3b9a0b9a39590a4a543a0727032ba40)) = box23860_11_gram39_run32 := by decide +kernel

private theorem box23860_11_gram39_run : box23860_11_gram37_right.bind (run row23860Orientation.signs 55 0xa59895a7a587958798a597a5a8959785a875a5439543a532954191b094a0a3b9a0b9a39590a4a543a0727032ba403210a395a375ba64a0542153a543a243a072a39498b34253a2437032a541954194b064b091b0b96032107385a39442532153b3514351b0514051215095305310) = box23860_11_gram39_run32 :=
  run_from_eq row23860Orientation.signs 32 23 0xa59895a7a587958798a597a5a8959785a875a5439543a532954191b094a0a3b9a0b9a39590a4a543a0727032ba403210a395a375ba64a0542153a543a243a072a39498b34253a2437032a541954194b064b091b0b96032107385a39442532153b3514351b0514051215095305310 box23860_11_gram39_run0_eq (box23860_11_gram39_run32_eq)

def box23860_11_gram39 : Tree 12 := .close 55 0xa59895a7a587958798a597a5a8959785a875a5439543a532954191b094a0a3b9a0b9a39590a4a543a0727032ba403210a395a375ba64a0542153a543a243a072a39498b34253a2437032a541954194b064b091b0b96032107385a39442532153b3514351b0514051215095305310
private theorem box23860_11_gram39_checked : box23860_11_gram39.checkToFrom row23860Orientation.signs (fun _ => false) box23860_11_gram37_right = true :=
  Tree.checkToFrom_close_eq box23860_11_gram39_run (by decide +kernel)

def box23860_11_gram37 : Tree 12 := .split 5 0x94b04051b96054b1b051 0 5 (195711877972603) box23860_11_gram38 box23860_11_gram39
private theorem box23860_11_gram37_checked : box23860_11_gram37.checkToFrom row23860Orientation.signs (fun _ => false) box23860_11_gram31_right = true :=
  Tree.checkToFrom_split_eq box23860_11_gram37_run box23860_11_gram37_left_eq box23860_11_gram37_right_eq box23860_11_gram38_checked box23860_11_gram39_checked

def box23860_11_gram31 : Tree 12 := .split 0 0x0 1 11 (101108986783525) box23860_11_gram32 box23860_11_gram37
private theorem box23860_11_gram31_checked : box23860_11_gram31.checkToFrom row23860Orientation.signs (fun _ => false) box23860_11_gram25_right = true :=
  Tree.checkToFrom_split_eq box23860_11_gram31_run box23860_11_gram31_left_eq box23860_11_gram31_right_eq box23860_11_gram32_checked box23860_11_gram37_checked

def box23860_11_gram25 : Tree 12 := .split 1 0x54b1 0 5 (185419257365096) box23860_11_gram26 box23860_11_gram31
theorem box23860_11_gram25_checked : box23860_11_gram25.checkToFrom row23860Orientation.signs (fun _ => false) box23860_11_gram7_right = true :=
  Tree.checkToFrom_split_eq box23860_11_gram25_run box23860_11_gram25_left_eq box23860_11_gram25_right_eq box23860_11_gram26_checked box23860_11_gram31_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
