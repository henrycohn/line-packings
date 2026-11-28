module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box12.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box12.Bounds

/-! # Gram checks for row 17503 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_12_gram2141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2115_right.bind (run row17503Orientation.signs 8 0x938191a4918393814381a94191a49183))).map Grid.toRows)
private def box17503_12_gram2141_run0 : Option (Grid 11) := box17503_12_gram2141_run0Rows.map Grid.ofRows
private theorem box17503_12_gram2141_run0_eq : (box17503_12_gram2115_right.bind (run row17503Orientation.signs 8 0x938191a4918393814381a94191a49183)) = box17503_12_gram2141_run0 := by decide +kernel

private theorem box17503_12_gram2141_run : box17503_12_gram2115_right.bind (run row17503Orientation.signs 8 0x938191a4918393814381a94191a49183) = box17503_12_gram2141_run0 :=
  box17503_12_gram2141_run0_eq

private def box17503_12_gram2141_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram2141_run0 0 0 8 10 (-13398837472053) false).map Grid.toRows)
private def box17503_12_gram2141_left : Option (Grid 11) := box17503_12_gram2141_leftRows.map Grid.ofRows
private theorem box17503_12_gram2141_left_eq : splitChild? row17503Orientation.signs box17503_12_gram2141_run0 0 0 8 10 (-13398837472053) false = box17503_12_gram2141_left := by decide +kernel

private def box17503_12_gram2141_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram2141_run0 0 0 8 10 (-13398837472053) true).map Grid.toRows)
private def box17503_12_gram2141_right : Option (Grid 11) := box17503_12_gram2141_rightRows.map Grid.ofRows
private theorem box17503_12_gram2141_right_eq : splitChild? row17503Orientation.signs box17503_12_gram2141_run0 0 0 8 10 (-13398837472053) true = box17503_12_gram2141_right := by decide +kernel

private def box17503_12_gram2142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2141_left.bind (run row17503Orientation.signs 8 0x91a4918393a8a941918393a851a454a1a94195a851a891a49183a941))).map Grid.toRows)
private def box17503_12_gram2142_run0 : Option (Grid 11) := box17503_12_gram2142_run0Rows.map Grid.ofRows
private theorem box17503_12_gram2142_run0_eq : (box17503_12_gram2141_left.bind (run row17503Orientation.signs 8 0x91a4918393a8a941918393a851a454a1a94195a851a891a49183a941)) = box17503_12_gram2142_run0 := by decide +kernel

private def box17503_12_gram2142_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2142_run0.bind (run row17503Orientation.signs 6 0x91a4918393a8a941918393a8))).map Grid.toRows)
private def box17503_12_gram2142_run8 : Option (Grid 11) := box17503_12_gram2142_run8Rows.map Grid.ofRows
private theorem box17503_12_gram2142_run8_eq : (box17503_12_gram2142_run0.bind (run row17503Orientation.signs 6 0x91a4918393a8a941918393a8)) = box17503_12_gram2142_run8 := by decide +kernel

private theorem box17503_12_gram2142_run : box17503_12_gram2141_left.bind (run row17503Orientation.signs 14 0x91a4918393a8a941918393a851a454a1a94195a851a891a49183a941) = box17503_12_gram2142_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x91a4918393a8a941918393a851a454a1a94195a851a891a49183a941 box17503_12_gram2142_run0_eq (box17503_12_gram2142_run8_eq)

private def box17503_12_gram2142_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram2142_run8 0 0 1 10 (162524551325042) false).map Grid.toRows)
private def box17503_12_gram2142_left : Option (Grid 11) := box17503_12_gram2142_leftRows.map Grid.ofRows
private theorem box17503_12_gram2142_left_eq : splitChild? row17503Orientation.signs box17503_12_gram2142_run8 0 0 1 10 (162524551325042) false = box17503_12_gram2142_left := by decide +kernel

private def box17503_12_gram2142_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram2142_run8 0 0 1 10 (162524551325042) true).map Grid.toRows)
private def box17503_12_gram2142_right : Option (Grid 11) := box17503_12_gram2142_rightRows.map Grid.ofRows
private theorem box17503_12_gram2142_right_eq : splitChild? row17503Orientation.signs box17503_12_gram2142_run8 0 0 1 10 (162524551325042) true = box17503_12_gram2142_right := by decide +kernel

private def box17503_12_gram2143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2142_left.bind (run row17503Orientation.signs 8 0x503193a884a551a454a1a94153a851a8))).map Grid.toRows)
private def box17503_12_gram2143_run0 : Option (Grid 11) := box17503_12_gram2143_run0Rows.map Grid.ofRows
private theorem box17503_12_gram2143_run0_eq : (box17503_12_gram2142_left.bind (run row17503Orientation.signs 8 0x503193a884a551a454a1a94153a851a8)) = box17503_12_gram2143_run0 := by decide +kernel

private theorem box17503_12_gram2143_run : box17503_12_gram2142_left.bind (run row17503Orientation.signs 8 0x503193a884a551a454a1a94153a851a8) = box17503_12_gram2143_run0 :=
  box17503_12_gram2143_run0_eq

private def box17503_12_gram2143_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram2143_run0 0 0 1 8 (187740317091245) false).map Grid.toRows)
private def box17503_12_gram2143_left : Option (Grid 11) := box17503_12_gram2143_leftRows.map Grid.ofRows
private theorem box17503_12_gram2143_left_eq : splitChild? row17503Orientation.signs box17503_12_gram2143_run0 0 0 1 8 (187740317091245) false = box17503_12_gram2143_left := by decide +kernel

private def box17503_12_gram2143_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram2143_run0 0 0 1 8 (187740317091245) true).map Grid.toRows)
private def box17503_12_gram2143_right : Option (Grid 11) := box17503_12_gram2143_rightRows.map Grid.ofRows
private theorem box17503_12_gram2143_right_eq : splitChild? row17503Orientation.signs box17503_12_gram2143_run0 0 0 1 8 (187740317091245) true = box17503_12_gram2143_right := by decide +kernel

private def box17503_12_gram2144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2143_left.bind (run row17503Orientation.signs 4 0x4381508190318031))).map Grid.toRows)
private def box17503_12_gram2144_run0 : Option (Grid 11) := box17503_12_gram2144_run0Rows.map Grid.ofRows
private theorem box17503_12_gram2144_run0_eq : (box17503_12_gram2143_left.bind (run row17503Orientation.signs 4 0x4381508190318031)) = box17503_12_gram2144_run0 := by decide +kernel

private theorem box17503_12_gram2144_run : box17503_12_gram2143_left.bind (run row17503Orientation.signs 4 0x4381508190318031) = box17503_12_gram2144_run0 :=
  box17503_12_gram2144_run0_eq

private def box17503_12_gram2144_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram2144_run0 0 0 8 10 (-19612408882595) false).map Grid.toRows)
private def box17503_12_gram2144_left : Option (Grid 11) := box17503_12_gram2144_leftRows.map Grid.ofRows
private theorem box17503_12_gram2144_left_eq : splitChild? row17503Orientation.signs box17503_12_gram2144_run0 0 0 8 10 (-19612408882595) false = box17503_12_gram2144_left := by decide +kernel

private def box17503_12_gram2144_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram2144_run0 0 0 8 10 (-19612408882595) true).map Grid.toRows)
private def box17503_12_gram2144_right : Option (Grid 11) := box17503_12_gram2144_rightRows.map Grid.ofRows
private theorem box17503_12_gram2144_right_eq : splitChild? row17503Orientation.signs box17503_12_gram2144_run0 0 0 8 10 (-19612408882595) true = box17503_12_gram2144_right := by decide +kernel

private def box17503_12_gram2145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2144_left.bind (run row17503Orientation.signs 8 0x51a4918354a182a093a8a9434381a25195a853a851a884a1a381a081))).map Grid.toRows)
private def box17503_12_gram2145_run0 : Option (Grid 11) := box17503_12_gram2145_run0Rows.map Grid.ofRows
private theorem box17503_12_gram2145_run0_eq : (box17503_12_gram2144_left.bind (run row17503Orientation.signs 8 0x51a4918354a182a093a8a9434381a25195a853a851a884a1a381a081)) = box17503_12_gram2145_run0 := by decide +kernel

private def box17503_12_gram2145_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2145_run0.bind (run row17503Orientation.signs 6 0x51a4918354a182a093a8a943))).map Grid.toRows)
private def box17503_12_gram2145_run8 : Option (Grid 11) := box17503_12_gram2145_run8Rows.map Grid.ofRows
private theorem box17503_12_gram2145_run8_eq : (box17503_12_gram2145_run0.bind (run row17503Orientation.signs 6 0x51a4918354a182a093a8a943)) = box17503_12_gram2145_run8 := by decide +kernel

private theorem box17503_12_gram2145_run : box17503_12_gram2144_left.bind (run row17503Orientation.signs 14 0x51a4918354a182a093a8a9434381a25195a853a851a884a1a381a081) = box17503_12_gram2145_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x51a4918354a182a093a8a9434381a25195a853a851a884a1a381a081 box17503_12_gram2145_run0_eq (box17503_12_gram2145_run8_eq)

private def box17503_12_gram2145_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram2145_run8 0 0 1 10 (156310979914501) false).map Grid.toRows)
private def box17503_12_gram2145_left : Option (Grid 11) := box17503_12_gram2145_leftRows.map Grid.ofRows
private theorem box17503_12_gram2145_left_eq : splitChild? row17503Orientation.signs box17503_12_gram2145_run8 0 0 1 10 (156310979914501) false = box17503_12_gram2145_left := by decide +kernel

private def box17503_12_gram2145_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram2145_run8 0 0 1 10 (156310979914501) true).map Grid.toRows)
private def box17503_12_gram2145_right : Option (Grid 11) := box17503_12_gram2145_rightRows.map Grid.ofRows
private theorem box17503_12_gram2145_right_eq : splitChild? row17503Orientation.signs box17503_12_gram2145_run8 0 0 1 10 (156310979914501) true = box17503_12_gram2145_right := by decide +kernel

private def box17503_12_gram2146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2145_left.bind (run row17503Orientation.signs 8 0x905290a150a1a04192a0a0984098a94390524381a25192519541215051a890a850a8928551a49184a943954384a154a1a381a081))).map Grid.toRows)
private def box17503_12_gram2146_run0 : Option (Grid 11) := box17503_12_gram2146_run0Rows.map Grid.ofRows
private theorem box17503_12_gram2146_run0_eq : (box17503_12_gram2145_left.bind (run row17503Orientation.signs 8 0x905290a150a1a04192a0a0984098a94390524381a25192519541215051a890a850a8928551a49184a943954384a154a1a381a081)) = box17503_12_gram2146_run0 := by decide +kernel

private def box17503_12_gram2146_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2146_run0.bind (run row17503Orientation.signs 8 0x905290a150a1a04192a0a0984098a94390524381a25192519541215051a890a850a89285))).map Grid.toRows)
private def box17503_12_gram2146_run8 : Option (Grid 11) := box17503_12_gram2146_run8Rows.map Grid.ofRows
private theorem box17503_12_gram2146_run8_eq : (box17503_12_gram2146_run0.bind (run row17503Orientation.signs 8 0x905290a150a1a04192a0a0984098a94390524381a25192519541215051a890a850a89285)) = box17503_12_gram2146_run8 := by decide +kernel

private def box17503_12_gram2146_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2146_run8.bind (run row17503Orientation.signs 8 0x905290a150a1a04192a0a0984098a94390524381))).map Grid.toRows)
private def box17503_12_gram2146_run16 : Option (Grid 11) := box17503_12_gram2146_run16Rows.map Grid.ofRows
private theorem box17503_12_gram2146_run16_eq : (box17503_12_gram2146_run8.bind (run row17503Orientation.signs 8 0x905290a150a1a04192a0a0984098a94390524381)) = box17503_12_gram2146_run16 := by decide +kernel

private def box17503_12_gram2146_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2146_run16.bind (run row17503Orientation.signs 2 0x905290a1))).map Grid.toRows)
private def box17503_12_gram2146_run24 : Option (Grid 11) := box17503_12_gram2146_run24Rows.map Grid.ofRows
private theorem box17503_12_gram2146_run24_eq : (box17503_12_gram2146_run16.bind (run row17503Orientation.signs 2 0x905290a1)) = box17503_12_gram2146_run24 := by decide +kernel

private theorem box17503_12_gram2146_run : box17503_12_gram2145_left.bind (run row17503Orientation.signs 26 0x905290a150a1a04192a0a0984098a94390524381a25192519541215051a890a850a8928551a49184a943954384a154a1a381a081) = box17503_12_gram2146_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x905290a150a1a04192a0a0984098a94390524381a25192519541215051a890a850a8928551a49184a943954384a154a1a381a081 box17503_12_gram2146_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x905290a150a1a04192a0a0984098a94390524381a25192519541215051a890a850a89285 box17503_12_gram2146_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x905290a150a1a04192a0a0984098a94390524381 box17503_12_gram2146_run16_eq (box17503_12_gram2146_run24_eq)))

def box17503_12_gram2146 : Tree 11 := .close 26 0x905290a150a1a04192a0a0984098a94390524381a25192519541215051a890a850a8928551a49184a943954384a154a1a381a081
private theorem box17503_12_gram2146_checked : box17503_12_gram2146.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram2145_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram2146_run (by decide +kernel)

private def box17503_12_gram2147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2145_right.bind (run row17503Orientation.signs 8 0x841040988094409390524381508143519251405195415031215093a853a851a850a8928551a49184a943954384a154a1a381a081))).map Grid.toRows)
private def box17503_12_gram2147_run0 : Option (Grid 11) := box17503_12_gram2147_run0Rows.map Grid.ofRows
private theorem box17503_12_gram2147_run0_eq : (box17503_12_gram2145_right.bind (run row17503Orientation.signs 8 0x841040988094409390524381508143519251405195415031215093a853a851a850a8928551a49184a943954384a154a1a381a081)) = box17503_12_gram2147_run0 := by decide +kernel

private def box17503_12_gram2147_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2147_run0.bind (run row17503Orientation.signs 8 0x841040988094409390524381508143519251405195415031215093a853a851a850a89285))).map Grid.toRows)
private def box17503_12_gram2147_run8 : Option (Grid 11) := box17503_12_gram2147_run8Rows.map Grid.ofRows
private theorem box17503_12_gram2147_run8_eq : (box17503_12_gram2147_run0.bind (run row17503Orientation.signs 8 0x841040988094409390524381508143519251405195415031215093a853a851a850a89285)) = box17503_12_gram2147_run8 := by decide +kernel

private def box17503_12_gram2147_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2147_run8.bind (run row17503Orientation.signs 8 0x8410409880944093905243815081435192514051))).map Grid.toRows)
private def box17503_12_gram2147_run16 : Option (Grid 11) := box17503_12_gram2147_run16Rows.map Grid.ofRows
private theorem box17503_12_gram2147_run16_eq : (box17503_12_gram2147_run8.bind (run row17503Orientation.signs 8 0x8410409880944093905243815081435192514051)) = box17503_12_gram2147_run16 := by decide +kernel

private def box17503_12_gram2147_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2147_run16.bind (run row17503Orientation.signs 2 0x84104098))).map Grid.toRows)
private def box17503_12_gram2147_run24 : Option (Grid 11) := box17503_12_gram2147_run24Rows.map Grid.ofRows
private theorem box17503_12_gram2147_run24_eq : (box17503_12_gram2147_run16.bind (run row17503Orientation.signs 2 0x84104098)) = box17503_12_gram2147_run24 := by decide +kernel

private theorem box17503_12_gram2147_run : box17503_12_gram2145_right.bind (run row17503Orientation.signs 26 0x841040988094409390524381508143519251405195415031215093a853a851a850a8928551a49184a943954384a154a1a381a081) = box17503_12_gram2147_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x841040988094409390524381508143519251405195415031215093a853a851a850a8928551a49184a943954384a154a1a381a081 box17503_12_gram2147_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x841040988094409390524381508143519251405195415031215093a853a851a850a89285 box17503_12_gram2147_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x8410409880944093905243815081435192514051 box17503_12_gram2147_run16_eq (box17503_12_gram2147_run24_eq)))

def box17503_12_gram2147 : Tree 11 := .close 26 0x841040988094409390524381508143519251405195415031215093a853a851a850a8928551a49184a943954384a154a1a381a081
private theorem box17503_12_gram2147_checked : box17503_12_gram2147.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram2145_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram2147_run (by decide +kernel)

def box17503_12_gram2145 : Tree 11 := .split 14 0x51a4918354a182a093a8a9434381a25195a853a851a884a1a381a081 1 10 (156310979914501) box17503_12_gram2146 box17503_12_gram2147
private theorem box17503_12_gram2145_checked : box17503_12_gram2145.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram2144_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram2145_run box17503_12_gram2145_left_eq box17503_12_gram2145_right_eq box17503_12_gram2146_checked box17503_12_gram2147_checked

private def box17503_12_gram2148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2144_right.bind (run row17503Orientation.signs 8 0x90844093905250a1438140519541a0418490958091809130409850929052508140519541928551a454a1954191a890a882a551a49183a94354a1a251215095a893a851a850a8a94384a1a381a081))).map Grid.toRows)
private def box17503_12_gram2148_run0 : Option (Grid 11) := box17503_12_gram2148_run0Rows.map Grid.ofRows
private theorem box17503_12_gram2148_run0_eq : (box17503_12_gram2144_right.bind (run row17503Orientation.signs 8 0x90844093905250a1438140519541a0418490958091809130409850929052508140519541928551a454a1954191a890a882a551a49183a94354a1a251215095a893a851a850a8a94384a1a381a081)) = box17503_12_gram2148_run0 := by decide +kernel

private def box17503_12_gram2148_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2148_run0.bind (run row17503Orientation.signs 8 0x90844093905250a1438140519541a0418490958091809130409850929052508140519541928551a454a1954191a890a882a551a49183a94354a1a2512150))).map Grid.toRows)
private def box17503_12_gram2148_run8 : Option (Grid 11) := box17503_12_gram2148_run8Rows.map Grid.ofRows
private theorem box17503_12_gram2148_run8_eq : (box17503_12_gram2148_run0.bind (run row17503Orientation.signs 8 0x90844093905250a1438140519541a0418490958091809130409850929052508140519541928551a454a1954191a890a882a551a49183a94354a1a2512150)) = box17503_12_gram2148_run8 := by decide +kernel

private def box17503_12_gram2148_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2148_run8.bind (run row17503Orientation.signs 8 0x90844093905250a1438140519541a0418490958091809130409850929052508140519541928551a454a1954191a8))).map Grid.toRows)
private def box17503_12_gram2148_run16 : Option (Grid 11) := box17503_12_gram2148_run16Rows.map Grid.ofRows
private theorem box17503_12_gram2148_run16_eq : (box17503_12_gram2148_run8.bind (run row17503Orientation.signs 8 0x90844093905250a1438140519541a0418490958091809130409850929052508140519541928551a454a1954191a8)) = box17503_12_gram2148_run16 := by decide +kernel

private def box17503_12_gram2148_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2148_run16.bind (run row17503Orientation.signs 8 0x90844093905250a1438140519541a0418490958091809130409850929052))).map Grid.toRows)
private def box17503_12_gram2148_run24 : Option (Grid 11) := box17503_12_gram2148_run24Rows.map Grid.ofRows
private theorem box17503_12_gram2148_run24_eq : (box17503_12_gram2148_run16.bind (run row17503Orientation.signs 8 0x90844093905250a1438140519541a0418490958091809130409850929052)) = box17503_12_gram2148_run24 := by decide +kernel

private def box17503_12_gram2148_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2148_run24.bind (run row17503Orientation.signs 7 0x90844093905250a1438140519541))).map Grid.toRows)
private def box17503_12_gram2148_run32 : Option (Grid 11) := box17503_12_gram2148_run32Rows.map Grid.ofRows
private theorem box17503_12_gram2148_run32_eq : (box17503_12_gram2148_run24.bind (run row17503Orientation.signs 7 0x90844093905250a1438140519541)) = box17503_12_gram2148_run32 := by decide +kernel

private theorem box17503_12_gram2148_run : box17503_12_gram2144_right.bind (run row17503Orientation.signs 39 0x90844093905250a1438140519541a0418490958091809130409850929052508140519541928551a454a1954191a890a882a551a49183a94354a1a251215095a893a851a850a8a94384a1a381a081) = box17503_12_gram2148_run32 :=
  run_from_eq row17503Orientation.signs 8 31 0x90844093905250a1438140519541a0418490958091809130409850929052508140519541928551a454a1954191a890a882a551a49183a94354a1a251215095a893a851a850a8a94384a1a381a081 box17503_12_gram2148_run0_eq (run_from_eq row17503Orientation.signs 8 23 0x90844093905250a1438140519541a0418490958091809130409850929052508140519541928551a454a1954191a890a882a551a49183a94354a1a2512150 box17503_12_gram2148_run8_eq (run_from_eq row17503Orientation.signs 8 15 0x90844093905250a1438140519541a0418490958091809130409850929052508140519541928551a454a1954191a8 box17503_12_gram2148_run16_eq (run_from_eq row17503Orientation.signs 8 7 0x90844093905250a1438140519541a0418490958091809130409850929052 box17503_12_gram2148_run24_eq (box17503_12_gram2148_run32_eq))))

def box17503_12_gram2148 : Tree 11 := .close 39 0x90844093905250a1438140519541a0418490958091809130409850929052508140519541928551a454a1954191a890a882a551a49183a94354a1a251215095a893a851a850a8a94384a1a381a081
private theorem box17503_12_gram2148_checked : box17503_12_gram2148.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram2144_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram2148_run (by decide +kernel)

def box17503_12_gram2144 : Tree 11 := .split 4 0x4381508190318031 8 10 (-19612408882595) box17503_12_gram2145 box17503_12_gram2148
private theorem box17503_12_gram2144_checked : box17503_12_gram2144.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram2143_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram2144_run box17503_12_gram2144_left_eq box17503_12_gram2144_right_eq box17503_12_gram2145_checked box17503_12_gram2148_checked

private def box17503_12_gram2149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2143_right.bind (run row17503Orientation.signs 8 0xa291a2519251a941a921a980914021309520321095a892a890a8a298409884a582a591a451a43294a9439543905254a192a143818451a25182514251a05140515031215093a851a891a49183a9439543a381538143815081845190318031))).map Grid.toRows)
private def box17503_12_gram2149_run0 : Option (Grid 11) := box17503_12_gram2149_run0Rows.map Grid.ofRows
private theorem box17503_12_gram2149_run0_eq : (box17503_12_gram2143_right.bind (run row17503Orientation.signs 8 0xa291a2519251a941a921a980914021309520321095a892a890a8a298409884a582a591a451a43294a9439543905254a192a143818451a25182514251a05140515031215093a851a891a49183a9439543a381538143815081845190318031)) = box17503_12_gram2149_run0 := by decide +kernel

private def box17503_12_gram2149_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2149_run0.bind (run row17503Orientation.signs 8 0xa291a2519251a941a921a980914021309520321095a892a890a8a298409884a582a591a451a43294a9439543905254a192a143818451a25182514251a05140515031215093a851a891a49183a943))).map Grid.toRows)
private def box17503_12_gram2149_run8 : Option (Grid 11) := box17503_12_gram2149_run8Rows.map Grid.ofRows
private theorem box17503_12_gram2149_run8_eq : (box17503_12_gram2149_run0.bind (run row17503Orientation.signs 8 0xa291a2519251a941a921a980914021309520321095a892a890a8a298409884a582a591a451a43294a9439543905254a192a143818451a25182514251a05140515031215093a851a891a49183a943)) = box17503_12_gram2149_run8 := by decide +kernel

private def box17503_12_gram2149_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2149_run8.bind (run row17503Orientation.signs 8 0xa291a2519251a941a921a980914021309520321095a892a890a8a298409884a582a591a451a43294a9439543905254a192a143818451a25182514251a051))).map Grid.toRows)
private def box17503_12_gram2149_run16 : Option (Grid 11) := box17503_12_gram2149_run16Rows.map Grid.ofRows
private theorem box17503_12_gram2149_run16_eq : (box17503_12_gram2149_run8.bind (run row17503Orientation.signs 8 0xa291a2519251a941a921a980914021309520321095a892a890a8a298409884a582a591a451a43294a9439543905254a192a143818451a25182514251a051)) = box17503_12_gram2149_run16 := by decide +kernel

private def box17503_12_gram2149_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2149_run16.bind (run row17503Orientation.signs 8 0xa291a2519251a941a921a980914021309520321095a892a890a8a298409884a582a591a451a43294a94395439052))).map Grid.toRows)
private def box17503_12_gram2149_run24 : Option (Grid 11) := box17503_12_gram2149_run24Rows.map Grid.ofRows
private theorem box17503_12_gram2149_run24_eq : (box17503_12_gram2149_run16.bind (run row17503Orientation.signs 8 0xa291a2519251a941a921a980914021309520321095a892a890a8a298409884a582a591a451a43294a94395439052)) = box17503_12_gram2149_run24 := by decide +kernel

private def box17503_12_gram2149_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2149_run24.bind (run row17503Orientation.signs 8 0xa291a2519251a941a921a980914021309520321095a892a890a8a2984098))).map Grid.toRows)
private def box17503_12_gram2149_run32 : Option (Grid 11) := box17503_12_gram2149_run32Rows.map Grid.ofRows
private theorem box17503_12_gram2149_run32_eq : (box17503_12_gram2149_run24.bind (run row17503Orientation.signs 8 0xa291a2519251a941a921a980914021309520321095a892a890a8a2984098)) = box17503_12_gram2149_run32 := by decide +kernel

private def box17503_12_gram2149_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2149_run32.bind (run row17503Orientation.signs 7 0xa291a2519251a941a921a9809140))).map Grid.toRows)
private def box17503_12_gram2149_run40 : Option (Grid 11) := box17503_12_gram2149_run40Rows.map Grid.ofRows
private theorem box17503_12_gram2149_run40_eq : (box17503_12_gram2149_run32.bind (run row17503Orientation.signs 7 0xa291a2519251a941a921a9809140)) = box17503_12_gram2149_run40 := by decide +kernel

private theorem box17503_12_gram2149_run : box17503_12_gram2143_right.bind (run row17503Orientation.signs 47 0xa291a2519251a941a921a980914021309520321095a892a890a8a298409884a582a591a451a43294a9439543905254a192a143818451a25182514251a05140515031215093a851a891a49183a9439543a381538143815081845190318031) = box17503_12_gram2149_run40 :=
  run_from_eq row17503Orientation.signs 8 39 0xa291a2519251a941a921a980914021309520321095a892a890a8a298409884a582a591a451a43294a9439543905254a192a143818451a25182514251a05140515031215093a851a891a49183a9439543a381538143815081845190318031 box17503_12_gram2149_run0_eq (run_from_eq row17503Orientation.signs 8 31 0xa291a2519251a941a921a980914021309520321095a892a890a8a298409884a582a591a451a43294a9439543905254a192a143818451a25182514251a05140515031215093a851a891a49183a943 box17503_12_gram2149_run8_eq (run_from_eq row17503Orientation.signs 8 23 0xa291a2519251a941a921a980914021309520321095a892a890a8a298409884a582a591a451a43294a9439543905254a192a143818451a25182514251a051 box17503_12_gram2149_run16_eq (run_from_eq row17503Orientation.signs 8 15 0xa291a2519251a941a921a980914021309520321095a892a890a8a298409884a582a591a451a43294a94395439052 box17503_12_gram2149_run24_eq (run_from_eq row17503Orientation.signs 8 7 0xa291a2519251a941a921a980914021309520321095a892a890a8a2984098 box17503_12_gram2149_run32_eq (box17503_12_gram2149_run40_eq)))))

def box17503_12_gram2149 : Tree 11 := .close 47 0xa291a2519251a941a921a980914021309520321095a892a890a8a298409884a582a591a451a43294a9439543905254a192a143818451a25182514251a05140515031215093a851a891a49183a9439543a381538143815081845190318031
private theorem box17503_12_gram2149_checked : box17503_12_gram2149.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram2143_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram2149_run (by decide +kernel)

def box17503_12_gram2143 : Tree 11 := .split 8 0x503193a884a551a454a1a94153a851a8 1 8 (187740317091245) box17503_12_gram2144 box17503_12_gram2149
private theorem box17503_12_gram2143_checked : box17503_12_gram2143.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram2142_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram2143_run box17503_12_gram2143_left_eq box17503_12_gram2143_right_eq box17503_12_gram2144_checked box17503_12_gram2149_checked

private def box17503_12_gram2150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2142_right.bind (run row17503Orientation.signs 8 0x9043905292a14351a2514051a94195415041a980913021304310321093a8409884a532949043905254a143815081845143514251a0514051a94195415031a321215093a892a882a5a28591a451a454a192a153815081a2518251a9415031215091a451a4918354a15081a9419031503193a853a851a891a451a454a1a371a941))).map Grid.toRows)
private def box17503_12_gram2150_run0 : Option (Grid 11) := box17503_12_gram2150_run0Rows.map Grid.ofRows
private theorem box17503_12_gram2150_run0_eq : (box17503_12_gram2142_right.bind (run row17503Orientation.signs 8 0x9043905292a14351a2514051a94195415041a980913021304310321093a8409884a532949043905254a143815081845143514251a0514051a94195415031a321215093a892a882a5a28591a451a454a192a153815081a2518251a9415031215091a451a4918354a15081a9419031503193a853a851a891a451a454a1a371a941)) = box17503_12_gram2150_run0 := by decide +kernel

private def box17503_12_gram2150_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2150_run0.bind (run row17503Orientation.signs 8 0x9043905292a14351a2514051a94195415041a980913021304310321093a8409884a532949043905254a143815081845143514251a0514051a94195415031a321215093a892a882a5a28591a451a454a192a153815081a2518251a9415031215091a451a4918354a15081a94190315031))).map Grid.toRows)
private def box17503_12_gram2150_run8 : Option (Grid 11) := box17503_12_gram2150_run8Rows.map Grid.ofRows
private theorem box17503_12_gram2150_run8_eq : (box17503_12_gram2150_run0.bind (run row17503Orientation.signs 8 0x9043905292a14351a2514051a94195415041a980913021304310321093a8409884a532949043905254a143815081845143514251a0514051a94195415031a321215093a892a882a5a28591a451a454a192a153815081a2518251a9415031215091a451a4918354a15081a94190315031)) = box17503_12_gram2150_run8 := by decide +kernel

private def box17503_12_gram2150_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2150_run8.bind (run row17503Orientation.signs 8 0x9043905292a14351a2514051a94195415041a980913021304310321093a8409884a532949043905254a143815081845143514251a0514051a94195415031a321215093a892a882a5a28591a451a454a192a153815081a2518251a94150312150))).map Grid.toRows)
private def box17503_12_gram2150_run16 : Option (Grid 11) := box17503_12_gram2150_run16Rows.map Grid.ofRows
private theorem box17503_12_gram2150_run16_eq : (box17503_12_gram2150_run8.bind (run row17503Orientation.signs 8 0x9043905292a14351a2514051a94195415041a980913021304310321093a8409884a532949043905254a143815081845143514251a0514051a94195415031a321215093a892a882a5a28591a451a454a192a153815081a2518251a94150312150)) = box17503_12_gram2150_run16 := by decide +kernel

private def box17503_12_gram2150_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2150_run16.bind (run row17503Orientation.signs 8 0x9043905292a14351a2514051a94195415041a980913021304310321093a8409884a532949043905254a143815081845143514251a0514051a94195415031a321215093a892a882a5a28591a451a454a1))).map Grid.toRows)
private def box17503_12_gram2150_run24 : Option (Grid 11) := box17503_12_gram2150_run24Rows.map Grid.ofRows
private theorem box17503_12_gram2150_run24_eq : (box17503_12_gram2150_run16.bind (run row17503Orientation.signs 8 0x9043905292a14351a2514051a94195415041a980913021304310321093a8409884a532949043905254a143815081845143514251a0514051a94195415031a321215093a892a882a5a28591a451a454a1)) = box17503_12_gram2150_run24 := by decide +kernel

private def box17503_12_gram2150_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2150_run24.bind (run row17503Orientation.signs 8 0x9043905292a14351a2514051a94195415041a980913021304310321093a8409884a532949043905254a143815081845143514251a0514051a94195415031a321))).map Grid.toRows)
private def box17503_12_gram2150_run32 : Option (Grid 11) := box17503_12_gram2150_run32Rows.map Grid.ofRows
private theorem box17503_12_gram2150_run32_eq : (box17503_12_gram2150_run24.bind (run row17503Orientation.signs 8 0x9043905292a14351a2514051a94195415041a980913021304310321093a8409884a532949043905254a143815081845143514251a0514051a94195415031a321)) = box17503_12_gram2150_run32 := by decide +kernel

private def box17503_12_gram2150_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2150_run32.bind (run row17503Orientation.signs 8 0x9043905292a14351a2514051a94195415041a980913021304310321093a8409884a532949043905254a1438150818451))).map Grid.toRows)
private def box17503_12_gram2150_run40 : Option (Grid 11) := box17503_12_gram2150_run40Rows.map Grid.ofRows
private theorem box17503_12_gram2150_run40_eq : (box17503_12_gram2150_run32.bind (run row17503Orientation.signs 8 0x9043905292a14351a2514051a94195415041a980913021304310321093a8409884a532949043905254a1438150818451)) = box17503_12_gram2150_run40 := by decide +kernel

private def box17503_12_gram2150_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2150_run40.bind (run row17503Orientation.signs 8 0x9043905292a14351a2514051a94195415041a980913021304310321093a84098))).map Grid.toRows)
private def box17503_12_gram2150_run48 : Option (Grid 11) := box17503_12_gram2150_run48Rows.map Grid.ofRows
private theorem box17503_12_gram2150_run48_eq : (box17503_12_gram2150_run40.bind (run row17503Orientation.signs 8 0x9043905292a14351a2514051a94195415041a980913021304310321093a84098)) = box17503_12_gram2150_run48 := by decide +kernel

private def box17503_12_gram2150_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2150_run48.bind (run row17503Orientation.signs 8 0x9043905292a14351a2514051a9419541))).map Grid.toRows)
private def box17503_12_gram2150_run56 : Option (Grid 11) := box17503_12_gram2150_run56Rows.map Grid.ofRows
private theorem box17503_12_gram2150_run56_eq : (box17503_12_gram2150_run48.bind (run row17503Orientation.signs 8 0x9043905292a14351a2514051a9419541)) = box17503_12_gram2150_run56 := by decide +kernel

private theorem box17503_12_gram2150_run : box17503_12_gram2142_right.bind (run row17503Orientation.signs 64 0x9043905292a14351a2514051a94195415041a980913021304310321093a8409884a532949043905254a143815081845143514251a0514051a94195415031a321215093a892a882a5a28591a451a454a192a153815081a2518251a9415031215091a451a4918354a15081a9419031503193a853a851a891a451a454a1a371a941) = box17503_12_gram2150_run56 :=
  run_from_eq row17503Orientation.signs 8 56 0x9043905292a14351a2514051a94195415041a980913021304310321093a8409884a532949043905254a143815081845143514251a0514051a94195415031a321215093a892a882a5a28591a451a454a192a153815081a2518251a9415031215091a451a4918354a15081a9419031503193a853a851a891a451a454a1a371a941 box17503_12_gram2150_run0_eq (run_from_eq row17503Orientation.signs 8 48 0x9043905292a14351a2514051a94195415041a980913021304310321093a8409884a532949043905254a143815081845143514251a0514051a94195415031a321215093a892a882a5a28591a451a454a192a153815081a2518251a9415031215091a451a4918354a15081a94190315031 box17503_12_gram2150_run8_eq (run_from_eq row17503Orientation.signs 8 40 0x9043905292a14351a2514051a94195415041a980913021304310321093a8409884a532949043905254a143815081845143514251a0514051a94195415031a321215093a892a882a5a28591a451a454a192a153815081a2518251a94150312150 box17503_12_gram2150_run16_eq (run_from_eq row17503Orientation.signs 8 32 0x9043905292a14351a2514051a94195415041a980913021304310321093a8409884a532949043905254a143815081845143514251a0514051a94195415031a321215093a892a882a5a28591a451a454a1 box17503_12_gram2150_run24_eq (run_from_eq row17503Orientation.signs 8 24 0x9043905292a14351a2514051a94195415041a980913021304310321093a8409884a532949043905254a143815081845143514251a0514051a94195415031a321 box17503_12_gram2150_run32_eq (run_from_eq row17503Orientation.signs 8 16 0x9043905292a14351a2514051a94195415041a980913021304310321093a8409884a532949043905254a1438150818451 box17503_12_gram2150_run40_eq (run_from_eq row17503Orientation.signs 8 8 0x9043905292a14351a2514051a94195415041a980913021304310321093a84098 box17503_12_gram2150_run48_eq (box17503_12_gram2150_run56_eq)))))))

def box17503_12_gram2150 : Tree 11 := .close 64 0x9043905292a14351a2514051a94195415041a980913021304310321093a8409884a532949043905254a143815081845143514251a0514051a94195415031a321215093a892a882a5a28591a451a454a192a153815081a2518251a9415031215091a451a4918354a15081a9419031503193a853a851a891a451a454a1a371a941
private theorem box17503_12_gram2150_checked : box17503_12_gram2150.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram2142_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram2150_run (by decide +kernel)

def box17503_12_gram2142 : Tree 11 := .split 14 0x91a4918393a8a941918393a851a454a1a94195a851a891a49183a941 1 10 (162524551325042) box17503_12_gram2143 box17503_12_gram2150
private theorem box17503_12_gram2142_checked : box17503_12_gram2142.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram2141_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram2142_run box17503_12_gram2142_left_eq box17503_12_gram2142_right_eq box17503_12_gram2143_checked box17503_12_gram2150_checked

private def box17503_12_gram2151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2141_right.bind (run row17503Orientation.signs 8 0x93a851a8928591a451a4a154918354a1a941954193a851a884a582a591a451a4a154918354a1a371a251a941213093a851a891a451a43254a154918354a1a3714251a941213093a851a891a451a43254a154918354a1a3714251a941213093a851a891a451a43254a154918354a1a3714251a941213093a851a891a451a43254a154918354a1a3714251a941213093a851a891a451a43254a15454a1a3714251a94151a891a451a4a154918354a151a8a15454a193a851a8a15454a1a941903151a891a451a4a154918395a853a851a8))).map Grid.toRows)
private def box17503_12_gram2151_run0 : Option (Grid 11) := box17503_12_gram2151_run0Rows.map Grid.ofRows
private theorem box17503_12_gram2151_run0_eq : (box17503_12_gram2141_right.bind (run row17503Orientation.signs 8 0x93a851a8928591a451a4a154918354a1a941954193a851a884a582a591a451a4a154918354a1a371a251a941213093a851a891a451a43254a154918354a1a3714251a941213093a851a891a451a43254a154918354a1a3714251a941213093a851a891a451a43254a154918354a1a3714251a941213093a851a891a451a43254a154918354a1a3714251a941213093a851a891a451a43254a15454a1a3714251a94151a891a451a4a154918354a151a8a15454a193a851a8a15454a1a941903151a891a451a4a154918395a853a851a8)) = box17503_12_gram2151_run0 := by decide +kernel

private def box17503_12_gram2151_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2151_run0.bind (run row17503Orientation.signs 8 0x93a851a8928591a451a4a154918354a1a941954193a851a884a582a591a451a4a154918354a1a371a251a941213093a851a891a451a43254a154918354a1a3714251a941213093a851a891a451a43254a154918354a1a3714251a941213093a851a891a451a43254a154918354a1a3714251a941213093a851a891a451a43254a154918354a1a3714251a941213093a851a891a451a43254a15454a1a3714251a94151a891a451a4a154918354a151a8a15454a193a851a8a15454a1a9419031))).map Grid.toRows)
private def box17503_12_gram2151_run8 : Option (Grid 11) := box17503_12_gram2151_run8Rows.map Grid.ofRows
private theorem box17503_12_gram2151_run8_eq : (box17503_12_gram2151_run0.bind (run row17503Orientation.signs 8 0x93a851a8928591a451a4a154918354a1a941954193a851a884a582a591a451a4a154918354a1a371a251a941213093a851a891a451a43254a154918354a1a3714251a941213093a851a891a451a43254a154918354a1a3714251a941213093a851a891a451a43254a154918354a1a3714251a941213093a851a891a451a43254a154918354a1a3714251a941213093a851a891a451a43254a15454a1a3714251a94151a891a451a4a154918354a151a8a15454a193a851a8a15454a1a9419031)) = box17503_12_gram2151_run8 := by decide +kernel

private def box17503_12_gram2151_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2151_run8.bind (run row17503Orientation.signs 8 0x93a851a8928591a451a4a154918354a1a941954193a851a884a582a591a451a4a154918354a1a371a251a941213093a851a891a451a43254a154918354a1a3714251a941213093a851a891a451a43254a154918354a1a3714251a941213093a851a891a451a43254a154918354a1a3714251a941213093a851a891a451a43254a154918354a1a3714251a941213093a851a891a451a43254a15454a1a3714251a94151a891a451a4a154918354a151a8))).map Grid.toRows)
private def box17503_12_gram2151_run16 : Option (Grid 11) := box17503_12_gram2151_run16Rows.map Grid.ofRows
private theorem box17503_12_gram2151_run16_eq : (box17503_12_gram2151_run8.bind (run row17503Orientation.signs 8 0x93a851a8928591a451a4a154918354a1a941954193a851a884a582a591a451a4a154918354a1a371a251a941213093a851a891a451a43254a154918354a1a3714251a941213093a851a891a451a43254a154918354a1a3714251a941213093a851a891a451a43254a154918354a1a3714251a941213093a851a891a451a43254a154918354a1a3714251a941213093a851a891a451a43254a15454a1a3714251a94151a891a451a4a154918354a151a8)) = box17503_12_gram2151_run16 := by decide +kernel

private def box17503_12_gram2151_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2151_run16.bind (run row17503Orientation.signs 8 0x93a851a8928591a451a4a154918354a1a941954193a851a884a582a591a451a4a154918354a1a371a251a941213093a851a891a451a43254a154918354a1a3714251a941213093a851a891a451a43254a154918354a1a3714251a941213093a851a891a451a43254a154918354a1a3714251a941213093a851a891a451a43254a154918354a1a3714251a941213093a851a891a451a43254a15454a1a3714251))).map Grid.toRows)
private def box17503_12_gram2151_run24 : Option (Grid 11) := box17503_12_gram2151_run24Rows.map Grid.ofRows
private theorem box17503_12_gram2151_run24_eq : (box17503_12_gram2151_run16.bind (run row17503Orientation.signs 8 0x93a851a8928591a451a4a154918354a1a941954193a851a884a582a591a451a4a154918354a1a371a251a941213093a851a891a451a43254a154918354a1a3714251a941213093a851a891a451a43254a154918354a1a3714251a941213093a851a891a451a43254a154918354a1a3714251a941213093a851a891a451a43254a154918354a1a3714251a941213093a851a891a451a43254a15454a1a3714251)) = box17503_12_gram2151_run24 := by decide +kernel

private def box17503_12_gram2151_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2151_run24.bind (run row17503Orientation.signs 8 0x93a851a8928591a451a4a154918354a1a941954193a851a884a582a591a451a4a154918354a1a371a251a941213093a851a891a451a43254a154918354a1a3714251a941213093a851a891a451a43254a154918354a1a3714251a941213093a851a891a451a43254a154918354a1a3714251a941213093a851a891a451a43254a154918354a1a3714251a941213093a8))).map Grid.toRows)
private def box17503_12_gram2151_run32 : Option (Grid 11) := box17503_12_gram2151_run32Rows.map Grid.ofRows
private theorem box17503_12_gram2151_run32_eq : (box17503_12_gram2151_run24.bind (run row17503Orientation.signs 8 0x93a851a8928591a451a4a154918354a1a941954193a851a884a582a591a451a4a154918354a1a371a251a941213093a851a891a451a43254a154918354a1a3714251a941213093a851a891a451a43254a154918354a1a3714251a941213093a851a891a451a43254a154918354a1a3714251a941213093a851a891a451a43254a154918354a1a3714251a941213093a8)) = box17503_12_gram2151_run32 := by decide +kernel

private def box17503_12_gram2151_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2151_run32.bind (run row17503Orientation.signs 8 0x93a851a8928591a451a4a154918354a1a941954193a851a884a582a591a451a4a154918354a1a371a251a941213093a851a891a451a43254a154918354a1a3714251a941213093a851a891a451a43254a154918354a1a3714251a941213093a851a891a451a43254a154918354a1a3714251a941213093a851a891a451a43254))).map Grid.toRows)
private def box17503_12_gram2151_run40 : Option (Grid 11) := box17503_12_gram2151_run40Rows.map Grid.ofRows
private theorem box17503_12_gram2151_run40_eq : (box17503_12_gram2151_run32.bind (run row17503Orientation.signs 8 0x93a851a8928591a451a4a154918354a1a941954193a851a884a582a591a451a4a154918354a1a371a251a941213093a851a891a451a43254a154918354a1a3714251a941213093a851a891a451a43254a154918354a1a3714251a941213093a851a891a451a43254a154918354a1a3714251a941213093a851a891a451a43254)) = box17503_12_gram2151_run40 := by decide +kernel

private def box17503_12_gram2151_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2151_run40.bind (run row17503Orientation.signs 8 0x93a851a8928591a451a4a154918354a1a941954193a851a884a582a591a451a4a154918354a1a371a251a941213093a851a891a451a43254a154918354a1a3714251a941213093a851a891a451a43254a154918354a1a3714251a941213093a851a891a451a43254a154918354a1a371))).map Grid.toRows)
private def box17503_12_gram2151_run48 : Option (Grid 11) := box17503_12_gram2151_run48Rows.map Grid.ofRows
private theorem box17503_12_gram2151_run48_eq : (box17503_12_gram2151_run40.bind (run row17503Orientation.signs 8 0x93a851a8928591a451a4a154918354a1a941954193a851a884a582a591a451a4a154918354a1a371a251a941213093a851a891a451a43254a154918354a1a3714251a941213093a851a891a451a43254a154918354a1a3714251a941213093a851a891a451a43254a154918354a1a371)) = box17503_12_gram2151_run48 := by decide +kernel

private def box17503_12_gram2151_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2151_run48.bind (run row17503Orientation.signs 8 0x93a851a8928591a451a4a154918354a1a941954193a851a884a582a591a451a4a154918354a1a371a251a941213093a851a891a451a43254a154918354a1a3714251a941213093a851a891a451a43254a154918354a1a3714251a941213093a8))).map Grid.toRows)
private def box17503_12_gram2151_run56 : Option (Grid 11) := box17503_12_gram2151_run56Rows.map Grid.ofRows
private theorem box17503_12_gram2151_run56_eq : (box17503_12_gram2151_run48.bind (run row17503Orientation.signs 8 0x93a851a8928591a451a4a154918354a1a941954193a851a884a582a591a451a4a154918354a1a371a251a941213093a851a891a451a43254a154918354a1a3714251a941213093a851a891a451a43254a154918354a1a3714251a941213093a8)) = box17503_12_gram2151_run56 := by decide +kernel

private def box17503_12_gram2151_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2151_run56.bind (run row17503Orientation.signs 8 0x93a851a8928591a451a4a154918354a1a941954193a851a884a582a591a451a4a154918354a1a371a251a941213093a851a891a451a43254a154918354a1a3714251a941213093a851a891a451a43254))).map Grid.toRows)
private def box17503_12_gram2151_run64 : Option (Grid 11) := box17503_12_gram2151_run64Rows.map Grid.ofRows
private theorem box17503_12_gram2151_run64_eq : (box17503_12_gram2151_run56.bind (run row17503Orientation.signs 8 0x93a851a8928591a451a4a154918354a1a941954193a851a884a582a591a451a4a154918354a1a371a251a941213093a851a891a451a43254a154918354a1a3714251a941213093a851a891a451a43254)) = box17503_12_gram2151_run64 := by decide +kernel

private def box17503_12_gram2151_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2151_run64.bind (run row17503Orientation.signs 8 0x93a851a8928591a451a4a154918354a1a941954193a851a884a582a591a451a4a154918354a1a371a251a941213093a851a891a451a43254a154918354a1a371))).map Grid.toRows)
private def box17503_12_gram2151_run72 : Option (Grid 11) := box17503_12_gram2151_run72Rows.map Grid.ofRows
private theorem box17503_12_gram2151_run72_eq : (box17503_12_gram2151_run64.bind (run row17503Orientation.signs 8 0x93a851a8928591a451a4a154918354a1a941954193a851a884a582a591a451a4a154918354a1a371a251a941213093a851a891a451a43254a154918354a1a371)) = box17503_12_gram2151_run72 := by decide +kernel

private def box17503_12_gram2151_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2151_run72.bind (run row17503Orientation.signs 8 0x93a851a8928591a451a4a154918354a1a941954193a851a884a582a591a451a4a154918354a1a371a251a941213093a8))).map Grid.toRows)
private def box17503_12_gram2151_run80 : Option (Grid 11) := box17503_12_gram2151_run80Rows.map Grid.ofRows
private theorem box17503_12_gram2151_run80_eq : (box17503_12_gram2151_run72.bind (run row17503Orientation.signs 8 0x93a851a8928591a451a4a154918354a1a941954193a851a884a582a591a451a4a154918354a1a371a251a941213093a8)) = box17503_12_gram2151_run80 := by decide +kernel

private def box17503_12_gram2151_run88Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2151_run80.bind (run row17503Orientation.signs 8 0x93a851a8928591a451a4a154918354a1a941954193a851a884a582a591a451a4))).map Grid.toRows)
private def box17503_12_gram2151_run88 : Option (Grid 11) := box17503_12_gram2151_run88Rows.map Grid.ofRows
private theorem box17503_12_gram2151_run88_eq : (box17503_12_gram2151_run80.bind (run row17503Orientation.signs 8 0x93a851a8928591a451a4a154918354a1a941954193a851a884a582a591a451a4)) = box17503_12_gram2151_run88 := by decide +kernel

private def box17503_12_gram2151_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2151_run88.bind (run row17503Orientation.signs 8 0x93a851a8928591a451a4a154918354a1))).map Grid.toRows)
private def box17503_12_gram2151_run96 : Option (Grid 11) := box17503_12_gram2151_run96Rows.map Grid.ofRows
private theorem box17503_12_gram2151_run96_eq : (box17503_12_gram2151_run88.bind (run row17503Orientation.signs 8 0x93a851a8928591a451a4a154918354a1)) = box17503_12_gram2151_run96 := by decide +kernel

private theorem box17503_12_gram2151_run : box17503_12_gram2141_right.bind (run row17503Orientation.signs 104 0x93a851a8928591a451a4a154918354a1a941954193a851a884a582a591a451a4a154918354a1a371a251a941213093a851a891a451a43254a154918354a1a3714251a941213093a851a891a451a43254a154918354a1a3714251a941213093a851a891a451a43254a154918354a1a3714251a941213093a851a891a451a43254a154918354a1a3714251a941213093a851a891a451a43254a15454a1a3714251a94151a891a451a4a154918354a151a8a15454a193a851a8a15454a1a941903151a891a451a4a154918395a853a851a8) = box17503_12_gram2151_run96 :=
  run_from_eq row17503Orientation.signs 8 96 0x93a851a8928591a451a4a154918354a1a941954193a851a884a582a591a451a4a154918354a1a371a251a941213093a851a891a451a43254a154918354a1a3714251a941213093a851a891a451a43254a154918354a1a3714251a941213093a851a891a451a43254a154918354a1a3714251a941213093a851a891a451a43254a154918354a1a3714251a941213093a851a891a451a43254a15454a1a3714251a94151a891a451a4a154918354a151a8a15454a193a851a8a15454a1a941903151a891a451a4a154918395a853a851a8 box17503_12_gram2151_run0_eq (run_from_eq row17503Orientation.signs 8 88 0x93a851a8928591a451a4a154918354a1a941954193a851a884a582a591a451a4a154918354a1a371a251a941213093a851a891a451a43254a154918354a1a3714251a941213093a851a891a451a43254a154918354a1a3714251a941213093a851a891a451a43254a154918354a1a3714251a941213093a851a891a451a43254a154918354a1a3714251a941213093a851a891a451a43254a15454a1a3714251a94151a891a451a4a154918354a151a8a15454a193a851a8a15454a1a9419031 box17503_12_gram2151_run8_eq (run_from_eq row17503Orientation.signs 8 80 0x93a851a8928591a451a4a154918354a1a941954193a851a884a582a591a451a4a154918354a1a371a251a941213093a851a891a451a43254a154918354a1a3714251a941213093a851a891a451a43254a154918354a1a3714251a941213093a851a891a451a43254a154918354a1a3714251a941213093a851a891a451a43254a154918354a1a3714251a941213093a851a891a451a43254a15454a1a3714251a94151a891a451a4a154918354a151a8 box17503_12_gram2151_run16_eq (run_from_eq row17503Orientation.signs 8 72 0x93a851a8928591a451a4a154918354a1a941954193a851a884a582a591a451a4a154918354a1a371a251a941213093a851a891a451a43254a154918354a1a3714251a941213093a851a891a451a43254a154918354a1a3714251a941213093a851a891a451a43254a154918354a1a3714251a941213093a851a891a451a43254a154918354a1a3714251a941213093a851a891a451a43254a15454a1a3714251 box17503_12_gram2151_run24_eq (run_from_eq row17503Orientation.signs 8 64 0x93a851a8928591a451a4a154918354a1a941954193a851a884a582a591a451a4a154918354a1a371a251a941213093a851a891a451a43254a154918354a1a3714251a941213093a851a891a451a43254a154918354a1a3714251a941213093a851a891a451a43254a154918354a1a3714251a941213093a851a891a451a43254a154918354a1a3714251a941213093a8 box17503_12_gram2151_run32_eq (run_from_eq row17503Orientation.signs 8 56 0x93a851a8928591a451a4a154918354a1a941954193a851a884a582a591a451a4a154918354a1a371a251a941213093a851a891a451a43254a154918354a1a3714251a941213093a851a891a451a43254a154918354a1a3714251a941213093a851a891a451a43254a154918354a1a3714251a941213093a851a891a451a43254 box17503_12_gram2151_run40_eq (run_from_eq row17503Orientation.signs 8 48 0x93a851a8928591a451a4a154918354a1a941954193a851a884a582a591a451a4a154918354a1a371a251a941213093a851a891a451a43254a154918354a1a3714251a941213093a851a891a451a43254a154918354a1a3714251a941213093a851a891a451a43254a154918354a1a371 box17503_12_gram2151_run48_eq (run_from_eq row17503Orientation.signs 8 40 0x93a851a8928591a451a4a154918354a1a941954193a851a884a582a591a451a4a154918354a1a371a251a941213093a851a891a451a43254a154918354a1a3714251a941213093a851a891a451a43254a154918354a1a3714251a941213093a8 box17503_12_gram2151_run56_eq (run_from_eq row17503Orientation.signs 8 32 0x93a851a8928591a451a4a154918354a1a941954193a851a884a582a591a451a4a154918354a1a371a251a941213093a851a891a451a43254a154918354a1a3714251a941213093a851a891a451a43254 box17503_12_gram2151_run64_eq (run_from_eq row17503Orientation.signs 8 24 0x93a851a8928591a451a4a154918354a1a941954193a851a884a582a591a451a4a154918354a1a371a251a941213093a851a891a451a43254a154918354a1a371 box17503_12_gram2151_run72_eq (run_from_eq row17503Orientation.signs 8 16 0x93a851a8928591a451a4a154918354a1a941954193a851a884a582a591a451a4a154918354a1a371a251a941213093a8 box17503_12_gram2151_run80_eq (run_from_eq row17503Orientation.signs 8 8 0x93a851a8928591a451a4a154918354a1a941954193a851a884a582a591a451a4 box17503_12_gram2151_run88_eq (box17503_12_gram2151_run96_eq))))))))))))

private def box17503_12_gram2151_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram2151_run96 0 0 1 8 (187740317091245) false).map Grid.toRows)
private def box17503_12_gram2151_left : Option (Grid 11) := box17503_12_gram2151_leftRows.map Grid.ofRows
private theorem box17503_12_gram2151_left_eq : splitChild? row17503Orientation.signs box17503_12_gram2151_run96 0 0 1 8 (187740317091245) false = box17503_12_gram2151_left := by decide +kernel

private def box17503_12_gram2151_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram2151_run96 0 0 1 8 (187740317091245) true).map Grid.toRows)
private def box17503_12_gram2151_right : Option (Grid 11) := box17503_12_gram2151_rightRows.map Grid.ofRows
private theorem box17503_12_gram2151_right_eq : splitChild? row17503Orientation.signs box17503_12_gram2151_run96 0 0 1 8 (187740317091245) true = box17503_12_gram2151_right := by decide +kernel

private def box17503_12_gram2152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2151_left.bind (run row17503Orientation.signs 8 0x905295815081925195419031215095a893a851a850a891a451a4a154918354a1a381a0815081a941a98093a851a851a49184a1549183a943905284a154a1a3814381a0815081954180315031))).map Grid.toRows)
private def box17503_12_gram2152_run0 : Option (Grid 11) := box17503_12_gram2152_run0Rows.map Grid.ofRows
private theorem box17503_12_gram2152_run0_eq : (box17503_12_gram2151_left.bind (run row17503Orientation.signs 8 0x905295815081925195419031215095a893a851a850a891a451a4a154918354a1a381a0815081a941a98093a851a851a49184a1549183a943905284a154a1a3814381a0815081954180315031)) = box17503_12_gram2152_run0 := by decide +kernel

private def box17503_12_gram2152_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2152_run0.bind (run row17503Orientation.signs 8 0x905295815081925195419031215095a893a851a850a891a451a4a154918354a1a381a0815081a941a98093a851a851a49184a1549183a943905284a1))).map Grid.toRows)
private def box17503_12_gram2152_run8 : Option (Grid 11) := box17503_12_gram2152_run8Rows.map Grid.ofRows
private theorem box17503_12_gram2152_run8_eq : (box17503_12_gram2152_run0.bind (run row17503Orientation.signs 8 0x905295815081925195419031215095a893a851a850a891a451a4a154918354a1a381a0815081a941a98093a851a851a49184a1549183a943905284a1)) = box17503_12_gram2152_run8 := by decide +kernel

private def box17503_12_gram2152_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2152_run8.bind (run row17503Orientation.signs 8 0x905295815081925195419031215095a893a851a850a891a451a4a154918354a1a381a0815081a941a98093a8))).map Grid.toRows)
private def box17503_12_gram2152_run16 : Option (Grid 11) := box17503_12_gram2152_run16Rows.map Grid.ofRows
private theorem box17503_12_gram2152_run16_eq : (box17503_12_gram2152_run8.bind (run row17503Orientation.signs 8 0x905295815081925195419031215095a893a851a850a891a451a4a154918354a1a381a0815081a941a98093a8)) = box17503_12_gram2152_run16 := by decide +kernel

private def box17503_12_gram2152_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2152_run16.bind (run row17503Orientation.signs 8 0x905295815081925195419031215095a893a851a850a891a451a4a154))).map Grid.toRows)
private def box17503_12_gram2152_run24 : Option (Grid 11) := box17503_12_gram2152_run24Rows.map Grid.ofRows
private theorem box17503_12_gram2152_run24_eq : (box17503_12_gram2152_run16.bind (run row17503Orientation.signs 8 0x905295815081925195419031215095a893a851a850a891a451a4a154)) = box17503_12_gram2152_run24 := by decide +kernel

private def box17503_12_gram2152_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2152_run24.bind (run row17503Orientation.signs 6 0x905295815081925195419031))).map Grid.toRows)
private def box17503_12_gram2152_run32 : Option (Grid 11) := box17503_12_gram2152_run32Rows.map Grid.ofRows
private theorem box17503_12_gram2152_run32_eq : (box17503_12_gram2152_run24.bind (run row17503Orientation.signs 6 0x905295815081925195419031)) = box17503_12_gram2152_run32 := by decide +kernel

private theorem box17503_12_gram2152_run : box17503_12_gram2151_left.bind (run row17503Orientation.signs 38 0x905295815081925195419031215095a893a851a850a891a451a4a154918354a1a381a0815081a941a98093a851a851a49184a1549183a943905284a154a1a3814381a0815081954180315031) = box17503_12_gram2152_run32 :=
  run_from_eq row17503Orientation.signs 8 30 0x905295815081925195419031215095a893a851a850a891a451a4a154918354a1a381a0815081a941a98093a851a851a49184a1549183a943905284a154a1a3814381a0815081954180315031 box17503_12_gram2152_run0_eq (run_from_eq row17503Orientation.signs 8 22 0x905295815081925195419031215095a893a851a850a891a451a4a154918354a1a381a0815081a941a98093a851a851a49184a1549183a943905284a1 box17503_12_gram2152_run8_eq (run_from_eq row17503Orientation.signs 8 14 0x905295815081925195419031215095a893a851a850a891a451a4a154918354a1a381a0815081a941a98093a8 box17503_12_gram2152_run16_eq (run_from_eq row17503Orientation.signs 8 6 0x905295815081925195419031215095a893a851a850a891a451a4a154 box17503_12_gram2152_run24_eq (box17503_12_gram2152_run32_eq))))

def box17503_12_gram2152 : Tree 11 := .close 38 0x905295815081925195419031215095a893a851a850a891a451a4a154918354a1a381a0815081a941a98093a851a851a49184a1549183a943905284a154a1a3814381a0815081954180315031
private theorem box17503_12_gram2152_checked : box17503_12_gram2152.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram2151_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram2152_run (by decide +kernel)

private def box17503_12_gram2153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2151_right.bind (run row17503Orientation.signs 1 0xa185))).map Grid.toRows)
private def box17503_12_gram2153_run0 : Option (Grid 11) := box17503_12_gram2153_run0Rows.map Grid.ofRows
private theorem box17503_12_gram2153_run0_eq : (box17503_12_gram2151_right.bind (run row17503Orientation.signs 1 0xa185)) = box17503_12_gram2153_run0 := by decide +kernel

private theorem box17503_12_gram2153_run : box17503_12_gram2151_right.bind (run row17503Orientation.signs 1 0xa185) = box17503_12_gram2153_run0 :=
  box17503_12_gram2153_run0_eq

def box17503_12_gram2153 : Tree 11 := .close 1 0xa185
private theorem box17503_12_gram2153_checked : box17503_12_gram2153.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram2151_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram2153_run (by decide +kernel)

def box17503_12_gram2151 : Tree 11 := .split 104 0x93a851a8928591a451a4a154918354a1a941954193a851a884a582a591a451a4a154918354a1a371a251a941213093a851a891a451a43254a154918354a1a3714251a941213093a851a891a451a43254a154918354a1a3714251a941213093a851a891a451a43254a154918354a1a3714251a941213093a851a891a451a43254a154918354a1a3714251a941213093a851a891a451a43254a15454a1a3714251a94151a891a451a4a154918354a151a8a15454a193a851a8a15454a1a941903151a891a451a4a154918395a853a851a8 1 8 (187740317091245) box17503_12_gram2152 box17503_12_gram2153
private theorem box17503_12_gram2151_checked : box17503_12_gram2151.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram2141_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram2151_run box17503_12_gram2151_left_eq box17503_12_gram2151_right_eq box17503_12_gram2152_checked box17503_12_gram2153_checked

def box17503_12_gram2141 : Tree 11 := .split 8 0x938191a4918393814381a94191a49183 8 10 (-13398837472053) box17503_12_gram2142 box17503_12_gram2151
theorem box17503_12_gram2141_checked : box17503_12_gram2141.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram2115_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram2141_run box17503_12_gram2141_left_eq box17503_12_gram2141_right_eq box17503_12_gram2142_checked box17503_12_gram2151_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
