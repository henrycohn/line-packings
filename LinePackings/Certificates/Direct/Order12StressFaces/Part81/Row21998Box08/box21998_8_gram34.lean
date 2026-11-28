module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21998Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21998Box08.Bounds

/-! # Gram checks for row 21998 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box21998_8_gram34_run : box21998_8_gram2_right.bind (run row21998Orientation.signs 0 0x0) = box21998_8_gram2_right :=
  run_from_zero row21998Orientation.signs 0 box21998_8_gram2_right

private def box21998_8_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_8_gram2_right 0 0 0 8 (161973164625161) false).map Grid.toRows)
private def box21998_8_gram34_left : Option (Grid 12) := box21998_8_gram34_leftRows.map Grid.ofRows
private theorem box21998_8_gram34_left_eq : splitChild? row21998Orientation.signs box21998_8_gram2_right 0 0 0 8 (161973164625161) false = box21998_8_gram34_left := by decide +kernel

private def box21998_8_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_8_gram2_right 0 0 0 8 (161973164625161) true).map Grid.toRows)
private def box21998_8_gram34_right : Option (Grid 12) := box21998_8_gram34_rightRows.map Grid.ofRows
private theorem box21998_8_gram34_right_eq : splitChild? row21998Orientation.signs box21998_8_gram2_right 0 0 0 8 (161973164625161) true = box21998_8_gram34_right := by decide +kernel

private def box21998_8_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_8_gram34_left.bind (run row21998Orientation.signs 9 0x823181208210321021858521218082308510))).map Grid.toRows)
private def box21998_8_gram35_run0 : Option (Grid 12) := box21998_8_gram35_run0Rows.map Grid.ofRows
private theorem box21998_8_gram35_run0_eq : (box21998_8_gram34_left.bind (run row21998Orientation.signs 9 0x823181208210321021858521218082308510)) = box21998_8_gram35_run0 := by decide +kernel

private theorem box21998_8_gram35_run : box21998_8_gram34_left.bind (run row21998Orientation.signs 9 0x823181208210321021858521218082308510) = box21998_8_gram35_run0 :=
  box21998_8_gram35_run0_eq

def box21998_8_gram35 : Tree 12 := .close 9 0x823181208210321021858521218082308510
private theorem box21998_8_gram35_checked : box21998_8_gram35.checkToFrom row21998Orientation.signs (fun _ => false) box21998_8_gram34_left = true :=
  Tree.checkToFrom_close_eq box21998_8_gram35_run (by decide +kernel)

private def box21998_8_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_8_gram34_right.bind (run row21998Orientation.signs 4 0x9083918081308410))).map Grid.toRows)
private def box21998_8_gram36_run0 : Option (Grid 12) := box21998_8_gram36_run0Rows.map Grid.ofRows
private theorem box21998_8_gram36_run0_eq : (box21998_8_gram34_right.bind (run row21998Orientation.signs 4 0x9083918081308410)) = box21998_8_gram36_run0 := by decide +kernel

private theorem box21998_8_gram36_run : box21998_8_gram34_right.bind (run row21998Orientation.signs 4 0x9083918081308410) = box21998_8_gram36_run0 :=
  box21998_8_gram36_run0_eq

private def box21998_8_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_8_gram36_run0 0 0 2 8 (156565431323211) false).map Grid.toRows)
private def box21998_8_gram36_left : Option (Grid 12) := box21998_8_gram36_leftRows.map Grid.ofRows
private theorem box21998_8_gram36_left_eq : splitChild? row21998Orientation.signs box21998_8_gram36_run0 0 0 2 8 (156565431323211) false = box21998_8_gram36_left := by decide +kernel

private def box21998_8_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_8_gram36_run0 0 0 2 8 (156565431323211) true).map Grid.toRows)
private def box21998_8_gram36_right : Option (Grid 12) := box21998_8_gram36_rightRows.map Grid.ofRows
private theorem box21998_8_gram36_right_eq : splitChild? row21998Orientation.signs box21998_8_gram36_run0 0 0 2 8 (156565431323211) true = box21998_8_gram36_right := by decide +kernel

private def box21998_8_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_8_gram36_left.bind (run row21998Orientation.signs 2 0x97837382))).map Grid.toRows)
private def box21998_8_gram37_run0 : Option (Grid 12) := box21998_8_gram37_run0Rows.map Grid.ofRows
private theorem box21998_8_gram37_run0_eq : (box21998_8_gram36_left.bind (run row21998Orientation.signs 2 0x97837382)) = box21998_8_gram37_run0 := by decide +kernel

private theorem box21998_8_gram37_run : box21998_8_gram36_left.bind (run row21998Orientation.signs 2 0x97837382) = box21998_8_gram37_run0 :=
  box21998_8_gram37_run0_eq

private def box21998_8_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_8_gram37_run0 0 0 0 8 (184542985463034) false).map Grid.toRows)
private def box21998_8_gram37_left : Option (Grid 12) := box21998_8_gram37_leftRows.map Grid.ofRows
private theorem box21998_8_gram37_left_eq : splitChild? row21998Orientation.signs box21998_8_gram37_run0 0 0 0 8 (184542985463034) false = box21998_8_gram37_left := by decide +kernel

private def box21998_8_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_8_gram37_run0 0 0 0 8 (184542985463034) true).map Grid.toRows)
private def box21998_8_gram37_right : Option (Grid 12) := box21998_8_gram37_rightRows.map Grid.ofRows
private theorem box21998_8_gram37_right_eq : splitChild? row21998Orientation.signs box21998_8_gram37_run0 0 0 0 8 (184542985463034) true = box21998_8_gram37_right := by decide +kernel

private def box21998_8_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_8_gram37_left.bind (run row21998Orientation.signs 32 0x4210409742872187719470944091978174ba719470828472b73284919781b4907490429071902190946097408210321074ba7385b253715321537082b732853275327032409197819281b05142315321b4902190946082103210b1987385b2537153215385327532b13240919281b851b05185215321219094603210b1987385b253215385327532b13240919281b85185215321219094603210b19873857185b853b25321537532b13240919281b85185215321219094603210b25321537382b1324091928153212190946091303210b093908392818531918021808130))).map Grid.toRows)
private def box21998_8_gram38_run0 : Option (Grid 12) := box21998_8_gram38_run0Rows.map Grid.ofRows
private theorem box21998_8_gram38_run0_eq : (box21998_8_gram37_left.bind (run row21998Orientation.signs 32 0x4210409742872187719470944091978174ba719470828472b73284919781b4907490429071902190946097408210321074ba7385b253715321537082b732853275327032409197819281b05142315321b4902190946082103210b1987385b2537153215385327532b13240919281b851b05185215321219094603210b1987385b253215385327532b13240919281b85185215321219094603210b19873857185b853b25321537532b13240919281b85185215321219094603210b25321537382b1324091928153212190946091303210b093908392818531918021808130)) = box21998_8_gram38_run0 := by decide +kernel

private def box21998_8_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_8_gram38_run0.bind (run row21998Orientation.signs 32 0x4210409742872187719470944091978174ba719470828472b73284919781b4907490429071902190946097408210321074ba7385b253715321537082b732853275327032409197819281b05142315321b4902190946082103210b1987385b2537153215385327532b13240919281b851b05185215321219094603210b1987385b253215385327532b13240919281b85185215321219094603210b1987385))).map Grid.toRows)
private def box21998_8_gram38_run32 : Option (Grid 12) := box21998_8_gram38_run32Rows.map Grid.ofRows
private theorem box21998_8_gram38_run32_eq : (box21998_8_gram38_run0.bind (run row21998Orientation.signs 32 0x4210409742872187719470944091978174ba719470828472b73284919781b4907490429071902190946097408210321074ba7385b253715321537082b732853275327032409197819281b05142315321b4902190946082103210b1987385b2537153215385327532b13240919281b851b05185215321219094603210b1987385b253215385327532b13240919281b85185215321219094603210b1987385)) = box21998_8_gram38_run32 := by decide +kernel

private def box21998_8_gram38_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_8_gram38_run32.bind (run row21998Orientation.signs 32 0x4210409742872187719470944091978174ba719470828472b73284919781b4907490429071902190946097408210321074ba7385b253715321537082b732853275327032409197819281b05142315321b4902190946082103210b1987385))).map Grid.toRows)
private def box21998_8_gram38_run64 : Option (Grid 12) := box21998_8_gram38_run64Rows.map Grid.ofRows
private theorem box21998_8_gram38_run64_eq : (box21998_8_gram38_run32.bind (run row21998Orientation.signs 32 0x4210409742872187719470944091978174ba719470828472b73284919781b4907490429071902190946097408210321074ba7385b253715321537082b732853275327032409197819281b05142315321b4902190946082103210b1987385)) = box21998_8_gram38_run64 := by decide +kernel

private def box21998_8_gram38_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_8_gram38_run64.bind (run row21998Orientation.signs 15 0x4210409742872187719470944091978174ba719470828472b73284919781))).map Grid.toRows)
private def box21998_8_gram38_run96 : Option (Grid 12) := box21998_8_gram38_run96Rows.map Grid.ofRows
private theorem box21998_8_gram38_run96_eq : (box21998_8_gram38_run64.bind (run row21998Orientation.signs 15 0x4210409742872187719470944091978174ba719470828472b73284919781)) = box21998_8_gram38_run96 := by decide +kernel

private theorem box21998_8_gram38_run : box21998_8_gram37_left.bind (run row21998Orientation.signs 111 0x4210409742872187719470944091978174ba719470828472b73284919781b4907490429071902190946097408210321074ba7385b253715321537082b732853275327032409197819281b05142315321b4902190946082103210b1987385b2537153215385327532b13240919281b851b05185215321219094603210b1987385b253215385327532b13240919281b85185215321219094603210b19873857185b853b25321537532b13240919281b85185215321219094603210b25321537382b1324091928153212190946091303210b093908392818531918021808130) = box21998_8_gram38_run96 :=
  run_from_eq row21998Orientation.signs 32 79 0x4210409742872187719470944091978174ba719470828472b73284919781b4907490429071902190946097408210321074ba7385b253715321537082b732853275327032409197819281b05142315321b4902190946082103210b1987385b2537153215385327532b13240919281b851b05185215321219094603210b1987385b253215385327532b13240919281b85185215321219094603210b19873857185b853b25321537532b13240919281b85185215321219094603210b25321537382b1324091928153212190946091303210b093908392818531918021808130 box21998_8_gram38_run0_eq (run_from_eq row21998Orientation.signs 32 47 0x4210409742872187719470944091978174ba719470828472b73284919781b4907490429071902190946097408210321074ba7385b253715321537082b732853275327032409197819281b05142315321b4902190946082103210b1987385b2537153215385327532b13240919281b851b05185215321219094603210b1987385b253215385327532b13240919281b85185215321219094603210b1987385 box21998_8_gram38_run32_eq (run_from_eq row21998Orientation.signs 32 15 0x4210409742872187719470944091978174ba719470828472b73284919781b4907490429071902190946097408210321074ba7385b253715321537082b732853275327032409197819281b05142315321b4902190946082103210b1987385 box21998_8_gram38_run64_eq (box21998_8_gram38_run96_eq)))

def box21998_8_gram38 : Tree 12 := .close 111 0x4210409742872187719470944091978174ba719470828472b73284919781b4907490429071902190946097408210321074ba7385b253715321537082b732853275327032409197819281b05142315321b4902190946082103210b1987385b2537153215385327532b13240919281b851b05185215321219094603210b1987385b253215385327532b13240919281b85185215321219094603210b19873857185b853b25321537532b13240919281b85185215321219094603210b25321537382b1324091928153212190946091303210b093908392818531918021808130
private theorem box21998_8_gram38_checked : box21998_8_gram38.checkToFrom row21998Orientation.signs (fun _ => false) box21998_8_gram37_left = true :=
  Tree.checkToFrom_close_eq box21998_8_gram38_run (by decide +kernel)

private def box21998_8_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_8_gram37_right.bind (run row21998Orientation.signs 3 0x913090838130))).map Grid.toRows)
private def box21998_8_gram39_run0 : Option (Grid 12) := box21998_8_gram39_run0Rows.map Grid.ofRows
private theorem box21998_8_gram39_run0_eq : (box21998_8_gram37_right.bind (run row21998Orientation.signs 3 0x913090838130)) = box21998_8_gram39_run0 := by decide +kernel

private theorem box21998_8_gram39_run : box21998_8_gram37_right.bind (run row21998Orientation.signs 3 0x913090838130) = box21998_8_gram39_run0 :=
  box21998_8_gram39_run0_eq

private def box21998_8_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_8_gram39_run0 0 0 2 8 (134176365169024) false).map Grid.toRows)
private def box21998_8_gram39_left : Option (Grid 12) := box21998_8_gram39_leftRows.map Grid.ofRows
private theorem box21998_8_gram39_left_eq : splitChild? row21998Orientation.signs box21998_8_gram39_run0 0 0 2 8 (134176365169024) false = box21998_8_gram39_left := by decide +kernel

private def box21998_8_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_8_gram39_run0 0 0 2 8 (134176365169024) true).map Grid.toRows)
private def box21998_8_gram39_right : Option (Grid 12) := box21998_8_gram39_rightRows.map Grid.ofRows
private theorem box21998_8_gram39_right_eq : splitChild? row21998Orientation.signs box21998_8_gram39_run0 0 0 2 8 (134176365169024) true = box21998_8_gram39_right := by decide +kernel

private theorem box21998_8_gram40_run : box21998_8_gram39_left.bind (run row21998Orientation.signs 0 0x0) = box21998_8_gram39_left :=
  run_from_zero row21998Orientation.signs 0 box21998_8_gram39_left

private def box21998_8_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_8_gram39_left 0 0 0 8 (195827895881971) false).map Grid.toRows)
private def box21998_8_gram40_left : Option (Grid 12) := box21998_8_gram40_leftRows.map Grid.ofRows
private theorem box21998_8_gram40_left_eq : splitChild? row21998Orientation.signs box21998_8_gram39_left 0 0 0 8 (195827895881971) false = box21998_8_gram40_left := by decide +kernel

private def box21998_8_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_8_gram39_left 0 0 0 8 (195827895881971) true).map Grid.toRows)
private def box21998_8_gram40_right : Option (Grid 12) := box21998_8_gram40_rightRows.map Grid.ofRows
private theorem box21998_8_gram40_right_eq : splitChild? row21998Orientation.signs box21998_8_gram39_left 0 0 0 8 (195827895881971) true = box21998_8_gram40_right := by decide +kernel

private def box21998_8_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_8_gram40_left.bind (run row21998Orientation.signs 19 0x409197819460b1987185215340918521532194609130b09390837182b8323280218081308520))).map Grid.toRows)
private def box21998_8_gram41_run0 : Option (Grid 12) := box21998_8_gram41_run0Rows.map Grid.ofRows
private theorem box21998_8_gram41_run0_eq : (box21998_8_gram40_left.bind (run row21998Orientation.signs 19 0x409197819460b1987185215340918521532194609130b09390837182b8323280218081308520)) = box21998_8_gram41_run0 := by decide +kernel

private theorem box21998_8_gram41_run : box21998_8_gram40_left.bind (run row21998Orientation.signs 19 0x409197819460b1987185215340918521532194609130b09390837182b8323280218081308520) = box21998_8_gram41_run0 :=
  box21998_8_gram41_run0_eq

private def box21998_8_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_8_gram41_run0 0 0 2 8 (122981832091931) false).map Grid.toRows)
private def box21998_8_gram41_left : Option (Grid 12) := box21998_8_gram41_leftRows.map Grid.ofRows
private theorem box21998_8_gram41_left_eq : splitChild? row21998Orientation.signs box21998_8_gram41_run0 0 0 2 8 (122981832091931) false = box21998_8_gram41_left := by decide +kernel

private def box21998_8_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_8_gram41_run0 0 0 2 8 (122981832091931) true).map Grid.toRows)
private def box21998_8_gram41_right : Option (Grid 12) := box21998_8_gram41_rightRows.map Grid.ofRows
private theorem box21998_8_gram41_right_eq : splitChild? row21998Orientation.signs box21998_8_gram41_run0 0 0 2 8 (122981832091931) true = box21998_8_gram41_right := by decide +kernel

private def box21998_8_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_8_gram41_left.bind (run row21998Orientation.signs 27 0x97417190946074bab73240919781b49094607185b253607240915371b0518521b1987682b832769071909460b2537382708232808520))).map Grid.toRows)
private def box21998_8_gram42_run0 : Option (Grid 12) := box21998_8_gram42_run0Rows.map Grid.ofRows
private theorem box21998_8_gram42_run0_eq : (box21998_8_gram41_left.bind (run row21998Orientation.signs 27 0x97417190946074bab73240919781b49094607185b253607240915371b0518521b1987682b832769071909460b2537382708232808520)) = box21998_8_gram42_run0 := by decide +kernel

private theorem box21998_8_gram42_run : box21998_8_gram41_left.bind (run row21998Orientation.signs 27 0x97417190946074bab73240919781b49094607185b253607240915371b0518521b1987682b832769071909460b2537382708232808520) = box21998_8_gram42_run0 :=
  box21998_8_gram42_run0_eq

def box21998_8_gram42 : Tree 12 := .close 27 0x97417190946074bab73240919781b49094607185b253607240915371b0518521b1987682b832769071909460b2537382708232808520
private theorem box21998_8_gram42_checked : box21998_8_gram42.checkToFrom row21998Orientation.signs (fun _ => false) box21998_8_gram41_left = true :=
  Tree.checkToFrom_close_eq box21998_8_gram42_run (by decide +kernel)

private def box21998_8_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_8_gram41_right.bind (run row21998Orientation.signs 32 0x754074bab732409154715021b4907490719021909460321074ba73857185b253b0926092b732753240919781548192817351b0518521532171902190946092103210b19871852185b2537082849140919281b85185215321218094608520))).map Grid.toRows)
private def box21998_8_gram43_run0 : Option (Grid 12) := box21998_8_gram43_run0Rows.map Grid.ofRows
private theorem box21998_8_gram43_run0_eq : (box21998_8_gram41_right.bind (run row21998Orientation.signs 32 0x754074bab732409154715021b4907490719021909460321074ba73857185b253b0926092b732753240919781548192817351b0518521532171902190946092103210b19871852185b2537082849140919281b85185215321218094608520)) = box21998_8_gram43_run0 := by decide +kernel

private def box21998_8_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_8_gram43_run0.bind (run row21998Orientation.signs 15 0x754074bab732409154715021b4907490719021909460321074ba73857185))).map Grid.toRows)
private def box21998_8_gram43_run32 : Option (Grid 12) := box21998_8_gram43_run32Rows.map Grid.ofRows
private theorem box21998_8_gram43_run32_eq : (box21998_8_gram43_run0.bind (run row21998Orientation.signs 15 0x754074bab732409154715021b4907490719021909460321074ba73857185)) = box21998_8_gram43_run32 := by decide +kernel

private theorem box21998_8_gram43_run : box21998_8_gram41_right.bind (run row21998Orientation.signs 47 0x754074bab732409154715021b4907490719021909460321074ba73857185b253b0926092b732753240919781548192817351b0518521532171902190946092103210b19871852185b2537082849140919281b85185215321218094608520) = box21998_8_gram43_run32 :=
  run_from_eq row21998Orientation.signs 32 15 0x754074bab732409154715021b4907490719021909460321074ba73857185b253b0926092b732753240919781548192817351b0518521532171902190946092103210b19871852185b2537082849140919281b85185215321218094608520 box21998_8_gram43_run0_eq (box21998_8_gram43_run32_eq)

def box21998_8_gram43 : Tree 12 := .close 47 0x754074bab732409154715021b4907490719021909460321074ba73857185b253b0926092b732753240919781548192817351b0518521532171902190946092103210b19871852185b2537082849140919281b85185215321218094608520
private theorem box21998_8_gram43_checked : box21998_8_gram43.checkToFrom row21998Orientation.signs (fun _ => false) box21998_8_gram41_right = true :=
  Tree.checkToFrom_close_eq box21998_8_gram43_run (by decide +kernel)

def box21998_8_gram41 : Tree 12 := .split 19 0x409197819460b1987185215340918521532194609130b09390837182b8323280218081308520 2 8 (122981832091931) box21998_8_gram42 box21998_8_gram43
private theorem box21998_8_gram41_checked : box21998_8_gram41.checkToFrom row21998Orientation.signs (fun _ => false) box21998_8_gram40_left = true :=
  Tree.checkToFrom_split_eq box21998_8_gram41_run box21998_8_gram41_left_eq box21998_8_gram41_right_eq box21998_8_gram42_checked box21998_8_gram43_checked

private def box21998_8_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_8_gram40_right.bind (run row21998Orientation.signs 17 0x7691849143919781719086919781619094609130718590837082b832853232808130))).map Grid.toRows)
private def box21998_8_gram44_run0 : Option (Grid 12) := box21998_8_gram44_run0Rows.map Grid.ofRows
private theorem box21998_8_gram44_run0_eq : (box21998_8_gram40_right.bind (run row21998Orientation.signs 17 0x7691849143919781719086919781619094609130718590837082b832853232808130)) = box21998_8_gram44_run0 := by decide +kernel

private theorem box21998_8_gram44_run : box21998_8_gram40_right.bind (run row21998Orientation.signs 17 0x7691849143919781719086919781619094609130718590837082b832853232808130) = box21998_8_gram44_run0 :=
  box21998_8_gram44_run0_eq

private def box21998_8_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_8_gram44_run0 0 0 2 8 (122981832091931) false).map Grid.toRows)
private def box21998_8_gram44_left : Option (Grid 12) := box21998_8_gram44_leftRows.map Grid.ofRows
private theorem box21998_8_gram44_left_eq : splitChild? row21998Orientation.signs box21998_8_gram44_run0 0 0 2 8 (122981832091931) false = box21998_8_gram44_left := by decide +kernel

private def box21998_8_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_8_gram44_run0 0 0 2 8 (122981832091931) true).map Grid.toRows)
private def box21998_8_gram44_right : Option (Grid 12) := box21998_8_gram44_rightRows.map Grid.ofRows
private theorem box21998_8_gram44_right_eq : splitChild? row21998Orientation.signs box21998_8_gram44_run0 0 0 2 8 (122981832091931) true = box21998_8_gram44_right := by decide +kernel

private def box21998_8_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_8_gram44_left.bind (run row21998Orientation.signs 31 0x817471648472849142317490427094607460764074ba74914391429140919781b4907190619094606072b732b051b1989283b253768273827082b8323280))).map Grid.toRows)
private def box21998_8_gram45_run0 : Option (Grid 12) := box21998_8_gram45_run0Rows.map Grid.ofRows
private theorem box21998_8_gram45_run0_eq : (box21998_8_gram44_left.bind (run row21998Orientation.signs 31 0x817471648472849142317490427094607460764074ba74914391429140919781b4907190619094606072b732b051b1989283b253768273827082b8323280)) = box21998_8_gram45_run0 := by decide +kernel

private theorem box21998_8_gram45_run : box21998_8_gram44_left.bind (run row21998Orientation.signs 31 0x817471648472849142317490427094607460764074ba74914391429140919781b4907190619094606072b732b051b1989283b253768273827082b8323280) = box21998_8_gram45_run0 :=
  box21998_8_gram45_run0_eq

def box21998_8_gram45 : Tree 12 := .close 31 0x817471648472849142317490427094607460764074ba74914391429140919781b4907190619094606072b732b051b1989283b253768273827082b8323280
private theorem box21998_8_gram45_checked : box21998_8_gram45.checkToFrom row21998Orientation.signs (fun _ => false) box21998_8_gram44_left = true :=
  Tree.checkToFrom_close_eq box21998_8_gram45_run (by decide +kernel)

private def box21998_8_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_8_gram44_right.bind (run row21998Orientation.signs 31 0xa941719074bab198a1977185b7329781b851a941852171902190b198a1977185b2537532978192815371a941852171907185218573827082852132802180))).map Grid.toRows)
private def box21998_8_gram46_run0 : Option (Grid 12) := box21998_8_gram46_run0Rows.map Grid.ofRows
private theorem box21998_8_gram46_run0_eq : (box21998_8_gram44_right.bind (run row21998Orientation.signs 31 0xa941719074bab198a1977185b7329781b851a941852171902190b198a1977185b2537532978192815371a941852171907185218573827082852132802180)) = box21998_8_gram46_run0 := by decide +kernel

private theorem box21998_8_gram46_run : box21998_8_gram44_right.bind (run row21998Orientation.signs 31 0xa941719074bab198a1977185b7329781b851a941852171902190b198a1977185b2537532978192815371a941852171907185218573827082852132802180) = box21998_8_gram46_run0 :=
  box21998_8_gram46_run0_eq

private def box21998_8_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_8_gram46_run0 0 0 0 8 (201470351091439) false).map Grid.toRows)
private def box21998_8_gram46_left : Option (Grid 12) := box21998_8_gram46_leftRows.map Grid.ofRows
private theorem box21998_8_gram46_left_eq : splitChild? row21998Orientation.signs box21998_8_gram46_run0 0 0 0 8 (201470351091439) false = box21998_8_gram46_left := by decide +kernel

private def box21998_8_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_8_gram46_run0 0 0 0 8 (201470351091439) true).map Grid.toRows)
private def box21998_8_gram46_right : Option (Grid 12) := box21998_8_gram46_rightRows.map Grid.ofRows
private theorem box21998_8_gram46_right_eq : splitChild? row21998Orientation.signs box21998_8_gram46_run0 0 0 0 8 (201470351091439) true = box21998_8_gram46_right := by decide +kernel

private def box21998_8_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_8_gram46_left.bind (run row21998Orientation.signs 32 0x10b9b0a9b198b1a7b897a197a09771a4b7a3a9b2a3b2a1b2b7327491a0919781a971b051a321a9b07190946097ba74bab198a197a097a287a08773857185b253b0926092b732753297819281a971b851b051a941a841a341852153217190978091309210b198a197738571852185847591839083b253718270827532849197815481b851852153213280218081308520))).map Grid.toRows)
private def box21998_8_gram47_run0 : Option (Grid 12) := box21998_8_gram47_run0Rows.map Grid.ofRows
private theorem box21998_8_gram47_run0_eq : (box21998_8_gram46_left.bind (run row21998Orientation.signs 32 0x10b9b0a9b198b1a7b897a197a09771a4b7a3a9b2a3b2a1b2b7327491a0919781a971b051a321a9b07190946097ba74bab198a197a097a287a08773857185b253b0926092b732753297819281a971b851b051a941a841a341852153217190978091309210b198a197738571852185847591839083b253718270827532849197815481b851852153213280218081308520)) = box21998_8_gram47_run0 := by decide +kernel

private def box21998_8_gram47_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_8_gram47_run0.bind (run row21998Orientation.signs 32 0x10b9b0a9b198b1a7b897a197a09771a4b7a3a9b2a3b2a1b2b7327491a0919781a971b051a321a9b07190946097ba74bab198a197a097a287a08773857185b253b0926092b732753297819281a971b851))).map Grid.toRows)
private def box21998_8_gram47_run32 : Option (Grid 12) := box21998_8_gram47_run32Rows.map Grid.ofRows
private theorem box21998_8_gram47_run32_eq : (box21998_8_gram47_run0.bind (run row21998Orientation.signs 32 0x10b9b0a9b198b1a7b897a197a09771a4b7a3a9b2a3b2a1b2b7327491a0919781a971b051a321a9b07190946097ba74bab198a197a097a287a08773857185b253b0926092b732753297819281a971b851)) = box21998_8_gram47_run32 := by decide +kernel

private def box21998_8_gram47_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_8_gram47_run32.bind (run row21998Orientation.signs 8 0x10b9b0a9b198b1a7b897a197a09771a4))).map Grid.toRows)
private def box21998_8_gram47_run64 : Option (Grid 12) := box21998_8_gram47_run64Rows.map Grid.ofRows
private theorem box21998_8_gram47_run64_eq : (box21998_8_gram47_run32.bind (run row21998Orientation.signs 8 0x10b9b0a9b198b1a7b897a197a09771a4)) = box21998_8_gram47_run64 := by decide +kernel

private theorem box21998_8_gram47_run : box21998_8_gram46_left.bind (run row21998Orientation.signs 72 0x10b9b0a9b198b1a7b897a197a09771a4b7a3a9b2a3b2a1b2b7327491a0919781a971b051a321a9b07190946097ba74bab198a197a097a287a08773857185b253b0926092b732753297819281a971b851b051a941a841a341852153217190978091309210b198a197738571852185847591839083b253718270827532849197815481b851852153213280218081308520) = box21998_8_gram47_run64 :=
  run_from_eq row21998Orientation.signs 32 40 0x10b9b0a9b198b1a7b897a197a09771a4b7a3a9b2a3b2a1b2b7327491a0919781a971b051a321a9b07190946097ba74bab198a197a097a287a08773857185b253b0926092b732753297819281a971b851b051a941a841a341852153217190978091309210b198a197738571852185847591839083b253718270827532849197815481b851852153213280218081308520 box21998_8_gram47_run0_eq (run_from_eq row21998Orientation.signs 32 8 0x10b9b0a9b198b1a7b897a197a09771a4b7a3a9b2a3b2a1b2b7327491a0919781a971b051a321a9b07190946097ba74bab198a197a097a287a08773857185b253b0926092b732753297819281a971b851 box21998_8_gram47_run32_eq (box21998_8_gram47_run64_eq))

def box21998_8_gram47 : Tree 12 := .close 72 0x10b9b0a9b198b1a7b897a197a09771a4b7a3a9b2a3b2a1b2b7327491a0919781a971b051a321a9b07190946097ba74bab198a197a097a287a08773857185b253b0926092b732753297819281a971b851b051a941a841a341852153217190978091309210b198a197738571852185847591839083b253718270827532849197815481b851852153213280218081308520
private theorem box21998_8_gram47_checked : box21998_8_gram47.checkToFrom row21998Orientation.signs (fun _ => false) box21998_8_gram46_left = true :=
  Tree.checkToFrom_close_eq box21998_8_gram47_run (by decide +kernel)

private def box21998_8_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_8_gram46_right.bind (run row21998Orientation.signs 32 0x8271219092ba71bab198a197a28771a4b7a3b253a9b2a3b27491978153819281a971b851a8418521a32171902190946074bab198a197a28771858475b2536072b7327532769184919781548153819281b851a941a841a3418521719061909780946074bab198a1977185218591839083b25373827082b73284919781532171909780328021808130))).map Grid.toRows)
private def box21998_8_gram48_run0 : Option (Grid 12) := box21998_8_gram48_run0Rows.map Grid.ofRows
private theorem box21998_8_gram48_run0_eq : (box21998_8_gram46_right.bind (run row21998Orientation.signs 32 0x8271219092ba71bab198a197a28771a4b7a3b253a9b2a3b27491978153819281a971b851a8418521a32171902190946074bab198a197a28771858475b2536072b7327532769184919781548153819281b851a941a841a3418521719061909780946074bab198a1977185218591839083b25373827082b73284919781532171909780328021808130)) = box21998_8_gram48_run0 := by decide +kernel

private def box21998_8_gram48_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_8_gram48_run0.bind (run row21998Orientation.signs 32 0x8271219092ba71bab198a197a28771a4b7a3b253a9b2a3b27491978153819281a971b851a8418521a32171902190946074bab198a197a28771858475b2536072b732753276918491))).map Grid.toRows)
private def box21998_8_gram48_run32 : Option (Grid 12) := box21998_8_gram48_run32Rows.map Grid.ofRows
private theorem box21998_8_gram48_run32_eq : (box21998_8_gram48_run0.bind (run row21998Orientation.signs 32 0x8271219092ba71bab198a197a28771a4b7a3b253a9b2a3b27491978153819281a971b851a8418521a32171902190946074bab198a197a28771858475b2536072b732753276918491)) = box21998_8_gram48_run32 := by decide +kernel

private def box21998_8_gram48_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_8_gram48_run32.bind (run row21998Orientation.signs 4 0x8271219092ba71ba))).map Grid.toRows)
private def box21998_8_gram48_run64 : Option (Grid 12) := box21998_8_gram48_run64Rows.map Grid.ofRows
private theorem box21998_8_gram48_run64_eq : (box21998_8_gram48_run32.bind (run row21998Orientation.signs 4 0x8271219092ba71ba)) = box21998_8_gram48_run64 := by decide +kernel

private theorem box21998_8_gram48_run : box21998_8_gram46_right.bind (run row21998Orientation.signs 68 0x8271219092ba71bab198a197a28771a4b7a3b253a9b2a3b27491978153819281a971b851a8418521a32171902190946074bab198a197a28771858475b2536072b7327532769184919781548153819281b851a941a841a3418521719061909780946074bab198a1977185218591839083b25373827082b73284919781532171909780328021808130) = box21998_8_gram48_run64 :=
  run_from_eq row21998Orientation.signs 32 36 0x8271219092ba71bab198a197a28771a4b7a3b253a9b2a3b27491978153819281a971b851a8418521a32171902190946074bab198a197a28771858475b2536072b7327532769184919781548153819281b851a941a841a3418521719061909780946074bab198a1977185218591839083b25373827082b73284919781532171909780328021808130 box21998_8_gram48_run0_eq (run_from_eq row21998Orientation.signs 32 4 0x8271219092ba71bab198a197a28771a4b7a3b253a9b2a3b27491978153819281a971b851a8418521a32171902190946074bab198a197a28771858475b2536072b732753276918491 box21998_8_gram48_run32_eq (box21998_8_gram48_run64_eq))

def box21998_8_gram48 : Tree 12 := .close 68 0x8271219092ba71bab198a197a28771a4b7a3b253a9b2a3b27491978153819281a971b851a8418521a32171902190946074bab198a197a28771858475b2536072b7327532769184919781548153819281b851a941a841a3418521719061909780946074bab198a1977185218591839083b25373827082b73284919781532171909780328021808130
private theorem box21998_8_gram48_checked : box21998_8_gram48.checkToFrom row21998Orientation.signs (fun _ => false) box21998_8_gram46_right = true :=
  Tree.checkToFrom_close_eq box21998_8_gram48_run (by decide +kernel)

def box21998_8_gram46 : Tree 12 := .split 31 0xa941719074bab198a1977185b7329781b851a941852171902190b198a1977185b2537532978192815371a941852171907185218573827082852132802180 0 8 (201470351091439) box21998_8_gram47 box21998_8_gram48
private theorem box21998_8_gram46_checked : box21998_8_gram46.checkToFrom row21998Orientation.signs (fun _ => false) box21998_8_gram44_right = true :=
  Tree.checkToFrom_split_eq box21998_8_gram46_run box21998_8_gram46_left_eq box21998_8_gram46_right_eq box21998_8_gram47_checked box21998_8_gram48_checked

def box21998_8_gram44 : Tree 12 := .split 17 0x7691849143919781719086919781619094609130718590837082b832853232808130 2 8 (122981832091931) box21998_8_gram45 box21998_8_gram46
private theorem box21998_8_gram44_checked : box21998_8_gram44.checkToFrom row21998Orientation.signs (fun _ => false) box21998_8_gram40_right = true :=
  Tree.checkToFrom_split_eq box21998_8_gram44_run box21998_8_gram44_left_eq box21998_8_gram44_right_eq box21998_8_gram45_checked box21998_8_gram46_checked

def box21998_8_gram40 : Tree 12 := .split 0 0x0 0 8 (195827895881971) box21998_8_gram41 box21998_8_gram44
private theorem box21998_8_gram40_checked : box21998_8_gram40.checkToFrom row21998Orientation.signs (fun _ => false) box21998_8_gram39_left = true :=
  Tree.checkToFrom_split_eq box21998_8_gram40_run box21998_8_gram40_left_eq box21998_8_gram40_right_eq box21998_8_gram41_checked box21998_8_gram44_checked

private def box21998_8_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_8_gram39_right.bind (run row21998Orientation.signs 32 0x40a940a550a4a094a054a5b3a093a573a073a9b2a3b2a072a932709140919781a3219460a287a154b25371536052409194815481a941a841a34140319460847543756584a574a154605275328691849140915481946074ba74857385847565846184a5746052b7328532753284914091658154819460321074857385847584914091548153215021719061902190946074ba84756052b7328532753240916581548192815321619021909460321074ba73858475b2536052b732853275326581548192815321749061902190321074ba7385b2536052b73285327532849165819281852153216190219094609210321073852185b253605275326581928132518521532121902185658273827082928185212180))).map Grid.toRows)
private def box21998_8_gram49_run0 : Option (Grid 12) := box21998_8_gram49_run0Rows.map Grid.ofRows
private theorem box21998_8_gram49_run0_eq : (box21998_8_gram39_right.bind (run row21998Orientation.signs 32 0x40a940a550a4a094a054a5b3a093a573a073a9b2a3b2a072a932709140919781a3219460a287a154b25371536052409194815481a941a841a34140319460847543756584a574a154605275328691849140915481946074ba74857385847565846184a5746052b7328532753284914091658154819460321074857385847584914091548153215021719061902190946074ba84756052b7328532753240916581548192815321619021909460321074ba73858475b2536052b732853275326581548192815321749061902190321074ba7385b2536052b73285327532849165819281852153216190219094609210321073852185b253605275326581928132518521532121902185658273827082928185212180)) = box21998_8_gram49_run0 := by decide +kernel

private def box21998_8_gram49_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_8_gram49_run0.bind (run row21998Orientation.signs 32 0x40a940a550a4a094a054a5b3a093a573a073a9b2a3b2a072a932709140919781a3219460a287a154b25371536052409194815481a941a841a34140319460847543756584a574a154605275328691849140915481946074ba74857385847565846184a5746052b7328532753284914091658154819460321074857385847584914091548153215021719061902190946074ba84756052b7328532753240916581548192815321619021909460321074ba73858475b2536052b732853275326581548192815321749061902190321074ba7385b253))).map Grid.toRows)
private def box21998_8_gram49_run32 : Option (Grid 12) := box21998_8_gram49_run32Rows.map Grid.ofRows
private theorem box21998_8_gram49_run32_eq : (box21998_8_gram49_run0.bind (run row21998Orientation.signs 32 0x40a940a550a4a094a054a5b3a093a573a073a9b2a3b2a072a932709140919781a3219460a287a154b25371536052409194815481a941a841a34140319460847543756584a574a154605275328691849140915481946074ba74857385847565846184a5746052b7328532753284914091658154819460321074857385847584914091548153215021719061902190946074ba84756052b7328532753240916581548192815321619021909460321074ba73858475b2536052b732853275326581548192815321749061902190321074ba7385b253)) = box21998_8_gram49_run32 := by decide +kernel

private def box21998_8_gram49_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_8_gram49_run32.bind (run row21998Orientation.signs 32 0x40a940a550a4a094a054a5b3a093a573a073a9b2a3b2a072a932709140919781a3219460a287a154b25371536052409194815481a941a841a34140319460847543756584a574a154605275328691849140915481946074ba74857385847565846184a5746052b7328532753284914091658154819460321074857385847584914091548153215021719061902190946074ba8475))).map Grid.toRows)
private def box21998_8_gram49_run64 : Option (Grid 12) := box21998_8_gram49_run64Rows.map Grid.ofRows
private theorem box21998_8_gram49_run64_eq : (box21998_8_gram49_run32.bind (run row21998Orientation.signs 32 0x40a940a550a4a094a054a5b3a093a573a073a9b2a3b2a072a932709140919781a3219460a287a154b25371536052409194815481a941a841a34140319460847543756584a574a154605275328691849140915481946074ba74857385847565846184a5746052b7328532753284914091658154819460321074857385847584914091548153215021719061902190946074ba8475)) = box21998_8_gram49_run64 := by decide +kernel

private def box21998_8_gram49_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_8_gram49_run64.bind (run row21998Orientation.signs 32 0x40a940a550a4a094a054a5b3a093a573a073a9b2a3b2a072a932709140919781a3219460a287a154b25371536052409194815481a941a841a34140319460847543756584a574a154605275328691849140915481))).map Grid.toRows)
private def box21998_8_gram49_run96 : Option (Grid 12) := box21998_8_gram49_run96Rows.map Grid.ofRows
private theorem box21998_8_gram49_run96_eq : (box21998_8_gram49_run64.bind (run row21998Orientation.signs 32 0x40a940a550a4a094a054a5b3a093a573a073a9b2a3b2a072a932709140919781a3219460a287a154b25371536052409194815481a941a841a34140319460847543756584a574a154605275328691849140915481)) = box21998_8_gram49_run96 := by decide +kernel

private def box21998_8_gram49_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_8_gram49_run96.bind (run row21998Orientation.signs 10 0x40a940a550a4a094a054a5b3a093a573a073a9b2))).map Grid.toRows)
private def box21998_8_gram49_run128 : Option (Grid 12) := box21998_8_gram49_run128Rows.map Grid.ofRows
private theorem box21998_8_gram49_run128_eq : (box21998_8_gram49_run96.bind (run row21998Orientation.signs 10 0x40a940a550a4a094a054a5b3a093a573a073a9b2)) = box21998_8_gram49_run128 := by decide +kernel

private theorem box21998_8_gram49_run : box21998_8_gram39_right.bind (run row21998Orientation.signs 138 0x40a940a550a4a094a054a5b3a093a573a073a9b2a3b2a072a932709140919781a3219460a287a154b25371536052409194815481a941a841a34140319460847543756584a574a154605275328691849140915481946074ba74857385847565846184a5746052b7328532753284914091658154819460321074857385847584914091548153215021719061902190946074ba84756052b7328532753240916581548192815321619021909460321074ba73858475b2536052b732853275326581548192815321749061902190321074ba7385b2536052b73285327532849165819281852153216190219094609210321073852185b253605275326581928132518521532121902185658273827082928185212180) = box21998_8_gram49_run128 :=
  run_from_eq row21998Orientation.signs 32 106 0x40a940a550a4a094a054a5b3a093a573a073a9b2a3b2a072a932709140919781a3219460a287a154b25371536052409194815481a941a841a34140319460847543756584a574a154605275328691849140915481946074ba74857385847565846184a5746052b7328532753284914091658154819460321074857385847584914091548153215021719061902190946074ba84756052b7328532753240916581548192815321619021909460321074ba73858475b2536052b732853275326581548192815321749061902190321074ba7385b2536052b73285327532849165819281852153216190219094609210321073852185b253605275326581928132518521532121902185658273827082928185212180 box21998_8_gram49_run0_eq (run_from_eq row21998Orientation.signs 32 74 0x40a940a550a4a094a054a5b3a093a573a073a9b2a3b2a072a932709140919781a3219460a287a154b25371536052409194815481a941a841a34140319460847543756584a574a154605275328691849140915481946074ba74857385847565846184a5746052b7328532753284914091658154819460321074857385847584914091548153215021719061902190946074ba84756052b7328532753240916581548192815321619021909460321074ba73858475b2536052b732853275326581548192815321749061902190321074ba7385b253 box21998_8_gram49_run32_eq (run_from_eq row21998Orientation.signs 32 42 0x40a940a550a4a094a054a5b3a093a573a073a9b2a3b2a072a932709140919781a3219460a287a154b25371536052409194815481a941a841a34140319460847543756584a574a154605275328691849140915481946074ba74857385847565846184a5746052b7328532753284914091658154819460321074857385847584914091548153215021719061902190946074ba8475 box21998_8_gram49_run64_eq (run_from_eq row21998Orientation.signs 32 10 0x40a940a550a4a094a054a5b3a093a573a073a9b2a3b2a072a932709140919781a3219460a287a154b25371536052409194815481a941a841a34140319460847543756584a574a154605275328691849140915481 box21998_8_gram49_run96_eq (box21998_8_gram49_run128_eq))))

def box21998_8_gram49 : Tree 12 := .close 138 0x40a940a550a4a094a054a5b3a093a573a073a9b2a3b2a072a932709140919781a3219460a287a154b25371536052409194815481a941a841a34140319460847543756584a574a154605275328691849140915481946074ba74857385847565846184a5746052b7328532753284914091658154819460321074857385847584914091548153215021719061902190946074ba84756052b7328532753240916581548192815321619021909460321074ba73858475b2536052b732853275326581548192815321749061902190321074ba7385b2536052b73285327532849165819281852153216190219094609210321073852185b253605275326581928132518521532121902185658273827082928185212180
private theorem box21998_8_gram49_checked : box21998_8_gram49.checkToFrom row21998Orientation.signs (fun _ => false) box21998_8_gram39_right = true :=
  Tree.checkToFrom_close_eq box21998_8_gram49_run (by decide +kernel)

def box21998_8_gram39 : Tree 12 := .split 3 0x913090838130 2 8 (134176365169024) box21998_8_gram40 box21998_8_gram49
private theorem box21998_8_gram39_checked : box21998_8_gram39.checkToFrom row21998Orientation.signs (fun _ => false) box21998_8_gram37_right = true :=
  Tree.checkToFrom_split_eq box21998_8_gram39_run box21998_8_gram39_left_eq box21998_8_gram39_right_eq box21998_8_gram40_checked box21998_8_gram49_checked

def box21998_8_gram37 : Tree 12 := .split 2 0x97837382 0 8 (184542985463034) box21998_8_gram38 box21998_8_gram39
private theorem box21998_8_gram37_checked : box21998_8_gram37.checkToFrom row21998Orientation.signs (fun _ => false) box21998_8_gram36_left = true :=
  Tree.checkToFrom_split_eq box21998_8_gram37_run box21998_8_gram37_left_eq box21998_8_gram37_right_eq box21998_8_gram38_checked box21998_8_gram39_checked

private def box21998_8_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_8_gram36_right.bind (run row21998Orientation.signs 12 0x815281328291325121909120921021859283853291329281))).map Grid.toRows)
private def box21998_8_gram50_run0 : Option (Grid 12) := box21998_8_gram50_run0Rows.map Grid.ofRows
private theorem box21998_8_gram50_run0_eq : (box21998_8_gram36_right.bind (run row21998Orientation.signs 12 0x815281328291325121909120921021859283853291329281)) = box21998_8_gram50_run0 := by decide +kernel

private theorem box21998_8_gram50_run : box21998_8_gram36_right.bind (run row21998Orientation.signs 12 0x815281328291325121909120921021859283853291329281) = box21998_8_gram50_run0 :=
  box21998_8_gram50_run0_eq

def box21998_8_gram50 : Tree 12 := .close 12 0x815281328291325121909120921021859283853291329281
private theorem box21998_8_gram50_checked : box21998_8_gram50.checkToFrom row21998Orientation.signs (fun _ => false) box21998_8_gram36_right = true :=
  Tree.checkToFrom_close_eq box21998_8_gram50_run (by decide +kernel)

def box21998_8_gram36 : Tree 12 := .split 4 0x9083918081308410 2 8 (156565431323211) box21998_8_gram37 box21998_8_gram50
private theorem box21998_8_gram36_checked : box21998_8_gram36.checkToFrom row21998Orientation.signs (fun _ => false) box21998_8_gram34_right = true :=
  Tree.checkToFrom_split_eq box21998_8_gram36_run box21998_8_gram36_left_eq box21998_8_gram36_right_eq box21998_8_gram37_checked box21998_8_gram50_checked

def box21998_8_gram34 : Tree 12 := .split 0 0x0 0 8 (161973164625161) box21998_8_gram35 box21998_8_gram36
theorem box21998_8_gram34_checked : box21998_8_gram34.checkToFrom row21998Orientation.signs (fun _ => false) box21998_8_gram2_right = true :=
  Tree.checkToFrom_split_eq box21998_8_gram34_run box21998_8_gram34_left_eq box21998_8_gram34_right_eq box21998_8_gram35_checked box21998_8_gram36_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
