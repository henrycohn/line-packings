module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part63.Row30768Box253.Bounds

public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part63.Row30768Box253.Bounds

/-! # Motion replay on coherence interval 253
-/

@[expose] public section
namespace LinePackings.Certificates.Direct.TwelveMotion.Row30768
open Census Census.PackedDisk RankThreeGram

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box253_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box253_gram2_right.bind (run (encodedSigns sides) 4 0x7394a15360212130))).map Grid.toRows)
private def box253_gram94_run0 : Option (Grid 12) := box253_gram94_run0Rows.map Grid.ofRows
private theorem box253_gram94_run0_eq : (box253_gram2_right.bind (run (encodedSigns sides) 4 0x7394a15360212130)) = box253_gram94_run0 := by decide +kernel

private theorem box253_gram94_run : box253_gram2_right.bind (run (encodedSigns sides) 4 0x7394a15360212130) = box253_gram94_run0 :=
  box253_gram94_run0_eq

private def box253_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box253_gram94_run0 0 0 1 3 (92520580644557) false).map Grid.toRows)
private def box253_gram94_left : Option (Grid 12) := box253_gram94_leftRows.map Grid.ofRows
private theorem box253_gram94_left_eq : splitChild? (encodedSigns sides) box253_gram94_run0 0 0 1 3 (92520580644557) false = box253_gram94_left := by decide +kernel

private def box253_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box253_gram94_run0 0 0 1 3 (92520580644557) true).map Grid.toRows)
private def box253_gram94_right : Option (Grid 12) := box253_gram94_rightRows.map Grid.ofRows
private theorem box253_gram94_right_eq : splitChild? (encodedSigns sides) box253_gram94_run0 0 0 1 3 (92520580644557) true = box253_gram94_right := by decide +kernel

private def box253_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box253_gram94_left.bind (run (encodedSigns sides) 13 0x8095985350615341603165a843a6a863638164516531a0316310))).map Grid.toRows)
private def box253_gram95_run0 : Option (Grid 12) := box253_gram95_run0Rows.map Grid.ofRows
private theorem box253_gram95_run0_eq : (box253_gram94_left.bind (run (encodedSigns sides) 13 0x8095985350615341603165a843a6a863638164516531a0316310)) = box253_gram95_run0 := by decide +kernel

private theorem box253_gram95_run : box253_gram94_left.bind (run (encodedSigns sides) 13 0x8095985350615341603165a843a6a863638164516531a0316310) = box253_gram95_run0 :=
  box253_gram95_run0_eq

private def box253_gram95_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box253_gram95_run0 0 0 3 5 (-112815226308143) false).map Grid.toRows)
private def box253_gram95_left : Option (Grid 12) := box253_gram95_leftRows.map Grid.ofRows
private theorem box253_gram95_left_eq : splitChild? (encodedSigns sides) box253_gram95_run0 0 0 3 5 (-112815226308143) false = box253_gram95_left := by decide +kernel

private def box253_gram95_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box253_gram95_run0 0 0 3 5 (-112815226308143) true).map Grid.toRows)
private def box253_gram95_right : Option (Grid 12) := box253_gram95_rightRows.map Grid.ofRows
private theorem box253_gram95_right_eq : splitChild? (encodedSigns sides) box253_gram95_run0 0 0 3 5 (-112815226308143) true = box253_gram95_right := by decide +kernel

private def box253_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box253_gram95_left.bind (run (encodedSigns sides) 32 0xb0977094b0749743708287b1b891b871b4518731403197b0b590b570917075407310b1a8409743a681958095948571a47394a8939183908398537082b8918491b091a6816381b07150615341a73187316531403187909170731065a8b1a843a663a581a58095948571a47394b0a3a89391839083a9537082a7b1b8918491a6816381a54187907310b1a881a6b3a58095a98594859184b89391839083a56384639853a15380535061645143516531))).map Grid.toRows)
private def box253_gram96_run0 : Option (Grid 12) := box253_gram96_run0Rows.map Grid.ofRows
private theorem box253_gram96_run0_eq : (box253_gram95_left.bind (run (encodedSigns sides) 32 0xb0977094b0749743708287b1b891b871b4518731403197b0b590b570917075407310b1a8409743a681958095948571a47394a8939183908398537082b8918491b091a6816381b07150615341a73187316531403187909170731065a8b1a843a663a581a58095948571a47394b0a3a89391839083a9537082a7b1b8918491a6816381a54187907310b1a881a6b3a58095a98594859184b89391839083a56384639853a15380535061645143516531)) = box253_gram96_run0 := by decide +kernel

private def box253_gram96_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box253_gram96_run0.bind (run (encodedSigns sides) 32 0xb0977094b0749743708287b1b891b871b4518731403197b0b590b570917075407310b1a8409743a681958095948571a47394a8939183908398537082b8918491b091a6816381b07150615341a73187316531403187909170731065a8b1a843a663a581a58095948571a47394b0a3))).map Grid.toRows)
private def box253_gram96_run32 : Option (Grid 12) := box253_gram96_run32Rows.map Grid.ofRows
private theorem box253_gram96_run32_eq : (box253_gram96_run0.bind (run (encodedSigns sides) 32 0xb0977094b0749743708287b1b891b871b4518731403197b0b590b570917075407310b1a8409743a681958095948571a47394a8939183908398537082b8918491b091a6816381b07150615341a73187316531403187909170731065a8b1a843a663a581a58095948571a47394b0a3)) = box253_gram96_run32 := by decide +kernel

private def box253_gram96_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box253_gram96_run32.bind (run (encodedSigns sides) 23 0xb0977094b0749743708287b1b891b871b4518731403197b0b590b570917075407310b1a8409743a6819580959485))).map Grid.toRows)
private def box253_gram96_run64 : Option (Grid 12) := box253_gram96_run64Rows.map Grid.ofRows
private theorem box253_gram96_run64_eq : (box253_gram96_run32.bind (run (encodedSigns sides) 23 0xb0977094b0749743708287b1b891b871b4518731403197b0b590b570917075407310b1a8409743a6819580959485)) = box253_gram96_run64 := by decide +kernel

private theorem box253_gram96_run : box253_gram95_left.bind (run (encodedSigns sides) 87 0xb0977094b0749743708287b1b891b871b4518731403197b0b590b570917075407310b1a8409743a681958095948571a47394a8939183908398537082b8918491b091a6816381b07150615341a73187316531403187909170731065a8b1a843a663a581a58095948571a47394b0a3a89391839083a9537082a7b1b8918491a6816381a54187907310b1a881a6b3a58095a98594859184b89391839083a56384639853a15380535061645143516531) = box253_gram96_run64 :=
  run_from_eq (encodedSigns sides) 32 55 0xb0977094b0749743708287b1b891b871b4518731403197b0b590b570917075407310b1a8409743a681958095948571a47394a8939183908398537082b8918491b091a6816381b07150615341a73187316531403187909170731065a8b1a843a663a581a58095948571a47394b0a3a89391839083a9537082a7b1b8918491a6816381a54187907310b1a881a6b3a58095a98594859184b89391839083a56384639853a15380535061645143516531 box253_gram96_run0_eq (run_from_eq (encodedSigns sides) 32 23 0xb0977094b0749743708287b1b891b871b4518731403197b0b590b570917075407310b1a8409743a681958095948571a47394a8939183908398537082b8918491b091a6816381b07150615341a73187316531403187909170731065a8b1a843a663a581a58095948571a47394b0a3 box253_gram96_run32_eq (box253_gram96_run64_eq))

def box253_gram96 : Tree 12 := .close 87 0xb0977094b0749743708287b1b891b871b4518731403197b0b590b570917075407310b1a8409743a681958095948571a47394a8939183908398537082b8918491b091a6816381b07150615341a73187316531403187909170731065a8b1a843a663a581a58095948571a47394b0a3a89391839083a9537082a7b1b8918491a6816381a54187907310b1a881a6b3a58095a98594859184b89391839083a56384639853a15380535061645143516531
private theorem box253_gram96_checked : box253_gram96.checkToFrom (encodedSigns sides) (finish box253Bounds) box253_gram95_left = true :=
  Tree.checkToFrom_close_eq box253_gram96_run (by decide +kernel)

private def box253_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box253_gram95_right.bind (run (encodedSigns sides) 12 0x735065a8a8937590a950b0a3b8939083a9539853a0538053))).map Grid.toRows)
private def box253_gram97_run0 : Option (Grid 12) := box253_gram97_run0Rows.map Grid.ofRows
private theorem box253_gram97_run0_eq : (box253_gram95_right.bind (run (encodedSigns sides) 12 0x735065a8a8937590a950b0a3b8939083a9539853a0538053)) = box253_gram97_run0 := by decide +kernel

private theorem box253_gram97_run : box253_gram95_right.bind (run (encodedSigns sides) 12 0x735065a8a8937590a950b0a3b8939083a9539853a0538053) = box253_gram97_run0 :=
  box253_gram97_run0_eq

private def box253_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box253_gram97_run0 0 0 1 3 (82162647483305) false).map Grid.toRows)
private def box253_gram97_left : Option (Grid 12) := box253_gram97_leftRows.map Grid.ofRows
private theorem box253_gram97_left_eq : splitChild? (encodedSigns sides) box253_gram97_run0 0 0 1 3 (82162647483305) false = box253_gram97_left := by decide +kernel

private def box253_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box253_gram97_run0 0 0 1 3 (82162647483305) true).map Grid.toRows)
private def box253_gram97_right : Option (Grid 12) := box253_gram97_rightRows.map Grid.ofRows
private theorem box253_gram97_right_eq : splitChild? (encodedSigns sides) box253_gram97_run0 0 0 1 3 (82162647483305) true = box253_gram97_right := by decide +kernel

private def box253_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box253_gram97_left.bind (run (encodedSigns sides) 2 0x91838153))).map Grid.toRows)
private def box253_gram98_run0 : Option (Grid 12) := box253_gram98_run0Rows.map Grid.ofRows
private theorem box253_gram98_run0_eq : (box253_gram97_left.bind (run (encodedSigns sides) 2 0x91838153)) = box253_gram98_run0 := by decide +kernel

private theorem box253_gram98_run : box253_gram97_left.bind (run (encodedSigns sides) 2 0x91838153) = box253_gram98_run0 :=
  box253_gram98_run0_eq

private def box253_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box253_gram98_run0 0 0 3 5 (-106377581414494) false).map Grid.toRows)
private def box253_gram98_left : Option (Grid 12) := box253_gram98_leftRows.map Grid.ofRows
private theorem box253_gram98_left_eq : splitChild? (encodedSigns sides) box253_gram98_run0 0 0 3 5 (-106377581414494) false = box253_gram98_left := by decide +kernel

private def box253_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box253_gram98_run0 0 0 3 5 (-106377581414494) true).map Grid.toRows)
private def box253_gram98_right : Option (Grid 12) := box253_gram98_rightRows.map Grid.ofRows
private theorem box253_gram98_right_eq : splitChild? (encodedSigns sides) box253_gram98_run0 0 0 3 5 (-106377581414494) true = box253_gram98_right := by decide +kernel

private def box253_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box253_gram98_left.bind (run (encodedSigns sides) 32 0x10b7b197b0977094b0747154908380537082b0915041873187907590b490b470974075407310b1a8409794857154b0a3a893a9537082b891b071b451a5418431403187907590b1a8b3a5819590839853a1539153a053805343515031))).map Grid.toRows)
private def box253_gram99_run0 : Option (Grid 12) := box253_gram99_run0Rows.map Grid.ofRows
private theorem box253_gram99_run0_eq : (box253_gram98_left.bind (run (encodedSigns sides) 32 0x10b7b197b0977094b0747154908380537082b0915041873187907590b490b470974075407310b1a8409794857154b0a3a893a9537082b891b071b451a5418431403187907590b1a8b3a5819590839853a1539153a053805343515031)) = box253_gram99_run0 := by decide +kernel

private def box253_gram99_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box253_gram99_run0.bind (run (encodedSigns sides) 14 0x10b7b197b0977094b0747154908380537082b0915041873187907590))).map Grid.toRows)
private def box253_gram99_run32 : Option (Grid 12) := box253_gram99_run32Rows.map Grid.ofRows
private theorem box253_gram99_run32_eq : (box253_gram99_run0.bind (run (encodedSigns sides) 14 0x10b7b197b0977094b0747154908380537082b0915041873187907590)) = box253_gram99_run32 := by decide +kernel

private theorem box253_gram99_run : box253_gram98_left.bind (run (encodedSigns sides) 46 0x10b7b197b0977094b0747154908380537082b0915041873187907590b490b470974075407310b1a8409794857154b0a3a893a9537082b891b071b451a5418431403187907590b1a8b3a5819590839853a1539153a053805343515031) = box253_gram99_run32 :=
  run_from_eq (encodedSigns sides) 32 14 0x10b7b197b0977094b0747154908380537082b0915041873187907590b490b470974075407310b1a8409794857154b0a3a893a9537082b891b071b451a5418431403187907590b1a8b3a5819590839853a1539153a053805343515031 box253_gram99_run0_eq (box253_gram99_run32_eq)

def box253_gram99 : Tree 12 := .close 46 0x10b7b197b0977094b0747154908380537082b0915041873187907590b490b470974075407310b1a8409794857154b0a3a893a9537082b891b071b451a5418431403187907590b1a8b3a5819590839853a1539153a053805343515031
private theorem box253_gram99_checked : box253_gram99.checkToFrom (encodedSigns sides) (finish box253Bounds) box253_gram98_left = true :=
  Tree.checkToFrom_close_eq box253_gram99_run (by decide +kernel)

private def box253_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box253_gram98_right.bind (run (encodedSigns sides) 30 0x91b7b197b1868672b89176319170975073507540731040977154708287907590975094507540b1a87082403187909083985391538153805343515031))).map Grid.toRows)
private def box253_gram100_run0 : Option (Grid 12) := box253_gram100_run0Rows.map Grid.ofRows
private theorem box253_gram100_run0_eq : (box253_gram98_right.bind (run (encodedSigns sides) 30 0x91b7b197b1868672b89176319170975073507540731040977154708287907590975094507540b1a87082403187909083985391538153805343515031)) = box253_gram100_run0 := by decide +kernel

private theorem box253_gram100_run : box253_gram98_right.bind (run (encodedSigns sides) 30 0x91b7b197b1868672b89176319170975073507540731040977154708287907590975094507540b1a87082403187909083985391538153805343515031) = box253_gram100_run0 :=
  box253_gram100_run0_eq

def box253_gram100 : Tree 12 := .close 30 0x91b7b197b1868672b89176319170975073507540731040977154708287907590975094507540b1a87082403187909083985391538153805343515031
private theorem box253_gram100_checked : box253_gram100.checkToFrom (encodedSigns sides) (finish box253Bounds) box253_gram98_right = true :=
  Tree.checkToFrom_close_eq box253_gram100_run (by decide +kernel)

def box253_gram98 : Tree 12 := .split 2 0x91838153 3 5 (-106377581414494) box253_gram99 box253_gram100
private theorem box253_gram98_checked : box253_gram98.checkToFrom (encodedSigns sides) (finish box253Bounds) box253_gram97_left = true :=
  Tree.checkToFrom_split_eq box253_gram98_run box253_gram98_left_eq box253_gram98_right_eq box253_gram99_checked box253_gram100_checked

private def box253_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box253_gram97_right.bind (run (encodedSigns sides) 32 0x70b6b0959083805380927082807260729281b0715041b570927091702170975075402130762040979485709492747154879376437062b091b0715061763160314031759042909170975092507540731065a8b1a8409784a643a6948571a473947094a89390838463a95380537082b8918791a681638150616451a541a7316031403173509150731065a8b1a843a6a186948571a4a8939283908384638163a953a153915380536381506164514351a541a73186316531a13073106310))).map Grid.toRows)
private def box253_gram101_run0 : Option (Grid 12) := box253_gram101_run0Rows.map Grid.ofRows
private theorem box253_gram101_run0_eq : (box253_gram97_right.bind (run (encodedSigns sides) 32 0x70b6b0959083805380927082807260729281b0715041b570927091702170975075402130762040979485709492747154879376437062b091b0715061763160314031759042909170975092507540731065a8b1a8409784a643a6948571a473947094a89390838463a95380537082b8918791a681638150616451a541a7316031403173509150731065a8b1a843a6a186948571a4a8939283908384638163a953a153915380536381506164514351a541a73186316531a13073106310)) = box253_gram101_run0 := by decide +kernel

private def box253_gram101_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box253_gram101_run0.bind (run (encodedSigns sides) 32 0x70b6b0959083805380927082807260729281b0715041b570927091702170975075402130762040979485709492747154879376437062b091b0715061763160314031759042909170975092507540731065a8b1a8409784a643a6948571a473947094a89390838463a95380537082b8918791a681638150616451a541))).map Grid.toRows)
private def box253_gram101_run32 : Option (Grid 12) := box253_gram101_run32Rows.map Grid.ofRows
private theorem box253_gram101_run32_eq : (box253_gram101_run0.bind (run (encodedSigns sides) 32 0x70b6b0959083805380927082807260729281b0715041b570927091702170975075402130762040979485709492747154879376437062b091b0715061763160314031759042909170975092507540731065a8b1a8409784a643a6948571a473947094a89390838463a95380537082b8918791a681638150616451a541)) = box253_gram101_run32 := by decide +kernel

private def box253_gram101_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box253_gram101_run32.bind (run (encodedSigns sides) 30 0x70b6b0959083805380927082807260729281b0715041b570927091702170975075402130762040979485709492747154879376437062b091b0715061))).map Grid.toRows)
private def box253_gram101_run64 : Option (Grid 12) := box253_gram101_run64Rows.map Grid.ofRows
private theorem box253_gram101_run64_eq : (box253_gram101_run32.bind (run (encodedSigns sides) 30 0x70b6b0959083805380927082807260729281b0715041b570927091702170975075402130762040979485709492747154879376437062b091b0715061)) = box253_gram101_run64 := by decide +kernel

private theorem box253_gram101_run : box253_gram97_right.bind (run (encodedSigns sides) 94 0x70b6b0959083805380927082807260729281b0715041b570927091702170975075402130762040979485709492747154879376437062b091b0715061763160314031759042909170975092507540731065a8b1a8409784a643a6948571a473947094a89390838463a95380537082b8918791a681638150616451a541a7316031403173509150731065a8b1a843a6a186948571a4a8939283908384638163a953a153915380536381506164514351a541a73186316531a13073106310) = box253_gram101_run64 :=
  run_from_eq (encodedSigns sides) 32 62 0x70b6b0959083805380927082807260729281b0715041b570927091702170975075402130762040979485709492747154879376437062b091b0715061763160314031759042909170975092507540731065a8b1a8409784a643a6948571a473947094a89390838463a95380537082b8918791a681638150616451a541a7316031403173509150731065a8b1a843a6a186948571a4a8939283908384638163a953a153915380536381506164514351a541a73186316531a13073106310 box253_gram101_run0_eq (run_from_eq (encodedSigns sides) 32 30 0x70b6b0959083805380927082807260729281b0715041b570927091702170975075402130762040979485709492747154879376437062b091b0715061763160314031759042909170975092507540731065a8b1a8409784a643a6948571a473947094a89390838463a95380537082b8918791a681638150616451a541 box253_gram101_run32_eq (box253_gram101_run64_eq))

def box253_gram101 : Tree 12 := .close 94 0x70b6b0959083805380927082807260729281b0715041b570927091702170975075402130762040979485709492747154879376437062b091b0715061763160314031759042909170975092507540731065a8b1a8409784a643a6948571a473947094a89390838463a95380537082b8918791a681638150616451a541a7316031403173509150731065a8b1a843a6a186948571a4a8939283908384638163a953a153915380536381506164514351a541a73186316531a13073106310
private theorem box253_gram101_checked : box253_gram101.checkToFrom (encodedSigns sides) (finish box253Bounds) box253_gram97_right = true :=
  Tree.checkToFrom_close_eq box253_gram101_run (by decide +kernel)

def box253_gram97 : Tree 12 := .split 12 0x735065a8a8937590a950b0a3b8939083a9539853a0538053 1 3 (82162647483305) box253_gram98 box253_gram101
private theorem box253_gram97_checked : box253_gram97.checkToFrom (encodedSigns sides) (finish box253Bounds) box253_gram95_right = true :=
  Tree.checkToFrom_split_eq box253_gram97_run box253_gram97_left_eq box253_gram97_right_eq box253_gram98_checked box253_gram101_checked

def box253_gram95 : Tree 12 := .split 13 0x8095985350615341603165a843a6a863638164516531a0316310 3 5 (-112815226308143) box253_gram96 box253_gram97
private theorem box253_gram95_checked : box253_gram95.checkToFrom (encodedSigns sides) (finish box253Bounds) box253_gram94_left = true :=
  Tree.checkToFrom_split_eq box253_gram95_run box253_gram95_left_eq box253_gram95_right_eq box253_gram96_checked box253_gram97_checked

private def box253_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box253_gram94_right.bind (run (encodedSigns sides) 22 0x8072879170918721917071a4908381639853a153915380535361806150616351a73165316021213073106310))).map Grid.toRows)
private def box253_gram102_run0 : Option (Grid 12) := box253_gram102_run0Rows.map Grid.ofRows
private theorem box253_gram102_run0_eq : (box253_gram94_right.bind (run (encodedSigns sides) 22 0x8072879170918721917071a4908381639853a153915380535361806150616351a73165316021213073106310)) = box253_gram102_run0 := by decide +kernel

private theorem box253_gram102_run : box253_gram94_right.bind (run (encodedSigns sides) 22 0x8072879170918721917071a4908381639853a153915380535361806150616351a73165316021213073106310) = box253_gram102_run0 :=
  box253_gram102_run0_eq

def box253_gram102 : Tree 12 := .close 22 0x8072879170918721917071a4908381639853a153915380535361806150616351a73165316021213073106310
private theorem box253_gram102_checked : box253_gram102.checkToFrom (encodedSigns sides) (finish box253Bounds) box253_gram94_right = true :=
  Tree.checkToFrom_close_eq box253_gram102_run (by decide +kernel)

def box253_gram94 : Tree 12 := .split 4 0x7394a15360212130 1 3 (92520580644557) box253_gram95 box253_gram102
theorem box253_gram94_checked : box253_gram94.checkToFrom (encodedSigns sides) (finish box253Bounds) box253_gram2_right = true :=
  Tree.checkToFrom_split_eq box253_gram94_run box253_gram94_left_eq box253_gram94_right_eq box253_gram95_checked box253_gram102_checked

end LinePackings.Certificates.Direct.TwelveMotion.Row30768
