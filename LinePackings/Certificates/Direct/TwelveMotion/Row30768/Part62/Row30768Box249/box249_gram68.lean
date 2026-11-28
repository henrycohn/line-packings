module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part62.Row30768Box249.Bounds

public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part62.Row30768Box249.Bounds

/-! # Motion replay on coherence interval 249
-/

@[expose] public section
namespace LinePackings.Certificates.Direct.TwelveMotion.Row30768
open Census Census.PackedDisk RankThreeGram

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box249_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box249_gram56_right.bind (run (encodedSigns sides) 32 0x43a6b186a57486726381b871a73176316431a143867243a6b186a1866381b8717631643143a6b186b8a5739486726381b87194518731763175316431819573947154a89391836381945181959183753175909170a950819573947154918390838053708250418731753140317590a9539853a053905380534351))).map Grid.toRows)
private def box249_gram68_run0 : Option (Grid 12) := box249_gram68_run0Rows.map Grid.ofRows
private theorem box249_gram68_run0_eq : (box249_gram56_right.bind (run (encodedSigns sides) 32 0x43a6b186a57486726381b871a73176316431a143867243a6b186a1866381b8717631643143a6b186b8a5739486726381b87194518731763175316431819573947154a89391836381945181959183753175909170a950819573947154918390838053708250418731753140317590a9539853a053905380534351)) = box249_gram68_run0 := by decide +kernel

private def box249_gram68_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box249_gram68_run0.bind (run (encodedSigns sides) 29 0x43a6b186a57486726381b871a73176316431a143867243a6b186a1866381b8717631643143a6b186b8a5739486726381b8719451873176317531))).map Grid.toRows)
private def box249_gram68_run32 : Option (Grid 12) := box249_gram68_run32Rows.map Grid.ofRows
private theorem box249_gram68_run32_eq : (box249_gram68_run0.bind (run (encodedSigns sides) 29 0x43a6b186a57486726381b871a73176316431a143867243a6b186a1866381b8717631643143a6b186b8a5739486726381b8719451873176317531)) = box249_gram68_run32 := by decide +kernel

private theorem box249_gram68_run : box249_gram56_right.bind (run (encodedSigns sides) 61 0x43a6b186a57486726381b871a73176316431a143867243a6b186a1866381b8717631643143a6b186b8a5739486726381b87194518731763175316431819573947154a89391836381945181959183753175909170a950819573947154918390838053708250418731753140317590a9539853a053905380534351) = box249_gram68_run32 :=
  run_from_eq (encodedSigns sides) 32 29 0x43a6b186a57486726381b871a73176316431a143867243a6b186a1866381b8717631643143a6b186b8a5739486726381b87194518731763175316431819573947154a89391836381945181959183753175909170a950819573947154918390838053708250418731753140317590a9539853a053905380534351 box249_gram68_run0_eq (box249_gram68_run32_eq)

private def box249_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box249_gram68_run32 0 0 1 3 (40493752465329) false).map Grid.toRows)
private def box249_gram68_left : Option (Grid 12) := box249_gram68_leftRows.map Grid.ofRows
private theorem box249_gram68_left_eq : splitChild? (encodedSigns sides) box249_gram68_run32 0 0 1 3 (40493752465329) false = box249_gram68_left := by decide +kernel

private def box249_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box249_gram68_run32 0 0 1 3 (40493752465329) true).map Grid.toRows)
private def box249_gram68_right : Option (Grid 12) := box249_gram68_rightRows.map Grid.ofRows
private theorem box249_gram68_right_eq : splitChild? (encodedSigns sides) box249_gram68_run32 0 0 1 3 (40493752465329) true = box249_gram68_right := by decide +kernel

private def box249_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box249_gram68_left.bind (run (encodedSigns sides) 28 0x653165baa6b865a8b597b8a563a59785a574a893a793a953a7439743a64386726381b8715371735143518731763175316531643173104310))).map Grid.toRows)
private def box249_gram69_run0 : Option (Grid 12) := box249_gram69_run0Rows.map Grid.ofRows
private theorem box249_gram69_run0_eq : (box249_gram68_left.bind (run (encodedSigns sides) 28 0x653165baa6b865a8b597b8a563a59785a574a893a793a953a7439743a64386726381b8715371735143518731763175316531643173104310)) = box249_gram69_run0 := by decide +kernel

private theorem box249_gram69_run : box249_gram68_left.bind (run (encodedSigns sides) 28 0x653165baa6b865a8b597b8a563a59785a574a893a793a953a7439743a64386726381b8715371735143518731763175316531643173104310) = box249_gram69_run0 :=
  box249_gram69_run0_eq

def box249_gram69 : Tree 12 := .close 28 0x653165baa6b865a8b597b8a563a59785a574a893a793a953a7439743a64386726381b8715371735143518731763175316531643173104310
private theorem box249_gram69_checked : box249_gram69.checkToFrom (encodedSigns sides) (finish box249Bounds) box249_gram68_left = true :=
  Tree.checkToFrom_close_eq box249_gram69_run (by decide +kernel)

private def box249_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box249_gram68_right.bind (run (encodedSigns sides) 32 0xa8b68672b8a1a681b8617631b1a8b186b8a5819563a4a5747154a8938793a9539853a943a143867263815341a731763175316431b59043a6a1868195a98573947154879391839083a14386726381b07194515041763175316431803140317590917043a6b1868195739471549183908370828672b0916381b871435187317631753164318031))).map Grid.toRows)
private def box249_gram70_run0 : Option (Grid 12) := box249_gram70_run0Rows.map Grid.ofRows
private theorem box249_gram70_run0_eq : (box249_gram68_right.bind (run (encodedSigns sides) 32 0xa8b68672b8a1a681b8617631b1a8b186b8a5819563a4a5747154a8938793a9539853a943a143867263815341a731763175316431b59043a6a1868195a98573947154879391839083a14386726381b07194515041763175316431803140317590917043a6b1868195739471549183908370828672b0916381b871435187317631753164318031)) = box249_gram70_run0 := by decide +kernel

private def box249_gram70_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box249_gram70_run0.bind (run (encodedSigns sides) 32 0xa8b68672b8a1a681b8617631b1a8b186b8a5819563a4a5747154a8938793a9539853a943a143867263815341a731763175316431b59043a6a1868195a9857394715487939183))).map Grid.toRows)
private def box249_gram70_run32 : Option (Grid 12) := box249_gram70_run32Rows.map Grid.ofRows
private theorem box249_gram70_run32_eq : (box249_gram70_run0.bind (run (encodedSigns sides) 32 0xa8b68672b8a1a681b8617631b1a8b186b8a5819563a4a5747154a8938793a9539853a943a143867263815341a731763175316431b59043a6a1868195a9857394715487939183)) = box249_gram70_run32 := by decide +kernel

private def box249_gram70_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box249_gram70_run32.bind (run (encodedSigns sides) 3 0xa8b68672b8a1))).map Grid.toRows)
private def box249_gram70_run64 : Option (Grid 12) := box249_gram70_run64Rows.map Grid.ofRows
private theorem box249_gram70_run64_eq : (box249_gram70_run32.bind (run (encodedSigns sides) 3 0xa8b68672b8a1)) = box249_gram70_run64 := by decide +kernel

private theorem box249_gram70_run : box249_gram68_right.bind (run (encodedSigns sides) 67 0xa8b68672b8a1a681b8617631b1a8b186b8a5819563a4a5747154a8938793a9539853a943a143867263815341a731763175316431b59043a6a1868195a98573947154879391839083a14386726381b07194515041763175316431803140317590917043a6b1868195739471549183908370828672b0916381b871435187317631753164318031) = box249_gram70_run64 :=
  run_from_eq (encodedSigns sides) 32 35 0xa8b68672b8a1a681b8617631b1a8b186b8a5819563a4a5747154a8938793a9539853a943a143867263815341a731763175316431b59043a6a1868195a98573947154879391839083a14386726381b07194515041763175316431803140317590917043a6b1868195739471549183908370828672b0916381b871435187317631753164318031 box249_gram70_run0_eq (run_from_eq (encodedSigns sides) 32 3 0xa8b68672b8a1a681b8617631b1a8b186b8a5819563a4a5747154a8938793a9539853a943a143867263815341a731763175316431b59043a6a1868195a9857394715487939183 box249_gram70_run32_eq (box249_gram70_run64_eq))

def box249_gram70 : Tree 12 := .close 67 0xa8b68672b8a1a681b8617631b1a8b186b8a5819563a4a5747154a8938793a9539853a943a143867263815341a731763175316431b59043a6a1868195a98573947154879391839083a14386726381b07194515041763175316431803140317590917043a6b1868195739471549183908370828672b0916381b871435187317631753164318031
private theorem box249_gram70_checked : box249_gram70.checkToFrom (encodedSigns sides) (finish box249Bounds) box249_gram68_right = true :=
  Tree.checkToFrom_close_eq box249_gram70_run (by decide +kernel)

def box249_gram68 : Tree 12 := .split 61 0x43a6b186a57486726381b871a73176316431a143867243a6b186a1866381b8717631643143a6b186b8a5739486726381b87194518731763175316431819573947154a89391836381945181959183753175909170a950819573947154918390838053708250418731753140317590a9539853a053905380534351 1 3 (40493752465329) box249_gram69 box249_gram70
theorem box249_gram68_checked : box249_gram68.checkToFrom (encodedSigns sides) (finish box249Bounds) box249_gram56_right = true :=
  Tree.checkToFrom_split_eq box249_gram68_run box249_gram68_left_eq box249_gram68_right_eq box249_gram69_checked box249_gram70_checked

end LinePackings.Certificates.Direct.TwelveMotion.Row30768
