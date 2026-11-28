module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part62.Row30768Box250.Bounds

public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part62.Row30768Box250.Bounds

/-! # Motion replay on coherence interval 250
-/

@[expose] public section
namespace LinePackings.Certificates.Direct.TwelveMotion.Row30768
open Census Census.PackedDisk RankThreeGram

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box250_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box250_gram56_right.bind (run (encodedSigns sides) 32 0xb186a5748672b871a7317631a14343a6a186b8a56381643143a6739481957154a8939183a95386726381945176317531819573947154918386726381945187317631753175909170a95081957394715491839083805370826381504187317531403175909853a053905380534351))).map Grid.toRows)
private def box250_gram68_run0 : Option (Grid 12) := box250_gram68_run0Rows.map Grid.ofRows
private theorem box250_gram68_run0_eq : (box250_gram56_right.bind (run (encodedSigns sides) 32 0xb186a5748672b871a7317631a14343a6a186b8a56381643143a6739481957154a8939183a95386726381945176317531819573947154918386726381945187317631753175909170a95081957394715491839083805370826381504187317531403175909853a053905380534351)) = box250_gram68_run0 := by decide +kernel

private def box250_gram68_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box250_gram68_run0.bind (run (encodedSigns sides) 23 0xb186a5748672b871a7317631a14343a6a186b8a56381643143a6739481957154a8939183a9538672638194517631))).map Grid.toRows)
private def box250_gram68_run32 : Option (Grid 12) := box250_gram68_run32Rows.map Grid.ofRows
private theorem box250_gram68_run32_eq : (box250_gram68_run0.bind (run (encodedSigns sides) 23 0xb186a5748672b871a7317631a14343a6a186b8a56381643143a6739481957154a8939183a9538672638194517631)) = box250_gram68_run32 := by decide +kernel

private theorem box250_gram68_run : box250_gram56_right.bind (run (encodedSigns sides) 55 0xb186a5748672b871a7317631a14343a6a186b8a56381643143a6739481957154a8939183a95386726381945176317531819573947154918386726381945187317631753175909170a95081957394715491839083805370826381504187317531403175909853a053905380534351) = box250_gram68_run32 :=
  run_from_eq (encodedSigns sides) 32 23 0xb186a5748672b871a7317631a14343a6a186b8a56381643143a6739481957154a8939183a95386726381945176317531819573947154918386726381945187317631753175909170a95081957394715491839083805370826381504187317531403175909853a053905380534351 box250_gram68_run0_eq (box250_gram68_run32_eq)

private def box250_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box250_gram68_run32 0 0 1 3 (40553038025031) false).map Grid.toRows)
private def box250_gram68_left : Option (Grid 12) := box250_gram68_leftRows.map Grid.ofRows
private theorem box250_gram68_left_eq : splitChild? (encodedSigns sides) box250_gram68_run32 0 0 1 3 (40553038025031) false = box250_gram68_left := by decide +kernel

private def box250_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box250_gram68_run32 0 0 1 3 (40553038025031) true).map Grid.toRows)
private def box250_gram68_right : Option (Grid 12) := box250_gram68_rightRows.map Grid.ofRows
private theorem box250_gram68_right_eq : splitChild? (encodedSigns sides) box250_gram68_run32 0 0 1 3 (40553038025031) true = box250_gram68_right := by decide +kernel

private def box250_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box250_gram68_left.bind (run (encodedSigns sides) 28 0x653165baa6b865a8b597b8a563a59785a574a893a793a953a7439743a64386726381b8715371735143518731763175316531643173104310))).map Grid.toRows)
private def box250_gram69_run0 : Option (Grid 12) := box250_gram69_run0Rows.map Grid.ofRows
private theorem box250_gram69_run0_eq : (box250_gram68_left.bind (run (encodedSigns sides) 28 0x653165baa6b865a8b597b8a563a59785a574a893a793a953a7439743a64386726381b8715371735143518731763175316531643173104310)) = box250_gram69_run0 := by decide +kernel

private theorem box250_gram69_run : box250_gram68_left.bind (run (encodedSigns sides) 28 0x653165baa6b865a8b597b8a563a59785a574a893a793a953a7439743a64386726381b8715371735143518731763175316531643173104310) = box250_gram69_run0 :=
  box250_gram69_run0_eq

def box250_gram69 : Tree 12 := .close 28 0x653165baa6b865a8b597b8a563a59785a574a893a793a953a7439743a64386726381b8715371735143518731763175316531643173104310
private theorem box250_gram69_checked : box250_gram69.checkToFrom (encodedSigns sides) (finish box250Bounds) box250_gram68_left = true :=
  Tree.checkToFrom_close_eq box250_gram69_run (by decide +kernel)

private def box250_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box250_gram68_right.bind (run (encodedSigns sides) 32 0xa8b6b8a5a574a893a9539853a9438672a681b86194515341a73176317531b5909170b1a843a6a186b8a5819563a47394a574a893879391839083a943a143708286726381b0719451a73176316431917043a6b186a1868195a9857394715487939183a14386726381b8719451873176317531643143a6b186739470828672b0916381b87143518731763164318031))).map Grid.toRows)
private def box250_gram70_run0 : Option (Grid 12) := box250_gram70_run0Rows.map Grid.ofRows
private theorem box250_gram70_run0_eq : (box250_gram68_right.bind (run (encodedSigns sides) 32 0xa8b6b8a5a574a893a9539853a9438672a681b86194515341a73176317531b5909170b1a843a6a186b8a5819563a47394a574a893879391839083a943a143708286726381b0719451a73176316431917043a6b186a1868195a9857394715487939183a14386726381b8719451873176317531643143a6b186739470828672b0916381b87143518731763164318031)) = box250_gram70_run0 := by decide +kernel

private def box250_gram70_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box250_gram70_run0.bind (run (encodedSigns sides) 32 0xa8b6b8a5a574a893a9539853a9438672a681b86194515341a73176317531b5909170b1a843a6a186b8a5819563a47394a574a893879391839083a943a143708286726381b0719451a73176316431))).map Grid.toRows)
private def box250_gram70_run32 : Option (Grid 12) := box250_gram70_run32Rows.map Grid.ofRows
private theorem box250_gram70_run32_eq : (box250_gram70_run0.bind (run (encodedSigns sides) 32 0xa8b6b8a5a574a893a9539853a9438672a681b86194515341a73176317531b5909170b1a843a6a186b8a5819563a47394a574a893879391839083a943a143708286726381b0719451a73176316431)) = box250_gram70_run32 := by decide +kernel

private def box250_gram70_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box250_gram70_run32.bind (run (encodedSigns sides) 7 0xa8b6b8a5a574a893a9539853a943))).map Grid.toRows)
private def box250_gram70_run64 : Option (Grid 12) := box250_gram70_run64Rows.map Grid.ofRows
private theorem box250_gram70_run64_eq : (box250_gram70_run32.bind (run (encodedSigns sides) 7 0xa8b6b8a5a574a893a9539853a943)) = box250_gram70_run64 := by decide +kernel

private theorem box250_gram70_run : box250_gram68_right.bind (run (encodedSigns sides) 71 0xa8b6b8a5a574a893a9539853a9438672a681b86194515341a73176317531b5909170b1a843a6a186b8a5819563a47394a574a893879391839083a943a143708286726381b0719451a73176316431917043a6b186a1868195a9857394715487939183a14386726381b8719451873176317531643143a6b186739470828672b0916381b87143518731763164318031) = box250_gram70_run64 :=
  run_from_eq (encodedSigns sides) 32 39 0xa8b6b8a5a574a893a9539853a9438672a681b86194515341a73176317531b5909170b1a843a6a186b8a5819563a47394a574a893879391839083a943a143708286726381b0719451a73176316431917043a6b186a1868195a9857394715487939183a14386726381b8719451873176317531643143a6b186739470828672b0916381b87143518731763164318031 box250_gram70_run0_eq (run_from_eq (encodedSigns sides) 32 7 0xa8b6b8a5a574a893a9539853a9438672a681b86194515341a73176317531b5909170b1a843a6a186b8a5819563a47394a574a893879391839083a943a143708286726381b0719451a73176316431 box250_gram70_run32_eq (box250_gram70_run64_eq))

def box250_gram70 : Tree 12 := .close 71 0xa8b6b8a5a574a893a9539853a9438672a681b86194515341a73176317531b5909170b1a843a6a186b8a5819563a47394a574a893879391839083a943a143708286726381b0719451a73176316431917043a6b186a1868195a9857394715487939183a14386726381b8719451873176317531643143a6b186739470828672b0916381b87143518731763164318031
private theorem box250_gram70_checked : box250_gram70.checkToFrom (encodedSigns sides) (finish box250Bounds) box250_gram68_right = true :=
  Tree.checkToFrom_close_eq box250_gram70_run (by decide +kernel)

def box250_gram68 : Tree 12 := .split 55 0xb186a5748672b871a7317631a14343a6a186b8a56381643143a6739481957154a8939183a95386726381945176317531819573947154918386726381945187317631753175909170a95081957394715491839083805370826381504187317531403175909853a053905380534351 1 3 (40553038025031) box250_gram69 box250_gram70
theorem box250_gram68_checked : box250_gram68.checkToFrom (encodedSigns sides) (finish box250Bounds) box250_gram56_right = true :=
  Tree.checkToFrom_split_eq box250_gram68_run box250_gram68_left_eq box250_gram68_right_eq box250_gram69_checked box250_gram70_checked

end LinePackings.Certificates.Direct.TwelveMotion.Row30768
