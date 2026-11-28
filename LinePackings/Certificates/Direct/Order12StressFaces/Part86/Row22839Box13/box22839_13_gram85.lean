module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22839Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22839Box13.Bounds

/-! # Gram checks for row 22839 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box22839_13_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_13_gram55_right.bind (run row22839Orientation.signs 3 0x9754a1549541))).map Grid.toRows)
private def box22839_13_gram85_run0 : Option (Grid 12) := box22839_13_gram85_run0Rows.map Grid.ofRows
private theorem box22839_13_gram85_run0_eq : (box22839_13_gram55_right.bind (run row22839Orientation.signs 3 0x9754a1549541)) = box22839_13_gram85_run0 := by decide +kernel

private theorem box22839_13_gram85_run : box22839_13_gram55_right.bind (run row22839Orientation.signs 3 0x9754a1549541) = box22839_13_gram85_run0 :=
  box22839_13_gram85_run0_eq

private def box22839_13_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_13_gram85_run0 0 0 0 5 (192879518630087) false).map Grid.toRows)
private def box22839_13_gram85_left : Option (Grid 12) := box22839_13_gram85_leftRows.map Grid.ofRows
private theorem box22839_13_gram85_left_eq : splitChild? row22839Orientation.signs box22839_13_gram85_run0 0 0 0 5 (192879518630087) false = box22839_13_gram85_left := by decide +kernel

private def box22839_13_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_13_gram85_run0 0 0 0 5 (192879518630087) true).map Grid.toRows)
private def box22839_13_gram85_right : Option (Grid 12) := box22839_13_gram85_rightRows.map Grid.ofRows
private theorem box22839_13_gram85_right_eq : splitChild? row22839Orientation.signs box22839_13_gram85_run0 0 0 0 5 (192879518630087) true = box22839_13_gram85_right := by decide +kernel

private def box22839_13_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_13_gram85_left.bind (run row22839Orientation.signs 23 0xa58792403210a79898534253a0416490213032109143605275327351435180514051853132502150954065405310))).map Grid.toRows)
private def box22839_13_gram86_run0 : Option (Grid 12) := box22839_13_gram86_run0Rows.map Grid.ofRows
private theorem box22839_13_gram86_run0_eq : (box22839_13_gram85_left.bind (run row22839Orientation.signs 23 0xa58792403210a79898534253a0416490213032109143605275327351435180514051853132502150954065405310)) = box22839_13_gram86_run0 := by decide +kernel

private theorem box22839_13_gram86_run : box22839_13_gram85_left.bind (run row22839Orientation.signs 23 0xa58792403210a79898534253a0416490213032109143605275327351435180514051853132502150954065405310) = box22839_13_gram86_run0 :=
  box22839_13_gram86_run0_eq

private def box22839_13_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_13_gram86_run0 0 0 4 5 (140801111092006) false).map Grid.toRows)
private def box22839_13_gram86_left : Option (Grid 12) := box22839_13_gram86_leftRows.map Grid.ofRows
private theorem box22839_13_gram86_left_eq : splitChild? row22839Orientation.signs box22839_13_gram86_run0 0 0 4 5 (140801111092006) false = box22839_13_gram86_left := by decide +kernel

private def box22839_13_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_13_gram86_run0 0 0 4 5 (140801111092006) true).map Grid.toRows)
private def box22839_13_gram86_right : Option (Grid 12) := box22839_13_gram86_rightRows.map Grid.ofRows
private theorem box22839_13_gram86_right_eq : splitChild? row22839Orientation.signs box22839_13_gram86_run0 0 0 4 5 (140801111092006) true = box22839_13_gram86_right := by decide +kernel

private def box22839_13_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_13_gram86_left.bind (run row22839Orientation.signs 13 0xb051b154b460b051b154b460b051b9a6b154b460a640a0544051))).map Grid.toRows)
private def box22839_13_gram87_run0 : Option (Grid 12) := box22839_13_gram87_run0Rows.map Grid.ofRows
private theorem box22839_13_gram87_run0_eq : (box22839_13_gram86_left.bind (run row22839Orientation.signs 13 0xb051b154b460b051b154b460b051b9a6b154b460a640a0544051)) = box22839_13_gram87_run0 := by decide +kernel

private theorem box22839_13_gram87_run : box22839_13_gram86_left.bind (run row22839Orientation.signs 13 0xb051b154b460b051b154b460b051b9a6b154b460a640a0544051) = box22839_13_gram87_run0 :=
  box22839_13_gram87_run0_eq

private def box22839_13_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_13_gram87_run0 0 0 0 5 (184839285027344) false).map Grid.toRows)
private def box22839_13_gram87_left : Option (Grid 12) := box22839_13_gram87_leftRows.map Grid.ofRows
private theorem box22839_13_gram87_left_eq : splitChild? row22839Orientation.signs box22839_13_gram87_run0 0 0 0 5 (184839285027344) false = box22839_13_gram87_left := by decide +kernel

private def box22839_13_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_13_gram87_run0 0 0 0 5 (184839285027344) true).map Grid.toRows)
private def box22839_13_gram87_right : Option (Grid 12) := box22839_13_gram87_rightRows.map Grid.ofRows
private theorem box22839_13_gram87_right_eq : splitChild? row22839Orientation.signs box22839_13_gram87_run0 0 0 0 5 (184839285027344) true = box22839_13_gram87_right := by decide +kernel

private def box22839_13_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_13_gram87_left.bind (run row22839Orientation.signs 32 0xb09898b6b09698b5b985b8a48574b854985380538642b960b460864084bab4a8b8958475b8a4b0548573985375326490b960b460954084303210b09573858475b054869385738053635260527532827173514351b05140518531b4603250215095405310))).map Grid.toRows)
private def box22839_13_gram88_run0 : Option (Grid 12) := box22839_13_gram88_run0Rows.map Grid.ofRows
private theorem box22839_13_gram88_run0_eq : (box22839_13_gram87_left.bind (run row22839Orientation.signs 32 0xb09898b6b09698b5b985b8a48574b854985380538642b960b460864084bab4a8b8958475b8a4b0548573985375326490b960b460954084303210b09573858475b054869385738053635260527532827173514351b05140518531b4603250215095405310)) = box22839_13_gram88_run0 := by decide +kernel

private def box22839_13_gram88_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_13_gram88_run0.bind (run row22839Orientation.signs 18 0xb09898b6b09698b5b985b8a48574b854985380538642b960b460864084bab4a8b8958475))).map Grid.toRows)
private def box22839_13_gram88_run32 : Option (Grid 12) := box22839_13_gram88_run32Rows.map Grid.ofRows
private theorem box22839_13_gram88_run32_eq : (box22839_13_gram88_run0.bind (run row22839Orientation.signs 18 0xb09898b6b09698b5b985b8a48574b854985380538642b960b460864084bab4a8b8958475)) = box22839_13_gram88_run32 := by decide +kernel

private theorem box22839_13_gram88_run : box22839_13_gram87_left.bind (run row22839Orientation.signs 50 0xb09898b6b09698b5b985b8a48574b854985380538642b960b460864084bab4a8b8958475b8a4b0548573985375326490b960b460954084303210b09573858475b054869385738053635260527532827173514351b05140518531b4603250215095405310) = box22839_13_gram88_run32 :=
  run_from_eq row22839Orientation.signs 32 18 0xb09898b6b09698b5b985b8a48574b854985380538642b960b460864084bab4a8b8958475b8a4b0548573985375326490b960b460954084303210b09573858475b054869385738053635260527532827173514351b05140518531b4603250215095405310 box22839_13_gram88_run0_eq (box22839_13_gram88_run32_eq)

def box22839_13_gram88 : Tree 12 := .close 50 0xb09898b6b09698b5b985b8a48574b854985380538642b960b460864084bab4a8b8958475b8a4b0548573985375326490b960b460954084303210b09573858475b054869385738053635260527532827173514351b05140518531b4603250215095405310
private theorem box22839_13_gram88_checked : box22839_13_gram88.checkToFrom row22839Orientation.signs (fun _ => false) box22839_13_gram87_left = true :=
  Tree.checkToFrom_close_eq box22839_13_gram88_run (by decide +kernel)

private def box22839_13_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_13_gram87_right.bind (run row22839Orientation.signs 32 0x84ba8475b8548541b46084bab4a8b895b8a48574b054b960b46084bab895b05498538532b960b460b0958475b054b052753295416490b46095403210b2959543914390438271735143514051853192318231215095405310))).map Grid.toRows)
private def box22839_13_gram89_run0 : Option (Grid 12) := box22839_13_gram89_run0Rows.map Grid.ofRows
private theorem box22839_13_gram89_run0_eq : (box22839_13_gram87_right.bind (run row22839Orientation.signs 32 0x84ba8475b8548541b46084bab4a8b895b8a48574b054b960b46084bab895b05498538532b960b460b0958475b054b052753295416490b46095403210b2959543914390438271735143514051853192318231215095405310)) = box22839_13_gram89_run0 := by decide +kernel

private def box22839_13_gram89_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_13_gram89_run0.bind (run row22839Orientation.signs 12 0x84ba8475b8548541b46084bab4a8b895b8a48574b054b960))).map Grid.toRows)
private def box22839_13_gram89_run32 : Option (Grid 12) := box22839_13_gram89_run32Rows.map Grid.ofRows
private theorem box22839_13_gram89_run32_eq : (box22839_13_gram89_run0.bind (run row22839Orientation.signs 12 0x84ba8475b8548541b46084bab4a8b895b8a48574b054b960)) = box22839_13_gram89_run32 := by decide +kernel

private theorem box22839_13_gram89_run : box22839_13_gram87_right.bind (run row22839Orientation.signs 44 0x84ba8475b8548541b46084bab4a8b895b8a48574b054b960b46084bab895b05498538532b960b460b0958475b054b052753295416490b46095403210b2959543914390438271735143514051853192318231215095405310) = box22839_13_gram89_run32 :=
  run_from_eq row22839Orientation.signs 32 12 0x84ba8475b8548541b46084bab4a8b895b8a48574b054b960b46084bab895b05498538532b960b460b0958475b054b052753295416490b46095403210b2959543914390438271735143514051853192318231215095405310 box22839_13_gram89_run0_eq (box22839_13_gram89_run32_eq)

def box22839_13_gram89 : Tree 12 := .close 44 0x84ba8475b8548541b46084bab4a8b895b8a48574b054b960b46084bab895b05498538532b960b460b0958475b054b052753295416490b46095403210b2959543914390438271735143514051853192318231215095405310
private theorem box22839_13_gram89_checked : box22839_13_gram89.checkToFrom row22839Orientation.signs (fun _ => false) box22839_13_gram87_right = true :=
  Tree.checkToFrom_close_eq box22839_13_gram89_run (by decide +kernel)

def box22839_13_gram87 : Tree 12 := .split 13 0xb051b154b460b051b154b460b051b9a6b154b460a640a0544051 0 5 (184839285027344) box22839_13_gram88 box22839_13_gram89
private theorem box22839_13_gram87_checked : box22839_13_gram87.checkToFrom row22839Orientation.signs (fun _ => false) box22839_13_gram86_left = true :=
  Tree.checkToFrom_split_eq box22839_13_gram87_run box22839_13_gram87_left_eq box22839_13_gram87_right_eq box22839_13_gram88_checked box22839_13_gram89_checked

private def box22839_13_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_13_gram86_right.bind (run row22839Orientation.signs 32 0xb485b8a485748541b4a0b46084bab098a098b8959875b8a48574b054b4a0b960b46084bab895b054b4a0b960b460b0a4b054b460a09898758475a974b054805375328571b4603240a79898757194b054a054b0527532b460a587b9a6b2959785b05295409240a798b295975442534351405195419540))).map Grid.toRows)
private def box22839_13_gram90_run0 : Option (Grid 12) := box22839_13_gram90_run0Rows.map Grid.ofRows
private theorem box22839_13_gram90_run0_eq : (box22839_13_gram86_right.bind (run row22839Orientation.signs 32 0xb485b8a485748541b4a0b46084bab098a098b8959875b8a48574b054b4a0b960b46084bab895b054b4a0b960b460b0a4b054b460a09898758475a974b054805375328571b4603240a79898757194b054a054b0527532b460a587b9a6b2959785b05295409240a798b295975442534351405195419540)) = box22839_13_gram90_run0 := by decide +kernel

private def box22839_13_gram90_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_13_gram90_run0.bind (run row22839Orientation.signs 27 0xb485b8a485748541b4a0b46084bab098a098b8959875b8a48574b054b4a0b960b46084bab895b054b4a0b960b460b0a4b054b460a098))).map Grid.toRows)
private def box22839_13_gram90_run32 : Option (Grid 12) := box22839_13_gram90_run32Rows.map Grid.ofRows
private theorem box22839_13_gram90_run32_eq : (box22839_13_gram90_run0.bind (run row22839Orientation.signs 27 0xb485b8a485748541b4a0b46084bab098a098b8959875b8a48574b054b4a0b960b46084bab895b054b4a0b960b460b0a4b054b460a098)) = box22839_13_gram90_run32 := by decide +kernel

private theorem box22839_13_gram90_run : box22839_13_gram86_right.bind (run row22839Orientation.signs 59 0xb485b8a485748541b4a0b46084bab098a098b8959875b8a48574b054b4a0b960b46084bab895b054b4a0b960b460b0a4b054b460a09898758475a974b054805375328571b4603240a79898757194b054a054b0527532b460a587b9a6b2959785b05295409240a798b295975442534351405195419540) = box22839_13_gram90_run32 :=
  run_from_eq row22839Orientation.signs 32 27 0xb485b8a485748541b4a0b46084bab098a098b8959875b8a48574b054b4a0b960b46084bab895b054b4a0b960b460b0a4b054b460a09898758475a974b054805375328571b4603240a79898757194b054a054b0527532b460a587b9a6b2959785b05295409240a798b295975442534351405195419540 box22839_13_gram90_run0_eq (box22839_13_gram90_run32_eq)

def box22839_13_gram90 : Tree 12 := .close 59 0xb485b8a485748541b4a0b46084bab098a098b8959875b8a48574b054b4a0b960b46084bab895b054b4a0b960b460b0a4b054b460a09898758475a974b054805375328571b4603240a79898757194b054a054b0527532b460a587b9a6b2959785b05295409240a798b295975442534351405195419540
private theorem box22839_13_gram90_checked : box22839_13_gram90.checkToFrom row22839Orientation.signs (fun _ => false) box22839_13_gram86_right = true :=
  Tree.checkToFrom_close_eq box22839_13_gram90_run (by decide +kernel)

def box22839_13_gram86 : Tree 12 := .split 23 0xa58792403210a79898534253a0416490213032109143605275327351435180514051853132502150954065405310 4 5 (140801111092006) box22839_13_gram87 box22839_13_gram90
private theorem box22839_13_gram86_checked : box22839_13_gram86.checkToFrom row22839Orientation.signs (fun _ => false) box22839_13_gram85_left = true :=
  Tree.checkToFrom_split_eq box22839_13_gram86_run box22839_13_gram86_left_eq box22839_13_gram86_right_eq box22839_13_gram87_checked box22839_13_gram90_checked

private def box22839_13_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_13_gram85_right.bind (run row22839Orientation.signs 3 0x914343515310))).map Grid.toRows)
private def box22839_13_gram91_run0 : Option (Grid 12) := box22839_13_gram91_run0Rows.map Grid.ofRows
private theorem box22839_13_gram91_run0_eq : (box22839_13_gram85_right.bind (run row22839Orientation.signs 3 0x914343515310)) = box22839_13_gram91_run0 := by decide +kernel

private theorem box22839_13_gram91_run : box22839_13_gram85_right.bind (run row22839Orientation.signs 3 0x914343515310) = box22839_13_gram91_run0 :=
  box22839_13_gram91_run0_eq

private def box22839_13_gram91_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_13_gram91_run0 0 0 4 5 (140801111092006) false).map Grid.toRows)
private def box22839_13_gram91_left : Option (Grid 12) := box22839_13_gram91_leftRows.map Grid.ofRows
private theorem box22839_13_gram91_left_eq : splitChild? row22839Orientation.signs box22839_13_gram91_run0 0 0 4 5 (140801111092006) false = box22839_13_gram91_left := by decide +kernel

private def box22839_13_gram91_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_13_gram91_run0 0 0 4 5 (140801111092006) true).map Grid.toRows)
private def box22839_13_gram91_right : Option (Grid 12) := box22839_13_gram91_rightRows.map Grid.ofRows
private theorem box22839_13_gram91_right_eq : splitChild? row22839Orientation.signs box22839_13_gram91_run0 0 0 4 5 (140801111092006) true = box22839_13_gram91_right := by decide +kernel

private def box22839_13_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_13_gram91_left.bind (run row22839Orientation.signs 9 0x8571b9a67194a640a04197859754a1549541))).map Grid.toRows)
private def box22839_13_gram92_run0 : Option (Grid 12) := box22839_13_gram92_run0Rows.map Grid.ofRows
private theorem box22839_13_gram92_run0_eq : (box22839_13_gram91_left.bind (run row22839Orientation.signs 9 0x8571b9a67194a640a04197859754a1549541)) = box22839_13_gram92_run0 := by decide +kernel

private theorem box22839_13_gram92_run : box22839_13_gram91_left.bind (run row22839Orientation.signs 9 0x8571b9a67194a640a04197859754a1549541) = box22839_13_gram92_run0 :=
  box22839_13_gram92_run0_eq

private def box22839_13_gram92_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_13_gram92_run0 0 0 0 5 (200919752232830) false).map Grid.toRows)
private def box22839_13_gram92_left : Option (Grid 12) := box22839_13_gram92_leftRows.map Grid.ofRows
private theorem box22839_13_gram92_left_eq : splitChild? row22839Orientation.signs box22839_13_gram92_run0 0 0 0 5 (200919752232830) false = box22839_13_gram92_left := by decide +kernel

private def box22839_13_gram92_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_13_gram92_run0 0 0 0 5 (200919752232830) true).map Grid.toRows)
private def box22839_13_gram92_right : Option (Grid 12) := box22839_13_gram92_rightRows.map Grid.ofRows
private theorem box22839_13_gram92_right_eq : splitChild? row22839Orientation.signs box22839_13_gram92_run0 0 0 0 5 (200919752232830) true = box22839_13_gram92_right := by decide +kernel

private def box22839_13_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_13_gram92_left.bind (run row22839Orientation.signs 32 0xb8a4b85484538541b4a0b46085ba84baa5b9a098b895a5b4b8a4a584a9748574b05498538053b4a0b960b46084baa098b8959785a784a9748574b05498538053b4a0b96084baa098b895b0959785a784a9748574b054a05498538053b960b46084baa587b895b095a7848574b054b960b46084bab895b095b05498538571b960b460b0957194b054b960b460b09597858475b054b05275329541a0416490b495b29595439143904360527351435180514051853192313250215065405310))).map Grid.toRows)
private def box22839_13_gram93_run0 : Option (Grid 12) := box22839_13_gram93_run0Rows.map Grid.ofRows
private theorem box22839_13_gram93_run0_eq : (box22839_13_gram92_left.bind (run row22839Orientation.signs 32 0xb8a4b85484538541b4a0b46085ba84baa5b9a098b895a5b4b8a4a584a9748574b05498538053b4a0b960b46084baa098b8959785a784a9748574b05498538053b4a0b96084baa098b895b0959785a784a9748574b054a05498538053b960b46084baa587b895b095a7848574b054b960b46084bab895b095b05498538571b960b460b0957194b054b960b460b09597858475b054b05275329541a0416490b495b29595439143904360527351435180514051853192313250215065405310)) = box22839_13_gram93_run0 := by decide +kernel

private def box22839_13_gram93_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_13_gram93_run0.bind (run row22839Orientation.signs 32 0xb8a4b85484538541b4a0b46085ba84baa5b9a098b895a5b4b8a4a584a9748574b05498538053b4a0b960b46084baa098b8959785a784a9748574b05498538053b4a0b96084baa098b895b0959785a784a9748574b054a05498538053b960b46084baa587b895b095a7848574b054b960b46084bab895b095b05498538571))).map Grid.toRows)
private def box22839_13_gram93_run32 : Option (Grid 12) := box22839_13_gram93_run32Rows.map Grid.ofRows
private theorem box22839_13_gram93_run32_eq : (box22839_13_gram93_run0.bind (run row22839Orientation.signs 32 0xb8a4b85484538541b4a0b46085ba84baa5b9a098b895a5b4b8a4a584a9748574b05498538053b4a0b960b46084baa098b8959785a784a9748574b05498538053b4a0b96084baa098b895b0959785a784a9748574b054a05498538053b960b46084baa587b895b095a7848574b054b960b46084bab895b095b05498538571)) = box22839_13_gram93_run32 := by decide +kernel

private def box22839_13_gram93_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_13_gram93_run32.bind (run row22839Orientation.signs 31 0xb8a4b85484538541b4a0b46085ba84baa5b9a098b895a5b4b8a4a584a9748574b05498538053b4a0b960b46084baa098b8959785a784a9748574b0549853))).map Grid.toRows)
private def box22839_13_gram93_run64 : Option (Grid 12) := box22839_13_gram93_run64Rows.map Grid.ofRows
private theorem box22839_13_gram93_run64_eq : (box22839_13_gram93_run32.bind (run row22839Orientation.signs 31 0xb8a4b85484538541b4a0b46085ba84baa5b9a098b895a5b4b8a4a584a9748574b05498538053b4a0b960b46084baa098b8959785a784a9748574b0549853)) = box22839_13_gram93_run64 := by decide +kernel

private theorem box22839_13_gram93_run : box22839_13_gram92_left.bind (run row22839Orientation.signs 95 0xb8a4b85484538541b4a0b46085ba84baa5b9a098b895a5b4b8a4a584a9748574b05498538053b4a0b960b46084baa098b8959785a784a9748574b05498538053b4a0b96084baa098b895b0959785a784a9748574b054a05498538053b960b46084baa587b895b095a7848574b054b960b46084bab895b095b05498538571b960b460b0957194b054b960b460b09597858475b054b05275329541a0416490b495b29595439143904360527351435180514051853192313250215065405310) = box22839_13_gram93_run64 :=
  run_from_eq row22839Orientation.signs 32 63 0xb8a4b85484538541b4a0b46085ba84baa5b9a098b895a5b4b8a4a584a9748574b05498538053b4a0b960b46084baa098b8959785a784a9748574b05498538053b4a0b96084baa098b895b0959785a784a9748574b054a05498538053b960b46084baa587b895b095a7848574b054b960b46084bab895b095b05498538571b960b460b0957194b054b960b460b09597858475b054b05275329541a0416490b495b29595439143904360527351435180514051853192313250215065405310 box22839_13_gram93_run0_eq (run_from_eq row22839Orientation.signs 32 31 0xb8a4b85484538541b4a0b46085ba84baa5b9a098b895a5b4b8a4a584a9748574b05498538053b4a0b960b46084baa098b8959785a784a9748574b05498538053b4a0b96084baa098b895b0959785a784a9748574b054a05498538053b960b46084baa587b895b095a7848574b054b960b46084bab895b095b05498538571 box22839_13_gram93_run32_eq (box22839_13_gram93_run64_eq))

def box22839_13_gram93 : Tree 12 := .close 95 0xb8a4b85484538541b4a0b46085ba84baa5b9a098b895a5b4b8a4a584a9748574b05498538053b4a0b960b46084baa098b8959785a784a9748574b05498538053b4a0b96084baa098b895b0959785a784a9748574b054a05498538053b960b46084baa587b895b095a7848574b054b960b46084bab895b095b05498538571b960b460b0957194b054b960b460b09597858475b054b05275329541a0416490b495b29595439143904360527351435180514051853192313250215065405310
private theorem box22839_13_gram93_checked : box22839_13_gram93.checkToFrom row22839Orientation.signs (fun _ => false) box22839_13_gram92_left = true :=
  Tree.checkToFrom_close_eq box22839_13_gram93_run (by decide +kernel)

private def box22839_13_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_13_gram92_right.bind (run row22839Orientation.signs 32 0x854185ba84baa5b9b8a9a598b895a9748574b95498538541b4a0b960b46084baa098b8959785a784a9748574b05498536042b4a06490b960b46084baa098b895b095a0959785a784a974857498534253805360426490b960b460321084baa587b895b095a7848574985342532153604275328571b960b4608430321084bab895b09571946490b960b460b095978560426490b960b095b054425321538053b0523210b495b2958093985395439043435140519231325021505310))).map Grid.toRows)
private def box22839_13_gram94_run0 : Option (Grid 12) := box22839_13_gram94_run0Rows.map Grid.ofRows
private theorem box22839_13_gram94_run0_eq : (box22839_13_gram92_right.bind (run row22839Orientation.signs 32 0x854185ba84baa5b9b8a9a598b895a9748574b95498538541b4a0b960b46084baa098b8959785a784a9748574b05498536042b4a06490b960b46084baa098b895b095a0959785a784a974857498534253805360426490b960b460321084baa587b895b095a7848574985342532153604275328571b960b4608430321084bab895b09571946490b960b460b095978560426490b960b095b054425321538053b0523210b495b2958093985395439043435140519231325021505310)) = box22839_13_gram94_run0 := by decide +kernel

private def box22839_13_gram94_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_13_gram94_run0.bind (run row22839Orientation.signs 32 0x854185ba84baa5b9b8a9a598b895a9748574b95498538541b4a0b960b46084baa098b8959785a784a9748574b05498536042b4a06490b960b46084baa098b895b095a0959785a784a974857498534253805360426490b960b460321084baa587b895b095a7848574985342532153604275328571b960b4608430))).map Grid.toRows)
private def box22839_13_gram94_run32 : Option (Grid 12) := box22839_13_gram94_run32Rows.map Grid.ofRows
private theorem box22839_13_gram94_run32_eq : (box22839_13_gram94_run0.bind (run row22839Orientation.signs 32 0x854185ba84baa5b9b8a9a598b895a9748574b95498538541b4a0b960b46084baa098b8959785a784a9748574b05498536042b4a06490b960b46084baa098b895b095a0959785a784a974857498534253805360426490b960b460321084baa587b895b095a7848574985342532153604275328571b960b4608430)) = box22839_13_gram94_run32 := by decide +kernel

private def box22839_13_gram94_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_13_gram94_run32.bind (run row22839Orientation.signs 29 0x854185ba84baa5b9b8a9a598b895a9748574b95498538541b4a0b960b46084baa098b8959785a784a9748574b05498536042b4a06490b960b460))).map Grid.toRows)
private def box22839_13_gram94_run64 : Option (Grid 12) := box22839_13_gram94_run64Rows.map Grid.ofRows
private theorem box22839_13_gram94_run64_eq : (box22839_13_gram94_run32.bind (run row22839Orientation.signs 29 0x854185ba84baa5b9b8a9a598b895a9748574b95498538541b4a0b960b46084baa098b8959785a784a9748574b05498536042b4a06490b960b460)) = box22839_13_gram94_run64 := by decide +kernel

private theorem box22839_13_gram94_run : box22839_13_gram92_right.bind (run row22839Orientation.signs 93 0x854185ba84baa5b9b8a9a598b895a9748574b95498538541b4a0b960b46084baa098b8959785a784a9748574b05498536042b4a06490b960b46084baa098b895b095a0959785a784a974857498534253805360426490b960b460321084baa587b895b095a7848574985342532153604275328571b960b4608430321084bab895b09571946490b960b460b095978560426490b960b095b054425321538053b0523210b495b2958093985395439043435140519231325021505310) = box22839_13_gram94_run64 :=
  run_from_eq row22839Orientation.signs 32 61 0x854185ba84baa5b9b8a9a598b895a9748574b95498538541b4a0b960b46084baa098b8959785a784a9748574b05498536042b4a06490b960b46084baa098b895b095a0959785a784a974857498534253805360426490b960b460321084baa587b895b095a7848574985342532153604275328571b960b4608430321084bab895b09571946490b960b460b095978560426490b960b095b054425321538053b0523210b495b2958093985395439043435140519231325021505310 box22839_13_gram94_run0_eq (run_from_eq row22839Orientation.signs 32 29 0x854185ba84baa5b9b8a9a598b895a9748574b95498538541b4a0b960b46084baa098b8959785a784a9748574b05498536042b4a06490b960b46084baa098b895b095a0959785a784a974857498534253805360426490b960b460321084baa587b895b095a7848574985342532153604275328571b960b4608430 box22839_13_gram94_run32_eq (box22839_13_gram94_run64_eq))

def box22839_13_gram94 : Tree 12 := .close 93 0x854185ba84baa5b9b8a9a598b895a9748574b95498538541b4a0b960b46084baa098b8959785a784a9748574b05498536042b4a06490b960b46084baa098b895b095a0959785a784a974857498534253805360426490b960b460321084baa587b895b095a7848574985342532153604275328571b960b4608430321084bab895b09571946490b960b460b095978560426490b960b095b054425321538053b0523210b495b2958093985395439043435140519231325021505310
private theorem box22839_13_gram94_checked : box22839_13_gram94.checkToFrom row22839Orientation.signs (fun _ => false) box22839_13_gram92_right = true :=
  Tree.checkToFrom_close_eq box22839_13_gram94_run (by decide +kernel)

def box22839_13_gram92 : Tree 12 := .split 9 0x8571b9a67194a640a04197859754a1549541 0 5 (200919752232830) box22839_13_gram93 box22839_13_gram94
private theorem box22839_13_gram92_checked : box22839_13_gram92.checkToFrom row22839Orientation.signs (fun _ => false) box22839_13_gram91_left = true :=
  Tree.checkToFrom_split_eq box22839_13_gram92_run box22839_13_gram92_left_eq box22839_13_gram92_right_eq box22839_13_gram93_checked box22839_13_gram94_checked

private def box22839_13_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_13_gram91_right.bind (run row22839Orientation.signs 32 0xb9a665936490a6406042649063406042649042538571a5413240a198b2957194a974b354809392534253a0413240a798b495978598759754a154425395439043435140519541))).map Grid.toRows)
private def box22839_13_gram95_run0 : Option (Grid 12) := box22839_13_gram95_run0Rows.map Grid.ofRows
private theorem box22839_13_gram95_run0_eq : (box22839_13_gram91_right.bind (run row22839Orientation.signs 32 0xb9a665936490a6406042649063406042649042538571a5413240a198b2957194a974b354809392534253a0413240a798b495978598759754a154425395439043435140519541)) = box22839_13_gram95_run0 := by decide +kernel

private def box22839_13_gram95_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_13_gram95_run0.bind (run row22839Orientation.signs 3 0xb9a665936490))).map Grid.toRows)
private def box22839_13_gram95_run32 : Option (Grid 12) := box22839_13_gram95_run32Rows.map Grid.ofRows
private theorem box22839_13_gram95_run32_eq : (box22839_13_gram95_run0.bind (run row22839Orientation.signs 3 0xb9a665936490)) = box22839_13_gram95_run32 := by decide +kernel

private theorem box22839_13_gram95_run : box22839_13_gram91_right.bind (run row22839Orientation.signs 35 0xb9a665936490a6406042649063406042649042538571a5413240a198b2957194a974b354809392534253a0413240a798b495978598759754a154425395439043435140519541) = box22839_13_gram95_run32 :=
  run_from_eq row22839Orientation.signs 32 3 0xb9a665936490a6406042649063406042649042538571a5413240a198b2957194a974b354809392534253a0413240a798b495978598759754a154425395439043435140519541 box22839_13_gram95_run0_eq (box22839_13_gram95_run32_eq)

private def box22839_13_gram95_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_13_gram95_run32 0 0 0 5 (200919752232830) false).map Grid.toRows)
private def box22839_13_gram95_left : Option (Grid 12) := box22839_13_gram95_leftRows.map Grid.ofRows
private theorem box22839_13_gram95_left_eq : splitChild? row22839Orientation.signs box22839_13_gram95_run32 0 0 0 5 (200919752232830) false = box22839_13_gram95_left := by decide +kernel

private def box22839_13_gram95_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_13_gram95_run32 0 0 0 5 (200919752232830) true).map Grid.toRows)
private def box22839_13_gram95_right : Option (Grid 12) := box22839_13_gram95_rightRows.map Grid.ofRows
private theorem box22839_13_gram95_right_eq : splitChild? row22839Orientation.signs box22839_13_gram95_run32 0 0 0 5 (200919752232830) true = box22839_13_gram95_right := by decide +kernel

private def box22839_13_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_13_gram95_left.bind (run row22839Orientation.signs 32 0xb48585b4b8a4b8548541b4a0b46084baa098b895b0a4b05460428571b4a06490b960b460b09598758475b0a4719442536042753295416490b960b4603210a098b09597859875b054a05442538053954391439043b052605275327351435140518531325021505310))).map Grid.toRows)
private def box22839_13_gram96_run0 : Option (Grid 12) := box22839_13_gram96_run0Rows.map Grid.ofRows
private theorem box22839_13_gram96_run0_eq : (box22839_13_gram95_left.bind (run row22839Orientation.signs 32 0xb48585b4b8a4b8548541b4a0b46084baa098b895b0a4b05460428571b4a06490b960b460b09598758475b0a4719442536042753295416490b960b4603210a098b09597859875b054a05442538053954391439043b052605275327351435140518531325021505310)) = box22839_13_gram96_run0 := by decide +kernel

private def box22839_13_gram96_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_13_gram96_run0.bind (run row22839Orientation.signs 20 0xb48585b4b8a4b8548541b4a0b46084baa098b895b0a4b05460428571b4a06490b960b460b0959875))).map Grid.toRows)
private def box22839_13_gram96_run32 : Option (Grid 12) := box22839_13_gram96_run32Rows.map Grid.ofRows
private theorem box22839_13_gram96_run32_eq : (box22839_13_gram96_run0.bind (run row22839Orientation.signs 20 0xb48585b4b8a4b8548541b4a0b46084baa098b895b0a4b05460428571b4a06490b960b460b0959875)) = box22839_13_gram96_run32 := by decide +kernel

private theorem box22839_13_gram96_run : box22839_13_gram95_left.bind (run row22839Orientation.signs 52 0xb48585b4b8a4b8548541b4a0b46084baa098b895b0a4b05460428571b4a06490b960b460b09598758475b0a4719442536042753295416490b960b4603210a098b09597859875b054a05442538053954391439043b052605275327351435140518531325021505310) = box22839_13_gram96_run32 :=
  run_from_eq row22839Orientation.signs 32 20 0xb48585b4b8a4b8548541b4a0b46084baa098b895b0a4b05460428571b4a06490b960b460b09598758475b0a4719442536042753295416490b960b4603210a098b09597859875b054a05442538053954391439043b052605275327351435140518531325021505310 box22839_13_gram96_run0_eq (box22839_13_gram96_run32_eq)

def box22839_13_gram96 : Tree 12 := .close 52 0xb48585b4b8a4b8548541b4a0b46084baa098b895b0a4b05460428571b4a06490b960b460b09598758475b0a4719442536042753295416490b960b4603210a098b09597859875b054a05442538053954391439043b052605275327351435140518531325021505310
private theorem box22839_13_gram96_checked : box22839_13_gram96.checkToFrom row22839Orientation.signs (fun _ => false) box22839_13_gram95_left = true :=
  Tree.checkToFrom_close_eq box22839_13_gram96_run (by decide +kernel)

private def box22839_13_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_13_gram95_right.bind (run row22839Orientation.signs 32 0x843084ba80a9a0b6b895b0958574b954b0546042a6b064b0b4a0b960b460a64084baa0b9b8a9a098b895b09598539543604264904390b960b460b095b054a054425380539543b04390436042435140515310))).map Grid.toRows)
private def box22839_13_gram97_run0 : Option (Grid 12) := box22839_13_gram97_run0Rows.map Grid.ofRows
private theorem box22839_13_gram97_run0_eq : (box22839_13_gram95_right.bind (run row22839Orientation.signs 32 0x843084ba80a9a0b6b895b0958574b954b0546042a6b064b0b4a0b960b460a64084baa0b9b8a9a098b895b09598539543604264904390b960b460b095b054a054425380539543b04390436042435140515310)) = box22839_13_gram97_run0 := by decide +kernel

private def box22839_13_gram97_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_13_gram97_run0.bind (run row22839Orientation.signs 9 0x843084ba80a9a0b6b895b0958574b954b054))).map Grid.toRows)
private def box22839_13_gram97_run32 : Option (Grid 12) := box22839_13_gram97_run32Rows.map Grid.ofRows
private theorem box22839_13_gram97_run32_eq : (box22839_13_gram97_run0.bind (run row22839Orientation.signs 9 0x843084ba80a9a0b6b895b0958574b954b054)) = box22839_13_gram97_run32 := by decide +kernel

private theorem box22839_13_gram97_run : box22839_13_gram95_right.bind (run row22839Orientation.signs 41 0x843084ba80a9a0b6b895b0958574b954b0546042a6b064b0b4a0b960b460a64084baa0b9b8a9a098b895b09598539543604264904390b960b460b095b054a054425380539543b04390436042435140515310) = box22839_13_gram97_run32 :=
  run_from_eq row22839Orientation.signs 32 9 0x843084ba80a9a0b6b895b0958574b954b0546042a6b064b0b4a0b960b460a64084baa0b9b8a9a098b895b09598539543604264904390b960b460b095b054a054425380539543b04390436042435140515310 box22839_13_gram97_run0_eq (box22839_13_gram97_run32_eq)

def box22839_13_gram97 : Tree 12 := .close 41 0x843084ba80a9a0b6b895b0958574b954b0546042a6b064b0b4a0b960b460a64084baa0b9b8a9a098b895b09598539543604264904390b960b460b095b054a054425380539543b04390436042435140515310
private theorem box22839_13_gram97_checked : box22839_13_gram97.checkToFrom row22839Orientation.signs (fun _ => false) box22839_13_gram95_right = true :=
  Tree.checkToFrom_close_eq box22839_13_gram97_run (by decide +kernel)

def box22839_13_gram95 : Tree 12 := .split 35 0xb9a665936490a6406042649063406042649042538571a5413240a198b2957194a974b354809392534253a0413240a798b495978598759754a154425395439043435140519541 0 5 (200919752232830) box22839_13_gram96 box22839_13_gram97
private theorem box22839_13_gram95_checked : box22839_13_gram95.checkToFrom row22839Orientation.signs (fun _ => false) box22839_13_gram91_right = true :=
  Tree.checkToFrom_split_eq box22839_13_gram95_run box22839_13_gram95_left_eq box22839_13_gram95_right_eq box22839_13_gram96_checked box22839_13_gram97_checked

def box22839_13_gram91 : Tree 12 := .split 3 0x914343515310 4 5 (140801111092006) box22839_13_gram92 box22839_13_gram95
private theorem box22839_13_gram91_checked : box22839_13_gram91.checkToFrom row22839Orientation.signs (fun _ => false) box22839_13_gram85_right = true :=
  Tree.checkToFrom_split_eq box22839_13_gram91_run box22839_13_gram91_left_eq box22839_13_gram91_right_eq box22839_13_gram92_checked box22839_13_gram95_checked

def box22839_13_gram85 : Tree 12 := .split 3 0x9754a1549541 0 5 (192879518630087) box22839_13_gram86 box22839_13_gram91
theorem box22839_13_gram85_checked : box22839_13_gram85.checkToFrom row22839Orientation.signs (fun _ => false) box22839_13_gram55_right = true :=
  Tree.checkToFrom_split_eq box22839_13_gram85_run box22839_13_gram85_left_eq box22839_13_gram85_right_eq box22839_13_gram86_checked box22839_13_gram91_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
