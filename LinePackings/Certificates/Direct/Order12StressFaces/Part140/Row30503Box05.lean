module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30503Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30503Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30503 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30503_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30503Pattern row30503Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
private def box30503_5_start : Option (Grid 12) := box30503_5_startRows.map Grid.ofRows
private theorem box30503_5_start_eq : (some (angleStart row30503Pattern row30503Cuts (208221114021707, 208590549928640))) = box30503_5_start := by decide +kernel

private def box30503_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30503_5_start.bind (run row30503Orientation.signs 12 0x329853869280852050868093906385975396908687633160))).map Grid.toRows)
private def box30503_5_gram0_run0 : Option (Grid 12) := box30503_5_gram0_run0Rows.map Grid.ofRows
private theorem box30503_5_gram0_run0_eq : (box30503_5_start.bind (run row30503Orientation.signs 12 0x329853869280852050868093906385975396908687633160)) = box30503_5_gram0_run0 := by decide +kernel

private theorem box30503_5_gram0_run : box30503_5_start.bind (run row30503Orientation.signs 12 0x329853869280852050868093906385975396908687633160) = box30503_5_gram0_run0 :=
  box30503_5_gram0_run0_eq

private def box30503_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30503Orientation.signs box30503_5_gram0_run0 0 0 2 3 (113158039294603) false).map Grid.toRows)
private def box30503_5_gram0_left : Option (Grid 12) := box30503_5_gram0_leftRows.map Grid.ofRows
private theorem box30503_5_gram0_left_eq : splitChild? row30503Orientation.signs box30503_5_gram0_run0 0 0 2 3 (113158039294603) false = box30503_5_gram0_left := by decide +kernel

private def box30503_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30503Orientation.signs box30503_5_gram0_run0 0 0 2 3 (113158039294603) true).map Grid.toRows)
private def box30503_5_gram0_right : Option (Grid 12) := box30503_5_gram0_rightRows.map Grid.ofRows
private theorem box30503_5_gram0_right_eq : splitChild? row30503Orientation.signs box30503_5_gram0_run0 0 0 2 3 (113158039294603) true = box30503_5_gram0_right := by decide +kernel

private def box30503_5_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30503_5_gram0_left.bind (run row30503Orientation.signs 7 0x5362532032985073928082637032))).map Grid.toRows)
private def box30503_5_gram1_run0 : Option (Grid 12) := box30503_5_gram1_run0Rows.map Grid.ofRows
private theorem box30503_5_gram1_run0_eq : (box30503_5_gram0_left.bind (run row30503Orientation.signs 7 0x5362532032985073928082637032)) = box30503_5_gram1_run0 := by decide +kernel

private theorem box30503_5_gram1_run : box30503_5_gram0_left.bind (run row30503Orientation.signs 7 0x5362532032985073928082637032) = box30503_5_gram1_run0 :=
  box30503_5_gram1_run0_eq

def box30503_5_gram1 : Tree 12 := .close 7 0x5362532032985073928082637032
private theorem box30503_5_gram1_checked : box30503_5_gram1.checkToFrom row30503Orientation.signs (fun _ => false) box30503_5_gram0_left = true :=
  Tree.checkToFrom_close_eq box30503_5_gram1_run (by decide +kernel)

private def box30503_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30503_5_gram0_right.bind (run row30503Orientation.signs 24 0x958681b5b2958093856390b2b16053205086b982b082b698b695b295b163b392b982b652b0985497b295b98292302130))).map Grid.toRows)
private def box30503_5_gram2_run0 : Option (Grid 12) := box30503_5_gram2_run0Rows.map Grid.ofRows
private theorem box30503_5_gram2_run0_eq : (box30503_5_gram0_right.bind (run row30503Orientation.signs 24 0x958681b5b2958093856390b2b16053205086b982b082b698b695b295b163b392b982b652b0985497b295b98292302130)) = box30503_5_gram2_run0 := by decide +kernel

private theorem box30503_5_gram2_run : box30503_5_gram0_right.bind (run row30503Orientation.signs 24 0x958681b5b2958093856390b2b16053205086b982b082b698b695b295b163b392b982b652b0985497b295b98292302130) = box30503_5_gram2_run0 :=
  box30503_5_gram2_run0_eq

private def box30503_5_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30503Orientation.signs box30503_5_gram2_run0 0 0 2 3 (137649625014182) false).map Grid.toRows)
private def box30503_5_gram2_left : Option (Grid 12) := box30503_5_gram2_leftRows.map Grid.ofRows
private theorem box30503_5_gram2_left_eq : splitChild? row30503Orientation.signs box30503_5_gram2_run0 0 0 2 3 (137649625014182) false = box30503_5_gram2_left := by decide +kernel

private def box30503_5_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30503Orientation.signs box30503_5_gram2_run0 0 0 2 3 (137649625014182) true).map Grid.toRows)
private def box30503_5_gram2_right : Option (Grid 12) := box30503_5_gram2_rightRows.map Grid.ofRows
private theorem box30503_5_gram2_right_eq : splitChild? row30503Orientation.signs box30503_5_gram2_run0 0 0 2 3 (137649625014182) true = box30503_5_gram2_right := by decide +kernel

private def box30503_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30503_5_gram2_left.bind (run row30503Orientation.signs 32 0x91a7a197719591757594a194719495749174a954a95397537453a3727562547153713271763176213160712074baa5b9a2b9a2977495439561757194a9542173b492547174baa5b9429742957194a954b492547174ba42977194a974b4924280312074ba4297b492409171904280218074ba429791b58093916390b2b492b982409174ba429791b5b792b492428074ba4297b495b29590b2b792b98240915431312074ba91b5b495b295916390b2b792b982b082439154312180312091b5b2958093916390b2b982b08243912180312091b5b2958093916390b2b982b082218071203120a597958681b5b29580938563975390b27692b982b08270324031218092305320))).map Grid.toRows)
private def box30503_5_gram3_run0 : Option (Grid 12) := box30503_5_gram3_run0Rows.map Grid.ofRows
private theorem box30503_5_gram3_run0_eq : (box30503_5_gram2_left.bind (run row30503Orientation.signs 32 0x91a7a197719591757594a194719495749174a954a95397537453a3727562547153713271763176213160712074baa5b9a2b9a2977495439561757194a9542173b492547174baa5b9429742957194a954b492547174ba42977194a974b4924280312074ba4297b492409171904280218074ba429791b58093916390b2b492b982409174ba429791b5b792b492428074ba4297b495b29590b2b792b98240915431312074ba91b5b495b295916390b2b792b982b082439154312180312091b5b2958093916390b2b982b08243912180312091b5b2958093916390b2b982b082218071203120a597958681b5b29580938563975390b27692b982b08270324031218092305320)) = box30503_5_gram3_run0 := by decide +kernel

private def box30503_5_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30503_5_gram3_run0.bind (run row30503Orientation.signs 32 0x91a7a197719591757594a194719495749174a954a95397537453a3727562547153713271763176213160712074baa5b9a2b9a2977495439561757194a9542173b492547174baa5b9429742957194a954b492547174ba42977194a974b4924280312074ba4297b492409171904280218074ba429791b58093916390b2b492b982409174ba429791b5b792b492428074ba4297b495b29590b2b792b98240915431312074ba91b5b495b295916390b2b792b982b082439154312180312091b5b29580939163))).map Grid.toRows)
private def box30503_5_gram3_run32 : Option (Grid 12) := box30503_5_gram3_run32Rows.map Grid.ofRows
private theorem box30503_5_gram3_run32_eq : (box30503_5_gram3_run0.bind (run row30503Orientation.signs 32 0x91a7a197719591757594a194719495749174a954a95397537453a3727562547153713271763176213160712074baa5b9a2b9a2977495439561757194a9542173b492547174baa5b9429742957194a954b492547174ba42977194a974b4924280312074ba4297b492409171904280218074ba429791b58093916390b2b492b982409174ba429791b5b792b492428074ba4297b495b29590b2b792b98240915431312074ba91b5b495b295916390b2b792b982b082439154312180312091b5b29580939163)) = box30503_5_gram3_run32 := by decide +kernel

private def box30503_5_gram3_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30503_5_gram3_run32.bind (run row30503Orientation.signs 32 0x91a7a197719591757594a194719495749174a954a95397537453a3727562547153713271763176213160712074baa5b9a2b9a2977495439561757194a9542173b492547174baa5b9429742957194a954b492547174ba42977194a974b4924280312074ba4297b492409171904280218074ba429791b58093916390b2b492b982409174ba))).map Grid.toRows)
private def box30503_5_gram3_run64 : Option (Grid 12) := box30503_5_gram3_run64Rows.map Grid.ofRows
private theorem box30503_5_gram3_run64_eq : (box30503_5_gram3_run32.bind (run row30503Orientation.signs 32 0x91a7a197719591757594a194719495749174a954a95397537453a3727562547153713271763176213160712074baa5b9a2b9a2977495439561757194a9542173b492547174baa5b9429742957194a954b492547174ba42977194a974b4924280312074ba4297b492409171904280218074ba429791b58093916390b2b492b982409174ba)) = box30503_5_gram3_run64 := by decide +kernel

private def box30503_5_gram3_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30503_5_gram3_run64.bind (run row30503Orientation.signs 32 0x91a7a197719591757594a194719495749174a954a95397537453a3727562547153713271763176213160712074baa5b9a2b9a2977495439561757194a9542173b4925471))).map Grid.toRows)
private def box30503_5_gram3_run96 : Option (Grid 12) := box30503_5_gram3_run96Rows.map Grid.ofRows
private theorem box30503_5_gram3_run96_eq : (box30503_5_gram3_run64.bind (run row30503Orientation.signs 32 0x91a7a197719591757594a194719495749174a954a95397537453a3727562547153713271763176213160712074baa5b9a2b9a2977495439561757194a9542173b4925471)) = box30503_5_gram3_run96 := by decide +kernel

private def box30503_5_gram3_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30503_5_gram3_run96.bind (run row30503Orientation.signs 2 0x91a7a197))).map Grid.toRows)
private def box30503_5_gram3_run128 : Option (Grid 12) := box30503_5_gram3_run128Rows.map Grid.ofRows
private theorem box30503_5_gram3_run128_eq : (box30503_5_gram3_run96.bind (run row30503Orientation.signs 2 0x91a7a197)) = box30503_5_gram3_run128 := by decide +kernel

private theorem box30503_5_gram3_run : box30503_5_gram2_left.bind (run row30503Orientation.signs 130 0x91a7a197719591757594a194719495749174a954a95397537453a3727562547153713271763176213160712074baa5b9a2b9a2977495439561757194a9542173b492547174baa5b9429742957194a954b492547174ba42977194a974b4924280312074ba4297b492409171904280218074ba429791b58093916390b2b492b982409174ba429791b5b792b492428074ba4297b495b29590b2b792b98240915431312074ba91b5b495b295916390b2b792b982b082439154312180312091b5b2958093916390b2b982b08243912180312091b5b2958093916390b2b982b082218071203120a597958681b5b29580938563975390b27692b982b08270324031218092305320) = box30503_5_gram3_run128 :=
  run_from_eq row30503Orientation.signs 32 98 0x91a7a197719591757594a194719495749174a954a95397537453a3727562547153713271763176213160712074baa5b9a2b9a2977495439561757194a9542173b492547174baa5b9429742957194a954b492547174ba42977194a974b4924280312074ba4297b492409171904280218074ba429791b58093916390b2b492b982409174ba429791b5b792b492428074ba4297b495b29590b2b792b98240915431312074ba91b5b495b295916390b2b792b982b082439154312180312091b5b2958093916390b2b982b08243912180312091b5b2958093916390b2b982b082218071203120a597958681b5b29580938563975390b27692b982b08270324031218092305320 box30503_5_gram3_run0_eq (run_from_eq row30503Orientation.signs 32 66 0x91a7a197719591757594a194719495749174a954a95397537453a3727562547153713271763176213160712074baa5b9a2b9a2977495439561757194a9542173b492547174baa5b9429742957194a954b492547174ba42977194a974b4924280312074ba4297b492409171904280218074ba429791b58093916390b2b492b982409174ba429791b5b792b492428074ba4297b495b29590b2b792b98240915431312074ba91b5b495b295916390b2b792b982b082439154312180312091b5b29580939163 box30503_5_gram3_run32_eq (run_from_eq row30503Orientation.signs 32 34 0x91a7a197719591757594a194719495749174a954a95397537453a3727562547153713271763176213160712074baa5b9a2b9a2977495439561757194a9542173b492547174baa5b9429742957194a954b492547174ba42977194a974b4924280312074ba4297b492409171904280218074ba429791b58093916390b2b492b982409174ba box30503_5_gram3_run64_eq (run_from_eq row30503Orientation.signs 32 2 0x91a7a197719591757594a194719495749174a954a95397537453a3727562547153713271763176213160712074baa5b9a2b9a2977495439561757194a9542173b4925471 box30503_5_gram3_run96_eq (box30503_5_gram3_run128_eq))))

def box30503_5_gram3 : Tree 12 := .close 130 0x91a7a197719591757594a194719495749174a954a95397537453a3727562547153713271763176213160712074baa5b9a2b9a2977495439561757194a9542173b492547174baa5b9429742957194a954b492547174ba42977194a974b4924280312074ba4297b492409171904280218074ba429791b58093916390b2b492b982409174ba429791b5b792b492428074ba4297b495b29590b2b792b98240915431312074ba91b5b495b295916390b2b792b982b082439154312180312091b5b2958093916390b2b982b08243912180312091b5b2958093916390b2b982b082218071203120a597958681b5b29580938563975390b27692b982b08270324031218092305320
private theorem box30503_5_gram3_checked : box30503_5_gram3.checkToFrom row30503Orientation.signs (fun _ => false) box30503_5_gram2_left = true :=
  Tree.checkToFrom_close_eq box30503_5_gram3_run (by decide +kernel)

private def box30503_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30503_5_gram2_right.bind (run row30503Orientation.signs 1 0x6032))).map Grid.toRows)
private def box30503_5_gram4_run0 : Option (Grid 12) := box30503_5_gram4_run0Rows.map Grid.ofRows
private theorem box30503_5_gram4_run0_eq : (box30503_5_gram2_right.bind (run row30503Orientation.signs 1 0x6032)) = box30503_5_gram4_run0 := by decide +kernel

private theorem box30503_5_gram4_run : box30503_5_gram2_right.bind (run row30503Orientation.signs 1 0x6032) = box30503_5_gram4_run0 :=
  box30503_5_gram4_run0_eq

def box30503_5_gram4 : Tree 12 := .close 1 0x6032
private theorem box30503_5_gram4_checked : box30503_5_gram4.checkToFrom row30503Orientation.signs (fun _ => false) box30503_5_gram2_right = true :=
  Tree.checkToFrom_close_eq box30503_5_gram4_run (by decide +kernel)

def box30503_5_gram2 : Tree 12 := .split 24 0x958681b5b2958093856390b2b16053205086b982b082b698b695b295b163b392b982b652b0985497b295b98292302130 2 3 (137649625014182) box30503_5_gram3 box30503_5_gram4
private theorem box30503_5_gram2_checked : box30503_5_gram2.checkToFrom row30503Orientation.signs (fun _ => false) box30503_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box30503_5_gram2_run box30503_5_gram2_left_eq box30503_5_gram2_right_eq box30503_5_gram3_checked box30503_5_gram4_checked

def box30503_5_gram0 : Tree 12 := .split 12 0x329853869280852050868093906385975396908687633160 2 3 (113158039294603) box30503_5_gram1 box30503_5_gram2
private theorem box30503_5_gram0_checked : box30503_5_gram0.checkToFrom row30503Orientation.signs (fun _ => false) box30503_5_start = true :=
  Tree.checkToFrom_split_eq box30503_5_gram0_run box30503_5_gram0_left_eq box30503_5_gram0_right_eq box30503_5_gram1_checked box30503_5_gram2_checked

def box30503_5 : CoherenceTree 12 := .box box30503_5_gram0

theorem box30503_5_checked : box30503_5.withAngles row30503Pattern row30503Orientation.signs row30503Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30503Pattern) (s := row30503Orientation.signs) (cuts := row30503Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box30503_5_gram0)
    box30503_5_start_eq box30503_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
