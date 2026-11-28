module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box14.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box14.Bounds

/-! # Gram checks for row 36647 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36647_14_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram28_left.bind (run row36647Orientation.signs 4 0x42a621a686946194))).map Grid.toRows)
private def box36647_14_gram29_run0 : Option (Grid 11) := box36647_14_gram29_run0Rows.map Grid.ofRows
private theorem box36647_14_gram29_run0_eq : (box36647_14_gram28_left.bind (run row36647Orientation.signs 4 0x42a621a686946194)) = box36647_14_gram29_run0 := by decide +kernel

private theorem box36647_14_gram29_run : box36647_14_gram28_left.bind (run row36647Orientation.signs 4 0x42a621a686946194) = box36647_14_gram29_run0 :=
  box36647_14_gram29_run0_eq

private def box36647_14_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram29_run0 0 0 5 6 (77382656350752) false).map Grid.toRows)
private def box36647_14_gram29_left : Option (Grid 11) := box36647_14_gram29_leftRows.map Grid.ofRows
private theorem box36647_14_gram29_left_eq : splitChild? row36647Orientation.signs box36647_14_gram29_run0 0 0 5 6 (77382656350752) false = box36647_14_gram29_left := by decide +kernel

private def box36647_14_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram29_run0 0 0 5 6 (77382656350752) true).map Grid.toRows)
private def box36647_14_gram29_right : Option (Grid 11) := box36647_14_gram29_rightRows.map Grid.ofRows
private theorem box36647_14_gram29_right_eq : splitChild? row36647Orientation.signs box36647_14_gram29_run0 0 0 5 6 (77382656350752) true = box36647_14_gram29_right := by decide +kernel

private def box36647_14_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram29_left.bind (run row36647Orientation.signs 5 0x86a4a465a452a2654265))).map Grid.toRows)
private def box36647_14_gram30_run0 : Option (Grid 11) := box36647_14_gram30_run0Rows.map Grid.ofRows
private theorem box36647_14_gram30_run0_eq : (box36647_14_gram29_left.bind (run row36647Orientation.signs 5 0x86a4a465a452a2654265)) = box36647_14_gram30_run0 := by decide +kernel

private theorem box36647_14_gram30_run : box36647_14_gram29_left.bind (run row36647Orientation.signs 5 0x86a4a465a452a2654265) = box36647_14_gram30_run0 :=
  box36647_14_gram30_run0_eq

private def box36647_14_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram30_run0 0 0 4 5 (15741129565987) false).map Grid.toRows)
private def box36647_14_gram30_left : Option (Grid 11) := box36647_14_gram30_leftRows.map Grid.ofRows
private theorem box36647_14_gram30_left_eq : splitChild? row36647Orientation.signs box36647_14_gram30_run0 0 0 4 5 (15741129565987) false = box36647_14_gram30_left := by decide +kernel

private def box36647_14_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram30_run0 0 0 4 5 (15741129565987) true).map Grid.toRows)
private def box36647_14_gram30_right : Option (Grid 11) := box36647_14_gram30_rightRows.map Grid.ofRows
private theorem box36647_14_gram30_right_eq : splitChild? row36647Orientation.signs box36647_14_gram30_run0 0 0 4 5 (15741129565987) true = box36647_14_gram30_right := by decide +kernel

private def box36647_14_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram30_left.bind (run row36647Orientation.signs 8 0x85a6865485a686547254715485a621547495426595649541))).map Grid.toRows)
private def box36647_14_gram31_run0 : Option (Grid 11) := box36647_14_gram31_run0Rows.map Grid.ofRows
private theorem box36647_14_gram31_run0_eq : (box36647_14_gram30_left.bind (run row36647Orientation.signs 8 0x85a6865485a686547254715485a621547495426595649541)) = box36647_14_gram31_run0 := by decide +kernel

private def box36647_14_gram31_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram31_run0.bind (run row36647Orientation.signs 4 0x85a6865485a68654))).map Grid.toRows)
private def box36647_14_gram31_run8 : Option (Grid 11) := box36647_14_gram31_run8Rows.map Grid.ofRows
private theorem box36647_14_gram31_run8_eq : (box36647_14_gram31_run0.bind (run row36647Orientation.signs 4 0x85a6865485a68654)) = box36647_14_gram31_run8 := by decide +kernel

private theorem box36647_14_gram31_run : box36647_14_gram30_left.bind (run row36647Orientation.signs 12 0x85a6865485a686547254715485a621547495426595649541) = box36647_14_gram31_run8 :=
  run_from_eq row36647Orientation.signs 8 4 0x85a6865485a686547254715485a621547495426595649541 box36647_14_gram31_run0_eq (box36647_14_gram31_run8_eq)

private def box36647_14_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram31_run8 0 0 4 6 (-188337404563329) false).map Grid.toRows)
private def box36647_14_gram31_left : Option (Grid 11) := box36647_14_gram31_leftRows.map Grid.ofRows
private theorem box36647_14_gram31_left_eq : splitChild? row36647Orientation.signs box36647_14_gram31_run8 0 0 4 6 (-188337404563329) false = box36647_14_gram31_left := by decide +kernel

private def box36647_14_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram31_run8 0 0 4 6 (-188337404563329) true).map Grid.toRows)
private def box36647_14_gram31_right : Option (Grid 11) := box36647_14_gram31_rightRows.map Grid.ofRows
private theorem box36647_14_gram31_right_eq : splitChild? row36647Orientation.signs box36647_14_gram31_run8 0 0 4 6 (-188337404563329) true = box36647_14_gram31_right := by decide +kernel

private def box36647_14_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram31_left.bind (run row36647Orientation.signs 8 0x93729351327031203298539782a69286986486547254215470838273879274928092938293729041327085a692a682a642a6a986a4868265a984986485648654725440517041502185a67495a46542652165869461949564916486546154))).map Grid.toRows)
private def box36647_14_gram32_run0 : Option (Grid 11) := box36647_14_gram32_run0Rows.map Grid.ofRows
private theorem box36647_14_gram32_run0_eq : (box36647_14_gram31_left.bind (run row36647Orientation.signs 8 0x93729351327031203298539782a69286986486547254215470838273879274928092938293729041327085a692a682a642a6a986a4868265a984986485648654725440517041502185a67495a46542652165869461949564916486546154)) = box36647_14_gram32_run0 := by decide +kernel

private def box36647_14_gram32_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram32_run0.bind (run row36647Orientation.signs 8 0x93729351327031203298539782a69286986486547254215470838273879274928092938293729041327085a692a682a642a6a986a4868265a984986485648654725440517041502185a67495a465))).map Grid.toRows)
private def box36647_14_gram32_run8 : Option (Grid 11) := box36647_14_gram32_run8Rows.map Grid.ofRows
private theorem box36647_14_gram32_run8_eq : (box36647_14_gram32_run0.bind (run row36647Orientation.signs 8 0x93729351327031203298539782a69286986486547254215470838273879274928092938293729041327085a692a682a642a6a986a4868265a984986485648654725440517041502185a67495a465)) = box36647_14_gram32_run8 := by decide +kernel

private def box36647_14_gram32_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram32_run8.bind (run row36647Orientation.signs 8 0x93729351327031203298539782a69286986486547254215470838273879274928092938293729041327085a692a682a642a6a986a4868265a98498648564))).map Grid.toRows)
private def box36647_14_gram32_run16 : Option (Grid 11) := box36647_14_gram32_run16Rows.map Grid.ofRows
private theorem box36647_14_gram32_run16_eq : (box36647_14_gram32_run8.bind (run row36647Orientation.signs 8 0x93729351327031203298539782a69286986486547254215470838273879274928092938293729041327085a692a682a642a6a986a4868265a98498648564)) = box36647_14_gram32_run16 := by decide +kernel

private def box36647_14_gram32_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram32_run16.bind (run row36647Orientation.signs 8 0x93729351327031203298539782a69286986486547254215470838273879274928092938293729041327085a692a6))).map Grid.toRows)
private def box36647_14_gram32_run24 : Option (Grid 11) := box36647_14_gram32_run24Rows.map Grid.ofRows
private theorem box36647_14_gram32_run24_eq : (box36647_14_gram32_run16.bind (run row36647Orientation.signs 8 0x93729351327031203298539782a69286986486547254215470838273879274928092938293729041327085a692a6)) = box36647_14_gram32_run24 := by decide +kernel

private def box36647_14_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram32_run24.bind (run row36647Orientation.signs 8 0x93729351327031203298539782a692869864865472542154708382738792))).map Grid.toRows)
private def box36647_14_gram32_run32 : Option (Grid 11) := box36647_14_gram32_run32Rows.map Grid.ofRows
private theorem box36647_14_gram32_run32_eq : (box36647_14_gram32_run24.bind (run row36647Orientation.signs 8 0x93729351327031203298539782a692869864865472542154708382738792)) = box36647_14_gram32_run32 := by decide +kernel

private def box36647_14_gram32_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram32_run32.bind (run row36647Orientation.signs 7 0x93729351327031203298539782a6))).map Grid.toRows)
private def box36647_14_gram32_run40 : Option (Grid 11) := box36647_14_gram32_run40Rows.map Grid.ofRows
private theorem box36647_14_gram32_run40_eq : (box36647_14_gram32_run32.bind (run row36647Orientation.signs 7 0x93729351327031203298539782a6)) = box36647_14_gram32_run40 := by decide +kernel

private theorem box36647_14_gram32_run : box36647_14_gram31_left.bind (run row36647Orientation.signs 47 0x93729351327031203298539782a69286986486547254215470838273879274928092938293729041327085a692a682a642a6a986a4868265a984986485648654725440517041502185a67495a46542652165869461949564916486546154) = box36647_14_gram32_run40 :=
  run_from_eq row36647Orientation.signs 8 39 0x93729351327031203298539782a69286986486547254215470838273879274928092938293729041327085a692a682a642a6a986a4868265a984986485648654725440517041502185a67495a46542652165869461949564916486546154 box36647_14_gram32_run0_eq (run_from_eq row36647Orientation.signs 8 31 0x93729351327031203298539782a69286986486547254215470838273879274928092938293729041327085a692a682a642a6a986a4868265a984986485648654725440517041502185a67495a465 box36647_14_gram32_run8_eq (run_from_eq row36647Orientation.signs 8 23 0x93729351327031203298539782a69286986486547254215470838273879274928092938293729041327085a692a682a642a6a986a4868265a98498648564 box36647_14_gram32_run16_eq (run_from_eq row36647Orientation.signs 8 15 0x93729351327031203298539782a69286986486547254215470838273879274928092938293729041327085a692a6 box36647_14_gram32_run24_eq (run_from_eq row36647Orientation.signs 8 7 0x93729351327031203298539782a692869864865472542154708382738792 box36647_14_gram32_run32_eq (box36647_14_gram32_run40_eq)))))

def box36647_14_gram32 : Tree 11 := .close 47 0x93729351327031203298539782a69286986486547254215470838273879274928092938293729041327085a692a682a642a6a986a4868265a984986485648654725440517041502185a67495a46542652165869461949564916486546154
private theorem box36647_14_gram32_checked : box36647_14_gram32.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram31_left = true :=
  Tree.checkToFrom_close_eq box36647_14_gram32_run (by decide +kernel)

private def box36647_14_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram31_right.bind (run row36647Orientation.signs 8 0x52105097708380738092907287429051509782a6928674959864865470838273809287429541904185a682a67495865492547254915421548273874240519541502185a682a674958265426521656194986495648564916486546154))).map Grid.toRows)
private def box36647_14_gram33_run0 : Option (Grid 11) := box36647_14_gram33_run0Rows.map Grid.ofRows
private theorem box36647_14_gram33_run0_eq : (box36647_14_gram31_right.bind (run row36647Orientation.signs 8 0x52105097708380738092907287429051509782a6928674959864865470838273809287429541904185a682a67495865492547254915421548273874240519541502185a682a674958265426521656194986495648564916486546154)) = box36647_14_gram33_run0 := by decide +kernel

private def box36647_14_gram33_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram33_run0.bind (run row36647Orientation.signs 8 0x52105097708380738092907287429051509782a6928674959864865470838273809287429541904185a682a67495865492547254915421548273874240519541502185a682a6749582654265))).map Grid.toRows)
private def box36647_14_gram33_run8 : Option (Grid 11) := box36647_14_gram33_run8Rows.map Grid.ofRows
private theorem box36647_14_gram33_run8_eq : (box36647_14_gram33_run0.bind (run row36647Orientation.signs 8 0x52105097708380738092907287429051509782a6928674959864865470838273809287429541904185a682a67495865492547254915421548273874240519541502185a682a6749582654265)) = box36647_14_gram33_run8 := by decide +kernel

private def box36647_14_gram33_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram33_run8.bind (run row36647Orientation.signs 8 0x52105097708380738092907287429051509782a6928674959864865470838273809287429541904185a682a674958654925472549154215482738742))).map Grid.toRows)
private def box36647_14_gram33_run16 : Option (Grid 11) := box36647_14_gram33_run16Rows.map Grid.ofRows
private theorem box36647_14_gram33_run16_eq : (box36647_14_gram33_run8.bind (run row36647Orientation.signs 8 0x52105097708380738092907287429051509782a6928674959864865470838273809287429541904185a682a674958654925472549154215482738742)) = box36647_14_gram33_run16 := by decide +kernel

private def box36647_14_gram33_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram33_run16.bind (run row36647Orientation.signs 8 0x52105097708380738092907287429051509782a6928674959864865470838273809287429541904185a682a6))).map Grid.toRows)
private def box36647_14_gram33_run24 : Option (Grid 11) := box36647_14_gram33_run24Rows.map Grid.ofRows
private theorem box36647_14_gram33_run24_eq : (box36647_14_gram33_run16.bind (run row36647Orientation.signs 8 0x52105097708380738092907287429051509782a6928674959864865470838273809287429541904185a682a6)) = box36647_14_gram33_run24 := by decide +kernel

private def box36647_14_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram33_run24.bind (run row36647Orientation.signs 8 0x52105097708380738092907287429051509782a69286749598648654))).map Grid.toRows)
private def box36647_14_gram33_run32 : Option (Grid 11) := box36647_14_gram33_run32Rows.map Grid.ofRows
private theorem box36647_14_gram33_run32_eq : (box36647_14_gram33_run24.bind (run row36647Orientation.signs 8 0x52105097708380738092907287429051509782a69286749598648654)) = box36647_14_gram33_run32 := by decide +kernel

private def box36647_14_gram33_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram33_run32.bind (run row36647Orientation.signs 6 0x521050977083807380929072))).map Grid.toRows)
private def box36647_14_gram33_run40 : Option (Grid 11) := box36647_14_gram33_run40Rows.map Grid.ofRows
private theorem box36647_14_gram33_run40_eq : (box36647_14_gram33_run32.bind (run row36647Orientation.signs 6 0x521050977083807380929072)) = box36647_14_gram33_run40 := by decide +kernel

private theorem box36647_14_gram33_run : box36647_14_gram31_right.bind (run row36647Orientation.signs 46 0x52105097708380738092907287429051509782a6928674959864865470838273809287429541904185a682a67495865492547254915421548273874240519541502185a682a674958265426521656194986495648564916486546154) = box36647_14_gram33_run40 :=
  run_from_eq row36647Orientation.signs 8 38 0x52105097708380738092907287429051509782a6928674959864865470838273809287429541904185a682a67495865492547254915421548273874240519541502185a682a674958265426521656194986495648564916486546154 box36647_14_gram33_run0_eq (run_from_eq row36647Orientation.signs 8 30 0x52105097708380738092907287429051509782a6928674959864865470838273809287429541904185a682a67495865492547254915421548273874240519541502185a682a6749582654265 box36647_14_gram33_run8_eq (run_from_eq row36647Orientation.signs 8 22 0x52105097708380738092907287429051509782a6928674959864865470838273809287429541904185a682a674958654925472549154215482738742 box36647_14_gram33_run16_eq (run_from_eq row36647Orientation.signs 8 14 0x52105097708380738092907287429051509782a6928674959864865470838273809287429541904185a682a6 box36647_14_gram33_run24_eq (run_from_eq row36647Orientation.signs 8 6 0x52105097708380738092907287429051509782a69286749598648654 box36647_14_gram33_run32_eq (box36647_14_gram33_run40_eq)))))

def box36647_14_gram33 : Tree 11 := .close 46 0x52105097708380738092907287429051509782a6928674959864865470838273809287429541904185a682a67495865492547254915421548273874240519541502185a682a674958265426521656194986495648564916486546154
private theorem box36647_14_gram33_checked : box36647_14_gram33.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram31_right = true :=
  Tree.checkToFrom_close_eq box36647_14_gram33_run (by decide +kernel)

def box36647_14_gram31 : Tree 11 := .split 12 0x85a6865485a686547254715485a621547495426595649541 4 6 (-188337404563329) box36647_14_gram32 box36647_14_gram33
private theorem box36647_14_gram31_checked : box36647_14_gram31.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram30_left = true :=
  Tree.checkToFrom_split_eq box36647_14_gram31_run box36647_14_gram31_left_eq box36647_14_gram31_right_eq box36647_14_gram32_checked box36647_14_gram33_checked

private def box36647_14_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram30_right.bind (run row36647Orientation.signs 2 0x91549564))).map Grid.toRows)
private def box36647_14_gram34_run0 : Option (Grid 11) := box36647_14_gram34_run0Rows.map Grid.ofRows
private theorem box36647_14_gram34_run0_eq : (box36647_14_gram30_right.bind (run row36647Orientation.signs 2 0x91549564)) = box36647_14_gram34_run0 := by decide +kernel

private theorem box36647_14_gram34_run : box36647_14_gram30_right.bind (run row36647Orientation.signs 2 0x91549564) = box36647_14_gram34_run0 :=
  box36647_14_gram34_run0_eq

private def box36647_14_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram34_run0 0 0 4 6 (-188337404563329) false).map Grid.toRows)
private def box36647_14_gram34_left : Option (Grid 11) := box36647_14_gram34_leftRows.map Grid.ofRows
private theorem box36647_14_gram34_left_eq : splitChild? row36647Orientation.signs box36647_14_gram34_run0 0 0 4 6 (-188337404563329) false = box36647_14_gram34_left := by decide +kernel

private def box36647_14_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram34_run0 0 0 4 6 (-188337404563329) true).map Grid.toRows)
private def box36647_14_gram34_right : Option (Grid 11) := box36647_14_gram34_rightRows.map Grid.ofRows
private theorem box36647_14_gram34_right_eq : splitChild? row36647Orientation.signs box36647_14_gram34_run0 0 0 4 6 (-188337404563329) true = box36647_14_gram34_right := by decide +kernel

private def box36647_14_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram34_left.bind (run row36647Orientation.signs 8 0x325431542153435231524361635132515341327031205397438532547083935153418031312053973254934131205397325493413120539793848754325453974385816581949384537485a6438598648654749243a8539785a68654725474929382327085a682a6826598648654704185a686547254715487927492954185a6986485648654925491544051502185a682a674954265216586a4869461949564))).map Grid.toRows)
private def box36647_14_gram35_run0 : Option (Grid 11) := box36647_14_gram35_run0Rows.map Grid.ofRows
private theorem box36647_14_gram35_run0_eq : (box36647_14_gram34_left.bind (run row36647Orientation.signs 8 0x325431542153435231524361635132515341327031205397438532547083935153418031312053973254934131205397325493413120539793848754325453974385816581949384537485a6438598648654749243a8539785a68654725474929382327085a682a6826598648654704185a686547254715487927492954185a6986485648654925491544051502185a682a674954265216586a4869461949564)) = box36647_14_gram35_run0 := by decide +kernel

private def box36647_14_gram35_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram35_run0.bind (run row36647Orientation.signs 8 0x325431542153435231524361635132515341327031205397438532547083935153418031312053973254934131205397325493413120539793848754325453974385816581949384537485a6438598648654749243a8539785a68654725474929382327085a682a6826598648654704185a686547254715487927492954185a6986485648654925491544051502185a6))).map Grid.toRows)
private def box36647_14_gram35_run8 : Option (Grid 11) := box36647_14_gram35_run8Rows.map Grid.ofRows
private theorem box36647_14_gram35_run8_eq : (box36647_14_gram35_run0.bind (run row36647Orientation.signs 8 0x325431542153435231524361635132515341327031205397438532547083935153418031312053973254934131205397325493413120539793848754325453974385816581949384537485a6438598648654749243a8539785a68654725474929382327085a682a6826598648654704185a686547254715487927492954185a6986485648654925491544051502185a6)) = box36647_14_gram35_run8 := by decide +kernel

private def box36647_14_gram35_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram35_run8.bind (run row36647Orientation.signs 8 0x325431542153435231524361635132515341327031205397438532547083935153418031312053973254934131205397325493413120539793848754325453974385816581949384537485a6438598648654749243a8539785a68654725474929382327085a682a6826598648654704185a686547254715487927492954185a6))).map Grid.toRows)
private def box36647_14_gram35_run16 : Option (Grid 11) := box36647_14_gram35_run16Rows.map Grid.ofRows
private theorem box36647_14_gram35_run16_eq : (box36647_14_gram35_run8.bind (run row36647Orientation.signs 8 0x325431542153435231524361635132515341327031205397438532547083935153418031312053973254934131205397325493413120539793848754325453974385816581949384537485a6438598648654749243a8539785a68654725474929382327085a682a6826598648654704185a686547254715487927492954185a6)) = box36647_14_gram35_run16 := by decide +kernel

private def box36647_14_gram35_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram35_run16.bind (run row36647Orientation.signs 8 0x325431542153435231524361635132515341327031205397438532547083935153418031312053973254934131205397325493413120539793848754325453974385816581949384537485a6438598648654749243a8539785a68654725474929382327085a682a68265986486547041))).map Grid.toRows)
private def box36647_14_gram35_run24 : Option (Grid 11) := box36647_14_gram35_run24Rows.map Grid.ofRows
private theorem box36647_14_gram35_run24_eq : (box36647_14_gram35_run16.bind (run row36647Orientation.signs 8 0x325431542153435231524361635132515341327031205397438532547083935153418031312053973254934131205397325493413120539793848754325453974385816581949384537485a6438598648654749243a8539785a68654725474929382327085a682a68265986486547041)) = box36647_14_gram35_run24 := by decide +kernel

private def box36647_14_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram35_run24.bind (run row36647Orientation.signs 8 0x325431542153435231524361635132515341327031205397438532547083935153418031312053973254934131205397325493413120539793848754325453974385816581949384537485a6438598648654749243a8539785a6865472547492))).map Grid.toRows)
private def box36647_14_gram35_run32 : Option (Grid 11) := box36647_14_gram35_run32Rows.map Grid.ofRows
private theorem box36647_14_gram35_run32_eq : (box36647_14_gram35_run24.bind (run row36647Orientation.signs 8 0x325431542153435231524361635132515341327031205397438532547083935153418031312053973254934131205397325493413120539793848754325453974385816581949384537485a6438598648654749243a8539785a6865472547492)) = box36647_14_gram35_run32 := by decide +kernel

private def box36647_14_gram35_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram35_run32.bind (run row36647Orientation.signs 8 0x325431542153435231524361635132515341327031205397438532547083935153418031312053973254934131205397325493413120539793848754325453974385816581949384537485a643859864))).map Grid.toRows)
private def box36647_14_gram35_run40 : Option (Grid 11) := box36647_14_gram35_run40Rows.map Grid.ofRows
private theorem box36647_14_gram35_run40_eq : (box36647_14_gram35_run32.bind (run row36647Orientation.signs 8 0x325431542153435231524361635132515341327031205397438532547083935153418031312053973254934131205397325493413120539793848754325453974385816581949384537485a643859864)) = box36647_14_gram35_run40 := by decide +kernel

private def box36647_14_gram35_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram35_run40.bind (run row36647Orientation.signs 8 0x32543154215343523152436163513251534132703120539743853254708393515341803131205397325493413120539732549341312053979384875432545397))).map Grid.toRows)
private def box36647_14_gram35_run48 : Option (Grid 11) := box36647_14_gram35_run48Rows.map Grid.ofRows
private theorem box36647_14_gram35_run48_eq : (box36647_14_gram35_run40.bind (run row36647Orientation.signs 8 0x32543154215343523152436163513251534132703120539743853254708393515341803131205397325493413120539732549341312053979384875432545397)) = box36647_14_gram35_run48 := by decide +kernel

private def box36647_14_gram35_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram35_run48.bind (run row36647Orientation.signs 8 0x325431542153435231524361635132515341327031205397438532547083935153418031312053973254934131205397))).map Grid.toRows)
private def box36647_14_gram35_run56 : Option (Grid 11) := box36647_14_gram35_run56Rows.map Grid.ofRows
private theorem box36647_14_gram35_run56_eq : (box36647_14_gram35_run48.bind (run row36647Orientation.signs 8 0x325431542153435231524361635132515341327031205397438532547083935153418031312053973254934131205397)) = box36647_14_gram35_run56 := by decide +kernel

private def box36647_14_gram35_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram35_run56.bind (run row36647Orientation.signs 8 0x3254315421534352315243616351325153413270312053974385325470839351))).map Grid.toRows)
private def box36647_14_gram35_run64 : Option (Grid 11) := box36647_14_gram35_run64Rows.map Grid.ofRows
private theorem box36647_14_gram35_run64_eq : (box36647_14_gram35_run56.bind (run row36647Orientation.signs 8 0x3254315421534352315243616351325153413270312053974385325470839351)) = box36647_14_gram35_run64 := by decide +kernel

private def box36647_14_gram35_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram35_run64.bind (run row36647Orientation.signs 8 0x32543154215343523152436163513251))).map Grid.toRows)
private def box36647_14_gram35_run72 : Option (Grid 11) := box36647_14_gram35_run72Rows.map Grid.ofRows
private theorem box36647_14_gram35_run72_eq : (box36647_14_gram35_run64.bind (run row36647Orientation.signs 8 0x32543154215343523152436163513251)) = box36647_14_gram35_run72 := by decide +kernel

private theorem box36647_14_gram35_run : box36647_14_gram34_left.bind (run row36647Orientation.signs 80 0x325431542153435231524361635132515341327031205397438532547083935153418031312053973254934131205397325493413120539793848754325453974385816581949384537485a6438598648654749243a8539785a68654725474929382327085a682a6826598648654704185a686547254715487927492954185a6986485648654925491544051502185a682a674954265216586a4869461949564) = box36647_14_gram35_run72 :=
  run_from_eq row36647Orientation.signs 8 72 0x325431542153435231524361635132515341327031205397438532547083935153418031312053973254934131205397325493413120539793848754325453974385816581949384537485a6438598648654749243a8539785a68654725474929382327085a682a6826598648654704185a686547254715487927492954185a6986485648654925491544051502185a682a674954265216586a4869461949564 box36647_14_gram35_run0_eq (run_from_eq row36647Orientation.signs 8 64 0x325431542153435231524361635132515341327031205397438532547083935153418031312053973254934131205397325493413120539793848754325453974385816581949384537485a6438598648654749243a8539785a68654725474929382327085a682a6826598648654704185a686547254715487927492954185a6986485648654925491544051502185a6 box36647_14_gram35_run8_eq (run_from_eq row36647Orientation.signs 8 56 0x325431542153435231524361635132515341327031205397438532547083935153418031312053973254934131205397325493413120539793848754325453974385816581949384537485a6438598648654749243a8539785a68654725474929382327085a682a6826598648654704185a686547254715487927492954185a6 box36647_14_gram35_run16_eq (run_from_eq row36647Orientation.signs 8 48 0x325431542153435231524361635132515341327031205397438532547083935153418031312053973254934131205397325493413120539793848754325453974385816581949384537485a6438598648654749243a8539785a68654725474929382327085a682a68265986486547041 box36647_14_gram35_run24_eq (run_from_eq row36647Orientation.signs 8 40 0x325431542153435231524361635132515341327031205397438532547083935153418031312053973254934131205397325493413120539793848754325453974385816581949384537485a6438598648654749243a8539785a6865472547492 box36647_14_gram35_run32_eq (run_from_eq row36647Orientation.signs 8 32 0x325431542153435231524361635132515341327031205397438532547083935153418031312053973254934131205397325493413120539793848754325453974385816581949384537485a643859864 box36647_14_gram35_run40_eq (run_from_eq row36647Orientation.signs 8 24 0x32543154215343523152436163513251534132703120539743853254708393515341803131205397325493413120539732549341312053979384875432545397 box36647_14_gram35_run48_eq (run_from_eq row36647Orientation.signs 8 16 0x325431542153435231524361635132515341327031205397438532547083935153418031312053973254934131205397 box36647_14_gram35_run56_eq (run_from_eq row36647Orientation.signs 8 8 0x3254315421534352315243616351325153413270312053974385325470839351 box36647_14_gram35_run64_eq (box36647_14_gram35_run72_eq)))))))))

private def box36647_14_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram35_run72 0 0 5 6 (65054350993799) false).map Grid.toRows)
private def box36647_14_gram35_left : Option (Grid 11) := box36647_14_gram35_leftRows.map Grid.ofRows
private theorem box36647_14_gram35_left_eq : splitChild? row36647Orientation.signs box36647_14_gram35_run72 0 0 5 6 (65054350993799) false = box36647_14_gram35_left := by decide +kernel

private def box36647_14_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram35_run72 0 0 5 6 (65054350993799) true).map Grid.toRows)
private def box36647_14_gram35_right : Option (Grid 11) := box36647_14_gram35_rightRows.map Grid.ofRows
private theorem box36647_14_gram35_right_eq : splitChild? row36647Orientation.signs box36647_14_gram35_run72 0 0 5 6 (65054350993799) true = box36647_14_gram35_right := by decide +kernel

private def box36647_14_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram35_left.bind (run row36647Orientation.signs 1 0x3210))).map Grid.toRows)
private def box36647_14_gram36_run0 : Option (Grid 11) := box36647_14_gram36_run0Rows.map Grid.ofRows
private theorem box36647_14_gram36_run0_eq : (box36647_14_gram35_left.bind (run row36647Orientation.signs 1 0x3210)) = box36647_14_gram36_run0 := by decide +kernel

private theorem box36647_14_gram36_run : box36647_14_gram35_left.bind (run row36647Orientation.signs 1 0x3210) = box36647_14_gram36_run0 :=
  box36647_14_gram36_run0_eq

def box36647_14_gram36 : Tree 11 := .close 1 0x3210
private theorem box36647_14_gram36_checked : box36647_14_gram36.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram35_left = true :=
  Tree.checkToFrom_close_eq box36647_14_gram36_run (by decide +kernel)

private def box36647_14_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram35_right.bind (run row36647Orientation.signs 1 0x3210))).map Grid.toRows)
private def box36647_14_gram37_run0 : Option (Grid 11) := box36647_14_gram37_run0Rows.map Grid.ofRows
private theorem box36647_14_gram37_run0_eq : (box36647_14_gram35_right.bind (run row36647Orientation.signs 1 0x3210)) = box36647_14_gram37_run0 := by decide +kernel

private theorem box36647_14_gram37_run : box36647_14_gram35_right.bind (run row36647Orientation.signs 1 0x3210) = box36647_14_gram37_run0 :=
  box36647_14_gram37_run0_eq

def box36647_14_gram37 : Tree 11 := .close 1 0x3210
private theorem box36647_14_gram37_checked : box36647_14_gram37.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram35_right = true :=
  Tree.checkToFrom_close_eq box36647_14_gram37_run (by decide +kernel)

def box36647_14_gram35 : Tree 11 := .split 80 0x325431542153435231524361635132515341327031205397438532547083935153418031312053973254934131205397325493413120539793848754325453974385816581949384537485a6438598648654749243a8539785a68654725474929382327085a682a6826598648654704185a686547254715487927492954185a6986485648654925491544051502185a682a674954265216586a4869461949564 5 6 (65054350993799) box36647_14_gram36 box36647_14_gram37
private theorem box36647_14_gram35_checked : box36647_14_gram35.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram34_left = true :=
  Tree.checkToFrom_split_eq box36647_14_gram35_run box36647_14_gram35_left_eq box36647_14_gram35_right_eq box36647_14_gram36_checked box36647_14_gram37_checked

private def box36647_14_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram34_right.bind (run row36647Orientation.signs 8 0x85a672548273749287427041327072547154827387427041827374928742725471547492725474927254749282a586a49254915485a6a4654265619495648564))).map Grid.toRows)
private def box36647_14_gram38_run0 : Option (Grid 11) := box36647_14_gram38_run0Rows.map Grid.ofRows
private theorem box36647_14_gram38_run0_eq : (box36647_14_gram34_right.bind (run row36647Orientation.signs 8 0x85a672548273749287427041327072547154827387427041827374928742725471547492725474927254749282a586a49254915485a6a4654265619495648564)) = box36647_14_gram38_run0 := by decide +kernel

private def box36647_14_gram38_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram38_run0.bind (run row36647Orientation.signs 8 0x85a672548273749287427041327072547154827387427041827374928742725471547492725474927254749282a586a4))).map Grid.toRows)
private def box36647_14_gram38_run8 : Option (Grid 11) := box36647_14_gram38_run8Rows.map Grid.ofRows
private theorem box36647_14_gram38_run8_eq : (box36647_14_gram38_run0.bind (run row36647Orientation.signs 8 0x85a672548273749287427041327072547154827387427041827374928742725471547492725474927254749282a586a4)) = box36647_14_gram38_run8 := by decide +kernel

private def box36647_14_gram38_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram38_run8.bind (run row36647Orientation.signs 8 0x85a6725482737492874270413270725471548273874270418273749287427254))).map Grid.toRows)
private def box36647_14_gram38_run16 : Option (Grid 11) := box36647_14_gram38_run16Rows.map Grid.ofRows
private theorem box36647_14_gram38_run16_eq : (box36647_14_gram38_run8.bind (run row36647Orientation.signs 8 0x85a6725482737492874270413270725471548273874270418273749287427254)) = box36647_14_gram38_run16 := by decide +kernel

private def box36647_14_gram38_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram38_run16.bind (run row36647Orientation.signs 8 0x85a67254827374928742704132707254))).map Grid.toRows)
private def box36647_14_gram38_run24 : Option (Grid 11) := box36647_14_gram38_run24Rows.map Grid.ofRows
private theorem box36647_14_gram38_run24_eq : (box36647_14_gram38_run16.bind (run row36647Orientation.signs 8 0x85a67254827374928742704132707254)) = box36647_14_gram38_run24 := by decide +kernel

private theorem box36647_14_gram38_run : box36647_14_gram34_right.bind (run row36647Orientation.signs 32 0x85a672548273749287427041327072547154827387427041827374928742725471547492725474927254749282a586a49254915485a6a4654265619495648564) = box36647_14_gram38_run24 :=
  run_from_eq row36647Orientation.signs 8 24 0x85a672548273749287427041327072547154827387427041827374928742725471547492725474927254749282a586a49254915485a6a4654265619495648564 box36647_14_gram38_run0_eq (run_from_eq row36647Orientation.signs 8 16 0x85a672548273749287427041327072547154827387427041827374928742725471547492725474927254749282a586a4 box36647_14_gram38_run8_eq (run_from_eq row36647Orientation.signs 8 8 0x85a6725482737492874270413270725471548273874270418273749287427254 box36647_14_gram38_run16_eq (box36647_14_gram38_run24_eq)))

private def box36647_14_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram38_run24 0 0 5 6 (65054350993799) false).map Grid.toRows)
private def box36647_14_gram38_left : Option (Grid 11) := box36647_14_gram38_leftRows.map Grid.ofRows
private theorem box36647_14_gram38_left_eq : splitChild? row36647Orientation.signs box36647_14_gram38_run24 0 0 5 6 (65054350993799) false = box36647_14_gram38_left := by decide +kernel

private def box36647_14_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram38_run24 0 0 5 6 (65054350993799) true).map Grid.toRows)
private def box36647_14_gram38_right : Option (Grid 11) := box36647_14_gram38_rightRows.map Grid.ofRows
private theorem box36647_14_gram38_right_eq : splitChild? row36647Orientation.signs box36647_14_gram38_run24 0 0 5 6 (65054350993799) true = box36647_14_gram38_right := by decide +kernel

private def box36647_14_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram38_left.bind (run row36647Orientation.signs 8 0x502121707210509795747254715470838073749280928742904182a6986486549254725491548273749287424051502185a686a582a5a2654265216595648564))).map Grid.toRows)
private def box36647_14_gram39_run0 : Option (Grid 11) := box36647_14_gram39_run0Rows.map Grid.ofRows
private theorem box36647_14_gram39_run0_eq : (box36647_14_gram38_left.bind (run row36647Orientation.signs 8 0x502121707210509795747254715470838073749280928742904182a6986486549254725491548273749287424051502185a686a582a5a2654265216595648564)) = box36647_14_gram39_run0 := by decide +kernel

private def box36647_14_gram39_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram39_run0.bind (run row36647Orientation.signs 8 0x502121707210509795747254715470838073749280928742904182a69864865492547254915482737492874240515021))).map Grid.toRows)
private def box36647_14_gram39_run8 : Option (Grid 11) := box36647_14_gram39_run8Rows.map Grid.ofRows
private theorem box36647_14_gram39_run8_eq : (box36647_14_gram39_run0.bind (run row36647Orientation.signs 8 0x502121707210509795747254715470838073749280928742904182a69864865492547254915482737492874240515021)) = box36647_14_gram39_run8 := by decide +kernel

private def box36647_14_gram39_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram39_run8.bind (run row36647Orientation.signs 8 0x502121707210509795747254715470838073749280928742904182a698648654))).map Grid.toRows)
private def box36647_14_gram39_run16 : Option (Grid 11) := box36647_14_gram39_run16Rows.map Grid.ofRows
private theorem box36647_14_gram39_run16_eq : (box36647_14_gram39_run8.bind (run row36647Orientation.signs 8 0x502121707210509795747254715470838073749280928742904182a698648654)) = box36647_14_gram39_run16 := by decide +kernel

private def box36647_14_gram39_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram39_run16.bind (run row36647Orientation.signs 8 0x50212170721050979574725471547083))).map Grid.toRows)
private def box36647_14_gram39_run24 : Option (Grid 11) := box36647_14_gram39_run24Rows.map Grid.ofRows
private theorem box36647_14_gram39_run24_eq : (box36647_14_gram39_run16.bind (run row36647Orientation.signs 8 0x50212170721050979574725471547083)) = box36647_14_gram39_run24 := by decide +kernel

private theorem box36647_14_gram39_run : box36647_14_gram38_left.bind (run row36647Orientation.signs 32 0x502121707210509795747254715470838073749280928742904182a6986486549254725491548273749287424051502185a686a582a5a2654265216595648564) = box36647_14_gram39_run24 :=
  run_from_eq row36647Orientation.signs 8 24 0x502121707210509795747254715470838073749280928742904182a6986486549254725491548273749287424051502185a686a582a5a2654265216595648564 box36647_14_gram39_run0_eq (run_from_eq row36647Orientation.signs 8 16 0x502121707210509795747254715470838073749280928742904182a69864865492547254915482737492874240515021 box36647_14_gram39_run8_eq (run_from_eq row36647Orientation.signs 8 8 0x502121707210509795747254715470838073749280928742904182a698648654 box36647_14_gram39_run16_eq (box36647_14_gram39_run24_eq)))

def box36647_14_gram39 : Tree 11 := .close 32 0x502121707210509795747254715470838073749280928742904182a6986486549254725491548273749287424051502185a686a582a5a2654265216595648564
private theorem box36647_14_gram39_checked : box36647_14_gram39.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram38_left = true :=
  Tree.checkToFrom_close_eq box36647_14_gram39_run (by decide +kernel)

private def box36647_14_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram38_right.bind (run row36647Orientation.signs 8 0x7210715470838073749280928742904192a682a6a984a9649864865472548273749287424051502185a682a686a5a465a2654265216572548273749287423270))).map Grid.toRows)
private def box36647_14_gram40_run0 : Option (Grid 11) := box36647_14_gram40_run0Rows.map Grid.ofRows
private theorem box36647_14_gram40_run0_eq : (box36647_14_gram38_right.bind (run row36647Orientation.signs 8 0x7210715470838073749280928742904192a682a6a984a9649864865472548273749287424051502185a682a686a5a465a2654265216572548273749287423270)) = box36647_14_gram40_run0 := by decide +kernel

private def box36647_14_gram40_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram40_run0.bind (run row36647Orientation.signs 8 0x7210715470838073749280928742904192a682a6a984a9649864865472548273749287424051502185a682a686a5a465))).map Grid.toRows)
private def box36647_14_gram40_run8 : Option (Grid 11) := box36647_14_gram40_run8Rows.map Grid.ofRows
private theorem box36647_14_gram40_run8_eq : (box36647_14_gram40_run0.bind (run row36647Orientation.signs 8 0x7210715470838073749280928742904192a682a6a984a9649864865472548273749287424051502185a682a686a5a465)) = box36647_14_gram40_run8 := by decide +kernel

private def box36647_14_gram40_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram40_run8.bind (run row36647Orientation.signs 8 0x7210715470838073749280928742904192a682a6a984a9649864865472548273))).map Grid.toRows)
private def box36647_14_gram40_run16 : Option (Grid 11) := box36647_14_gram40_run16Rows.map Grid.ofRows
private theorem box36647_14_gram40_run16_eq : (box36647_14_gram40_run8.bind (run row36647Orientation.signs 8 0x7210715470838073749280928742904192a682a6a984a9649864865472548273)) = box36647_14_gram40_run16 := by decide +kernel

private def box36647_14_gram40_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram40_run16.bind (run row36647Orientation.signs 8 0x72107154708380737492809287429041))).map Grid.toRows)
private def box36647_14_gram40_run24 : Option (Grid 11) := box36647_14_gram40_run24Rows.map Grid.ofRows
private theorem box36647_14_gram40_run24_eq : (box36647_14_gram40_run16.bind (run row36647Orientation.signs 8 0x72107154708380737492809287429041)) = box36647_14_gram40_run24 := by decide +kernel

private theorem box36647_14_gram40_run : box36647_14_gram38_right.bind (run row36647Orientation.signs 32 0x7210715470838073749280928742904192a682a6a984a9649864865472548273749287424051502185a682a686a5a465a2654265216572548273749287423270) = box36647_14_gram40_run24 :=
  run_from_eq row36647Orientation.signs 8 24 0x7210715470838073749280928742904192a682a6a984a9649864865472548273749287424051502185a682a686a5a465a2654265216572548273749287423270 box36647_14_gram40_run0_eq (run_from_eq row36647Orientation.signs 8 16 0x7210715470838073749280928742904192a682a6a984a9649864865472548273749287424051502185a682a686a5a465 box36647_14_gram40_run8_eq (run_from_eq row36647Orientation.signs 8 8 0x7210715470838073749280928742904192a682a6a984a9649864865472548273 box36647_14_gram40_run16_eq (box36647_14_gram40_run24_eq)))

def box36647_14_gram40 : Tree 11 := .close 32 0x7210715470838073749280928742904192a682a6a984a9649864865472548273749287424051502185a682a686a5a465a2654265216572548273749287423270
private theorem box36647_14_gram40_checked : box36647_14_gram40.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram38_right = true :=
  Tree.checkToFrom_close_eq box36647_14_gram40_run (by decide +kernel)

def box36647_14_gram38 : Tree 11 := .split 32 0x85a672548273749287427041327072547154827387427041827374928742725471547492725474927254749282a586a49254915485a6a4654265619495648564 5 6 (65054350993799) box36647_14_gram39 box36647_14_gram40
private theorem box36647_14_gram38_checked : box36647_14_gram38.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram34_right = true :=
  Tree.checkToFrom_split_eq box36647_14_gram38_run box36647_14_gram38_left_eq box36647_14_gram38_right_eq box36647_14_gram39_checked box36647_14_gram40_checked

def box36647_14_gram34 : Tree 11 := .split 2 0x91549564 4 6 (-188337404563329) box36647_14_gram35 box36647_14_gram38
private theorem box36647_14_gram34_checked : box36647_14_gram34.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram30_right = true :=
  Tree.checkToFrom_split_eq box36647_14_gram34_run box36647_14_gram34_left_eq box36647_14_gram34_right_eq box36647_14_gram35_checked box36647_14_gram38_checked

def box36647_14_gram30 : Tree 11 := .split 5 0x86a4a465a452a2654265 4 5 (15741129565987) box36647_14_gram31 box36647_14_gram34
private theorem box36647_14_gram30_checked : box36647_14_gram30.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram29_left = true :=
  Tree.checkToFrom_split_eq box36647_14_gram30_run box36647_14_gram30_left_eq box36647_14_gram30_right_eq box36647_14_gram31_checked box36647_14_gram34_checked

private def box36647_14_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram29_right.bind (run row36647Orientation.signs 6 0x86a443a8a465a452a2654265))).map Grid.toRows)
private def box36647_14_gram41_run0 : Option (Grid 11) := box36647_14_gram41_run0Rows.map Grid.ofRows
private theorem box36647_14_gram41_run0_eq : (box36647_14_gram29_right.bind (run row36647Orientation.signs 6 0x86a443a8a465a452a2654265)) = box36647_14_gram41_run0 := by decide +kernel

private theorem box36647_14_gram41_run : box36647_14_gram29_right.bind (run row36647Orientation.signs 6 0x86a443a8a465a452a2654265) = box36647_14_gram41_run0 :=
  box36647_14_gram41_run0_eq

private def box36647_14_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram41_run0 0 0 4 5 (15741129565987) false).map Grid.toRows)
private def box36647_14_gram41_left : Option (Grid 11) := box36647_14_gram41_leftRows.map Grid.ofRows
private theorem box36647_14_gram41_left_eq : splitChild? row36647Orientation.signs box36647_14_gram41_run0 0 0 4 5 (15741129565987) false = box36647_14_gram41_left := by decide +kernel

private def box36647_14_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram41_run0 0 0 4 5 (15741129565987) true).map Grid.toRows)
private def box36647_14_gram41_right : Option (Grid 11) := box36647_14_gram41_rightRows.map Grid.ofRows
private theorem box36647_14_gram41_right_eq : splitChild? row36647Orientation.signs box36647_14_gram41_run0 0 0 4 5 (15741129565987) true = box36647_14_gram41_right := by decide +kernel

private def box36647_14_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram41_left.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a68654327085a691547054605295415041))).map Grid.toRows)
private def box36647_14_gram42_run0 : Option (Grid 11) := box36647_14_gram42_run0Rows.map Grid.ofRows
private theorem box36647_14_gram42_run0_eq : (box36647_14_gram41_left.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a68654327085a691547054605295415041)) = box36647_14_gram42_run0 := by decide +kernel

private def box36647_14_gram42_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram42_run0.bind (run row36647Orientation.signs 7 0x85a6865485a6865485a6865485a6))).map Grid.toRows)
private def box36647_14_gram42_run8 : Option (Grid 11) := box36647_14_gram42_run8Rows.map Grid.ofRows
private theorem box36647_14_gram42_run8_eq : (box36647_14_gram42_run0.bind (run row36647Orientation.signs 7 0x85a6865485a6865485a6865485a6)) = box36647_14_gram42_run8 := by decide +kernel

private theorem box36647_14_gram42_run : box36647_14_gram41_left.bind (run row36647Orientation.signs 15 0x85a6865485a6865485a6865485a68654327085a691547054605295415041) = box36647_14_gram42_run8 :=
  run_from_eq row36647Orientation.signs 8 7 0x85a6865485a6865485a6865485a68654327085a691547054605295415041 box36647_14_gram42_run0_eq (box36647_14_gram42_run8_eq)

private def box36647_14_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram42_run8 0 0 4 6 (-188337404563329) false).map Grid.toRows)
private def box36647_14_gram42_left : Option (Grid 11) := box36647_14_gram42_leftRows.map Grid.ofRows
private theorem box36647_14_gram42_left_eq : splitChild? row36647Orientation.signs box36647_14_gram42_run8 0 0 4 6 (-188337404563329) false = box36647_14_gram42_left := by decide +kernel

private def box36647_14_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram42_run8 0 0 4 6 (-188337404563329) true).map Grid.toRows)
private def box36647_14_gram42_right : Option (Grid 11) := box36647_14_gram42_rightRows.map Grid.ofRows
private theorem box36647_14_gram42_right_eq : splitChild? row36647Orientation.signs box36647_14_gram42_run8 0 0 4 6 (-188337404563329) true = box36647_14_gram42_right := by decide +kernel

private def box36647_14_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram42_left.bind (run row36647Orientation.signs 8 0x975495737453749293725342934131205397329742a695869385438598648654925472549154a498539785a642a6a986958686549382a49885a682a6a9868265986485648654925485a642a674952165869461949564))).map Grid.toRows)
private def box36647_14_gram43_run0 : Option (Grid 11) := box36647_14_gram43_run0Rows.map Grid.ofRows
private theorem box36647_14_gram43_run0_eq : (box36647_14_gram42_left.bind (run row36647Orientation.signs 8 0x975495737453749293725342934131205397329742a695869385438598648654925472549154a498539785a642a6a986958686549382a49885a682a6a9868265986485648654925485a642a674952165869461949564)) = box36647_14_gram43_run0 := by decide +kernel

private def box36647_14_gram43_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram43_run0.bind (run row36647Orientation.signs 8 0x975495737453749293725342934131205397329742a695869385438598648654925472549154a498539785a642a6a986958686549382a49885a682a6a9868265986485648654))).map Grid.toRows)
private def box36647_14_gram43_run8 : Option (Grid 11) := box36647_14_gram43_run8Rows.map Grid.ofRows
private theorem box36647_14_gram43_run8_eq : (box36647_14_gram43_run0.bind (run row36647Orientation.signs 8 0x975495737453749293725342934131205397329742a695869385438598648654925472549154a498539785a642a6a986958686549382a49885a682a6a9868265986485648654)) = box36647_14_gram43_run8 := by decide +kernel

private def box36647_14_gram43_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram43_run8.bind (run row36647Orientation.signs 8 0x975495737453749293725342934131205397329742a695869385438598648654925472549154a498539785a642a6a986958686549382))).map Grid.toRows)
private def box36647_14_gram43_run16 : Option (Grid 11) := box36647_14_gram43_run16Rows.map Grid.ofRows
private theorem box36647_14_gram43_run16_eq : (box36647_14_gram43_run8.bind (run row36647Orientation.signs 8 0x975495737453749293725342934131205397329742a695869385438598648654925472549154a498539785a642a6a986958686549382)) = box36647_14_gram43_run16 := by decide +kernel

private def box36647_14_gram43_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram43_run16.bind (run row36647Orientation.signs 8 0x975495737453749293725342934131205397329742a695869385438598648654925472549154))).map Grid.toRows)
private def box36647_14_gram43_run24 : Option (Grid 11) := box36647_14_gram43_run24Rows.map Grid.ofRows
private theorem box36647_14_gram43_run24_eq : (box36647_14_gram43_run16.bind (run row36647Orientation.signs 8 0x975495737453749293725342934131205397329742a695869385438598648654925472549154)) = box36647_14_gram43_run24 := by decide +kernel

private def box36647_14_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram43_run24.bind (run row36647Orientation.signs 8 0x975495737453749293725342934131205397329742a6))).map Grid.toRows)
private def box36647_14_gram43_run32 : Option (Grid 11) := box36647_14_gram43_run32Rows.map Grid.ofRows
private theorem box36647_14_gram43_run32_eq : (box36647_14_gram43_run24.bind (run row36647Orientation.signs 8 0x975495737453749293725342934131205397329742a6)) = box36647_14_gram43_run32 := by decide +kernel

private def box36647_14_gram43_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram43_run32.bind (run row36647Orientation.signs 3 0x975495737453))).map Grid.toRows)
private def box36647_14_gram43_run40 : Option (Grid 11) := box36647_14_gram43_run40Rows.map Grid.ofRows
private theorem box36647_14_gram43_run40_eq : (box36647_14_gram43_run32.bind (run row36647Orientation.signs 3 0x975495737453)) = box36647_14_gram43_run40 := by decide +kernel

private theorem box36647_14_gram43_run : box36647_14_gram42_left.bind (run row36647Orientation.signs 43 0x975495737453749293725342934131205397329742a695869385438598648654925472549154a498539785a642a6a986958686549382a49885a682a6a9868265986485648654925485a642a674952165869461949564) = box36647_14_gram43_run40 :=
  run_from_eq row36647Orientation.signs 8 35 0x975495737453749293725342934131205397329742a695869385438598648654925472549154a498539785a642a6a986958686549382a49885a682a6a9868265986485648654925485a642a674952165869461949564 box36647_14_gram43_run0_eq (run_from_eq row36647Orientation.signs 8 27 0x975495737453749293725342934131205397329742a695869385438598648654925472549154a498539785a642a6a986958686549382a49885a682a6a9868265986485648654 box36647_14_gram43_run8_eq (run_from_eq row36647Orientation.signs 8 19 0x975495737453749293725342934131205397329742a695869385438598648654925472549154a498539785a642a6a986958686549382 box36647_14_gram43_run16_eq (run_from_eq row36647Orientation.signs 8 11 0x975495737453749293725342934131205397329742a695869385438598648654925472549154 box36647_14_gram43_run24_eq (run_from_eq row36647Orientation.signs 8 3 0x975495737453749293725342934131205397329742a6 box36647_14_gram43_run32_eq (box36647_14_gram43_run40_eq)))))

def box36647_14_gram43 : Tree 11 := .close 43 0x975495737453749293725342934131205397329742a695869385438598648654925472549154a498539785a642a6a986958686549382a49885a682a6a9868265986485648654925485a642a674952165869461949564
private theorem box36647_14_gram43_checked : box36647_14_gram43.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram42_left = true :=
  Tree.checkToFrom_close_eq box36647_14_gram43_run (by decide +kernel)

private def box36647_14_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram42_right.bind (run row36647Orientation.signs 8 0x53415431312054975397439774964385937576949574765493543254957374535342934132703120539743859375537493543254708353423270539785a64385875486547083938280613270539785a682a6749581659864875486547083827393828061954185a682a68265816580658194986487548654925472549154502185a674954265216561949564856486546154))).map Grid.toRows)
private def box36647_14_gram44_run0 : Option (Grid 11) := box36647_14_gram44_run0Rows.map Grid.ofRows
private theorem box36647_14_gram44_run0_eq : (box36647_14_gram42_right.bind (run row36647Orientation.signs 8 0x53415431312054975397439774964385937576949574765493543254957374535342934132703120539743859375537493543254708353423270539785a64385875486547083938280613270539785a682a6749581659864875486547083827393828061954185a682a68265816580658194986487548654925472549154502185a674954265216561949564856486546154)) = box36647_14_gram44_run0 := by decide +kernel

private def box36647_14_gram44_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram44_run0.bind (run row36647Orientation.signs 8 0x53415431312054975397439774964385937576949574765493543254957374535342934132703120539743859375537493543254708353423270539785a64385875486547083938280613270539785a682a6749581659864875486547083827393828061954185a682a68265816580658194986487548654925472549154502185a6))).map Grid.toRows)
private def box36647_14_gram44_run8 : Option (Grid 11) := box36647_14_gram44_run8Rows.map Grid.ofRows
private theorem box36647_14_gram44_run8_eq : (box36647_14_gram44_run0.bind (run row36647Orientation.signs 8 0x53415431312054975397439774964385937576949574765493543254957374535342934132703120539743859375537493543254708353423270539785a64385875486547083938280613270539785a682a6749581659864875486547083827393828061954185a682a68265816580658194986487548654925472549154502185a6)) = box36647_14_gram44_run8 := by decide +kernel

private def box36647_14_gram44_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram44_run8.bind (run row36647Orientation.signs 8 0x53415431312054975397439774964385937576949574765493543254957374535342934132703120539743859375537493543254708353423270539785a64385875486547083938280613270539785a682a6749581659864875486547083827393828061954185a682a68265816580658194))).map Grid.toRows)
private def box36647_14_gram44_run16 : Option (Grid 11) := box36647_14_gram44_run16Rows.map Grid.ofRows
private theorem box36647_14_gram44_run16_eq : (box36647_14_gram44_run8.bind (run row36647Orientation.signs 8 0x53415431312054975397439774964385937576949574765493543254957374535342934132703120539743859375537493543254708353423270539785a64385875486547083938280613270539785a682a6749581659864875486547083827393828061954185a682a68265816580658194)) = box36647_14_gram44_run16 := by decide +kernel

private def box36647_14_gram44_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram44_run16.bind (run row36647Orientation.signs 8 0x53415431312054975397439774964385937576949574765493543254957374535342934132703120539743859375537493543254708353423270539785a64385875486547083938280613270539785a682a674958165986487548654708382739382))).map Grid.toRows)
private def box36647_14_gram44_run24 : Option (Grid 11) := box36647_14_gram44_run24Rows.map Grid.ofRows
private theorem box36647_14_gram44_run24_eq : (box36647_14_gram44_run16.bind (run row36647Orientation.signs 8 0x53415431312054975397439774964385937576949574765493543254957374535342934132703120539743859375537493543254708353423270539785a64385875486547083938280613270539785a682a674958165986487548654708382739382)) = box36647_14_gram44_run24 := by decide +kernel

private def box36647_14_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram44_run24.bind (run row36647Orientation.signs 8 0x53415431312054975397439774964385937576949574765493543254957374535342934132703120539743859375537493543254708353423270539785a64385875486547083938280613270539785a682a6))).map Grid.toRows)
private def box36647_14_gram44_run32 : Option (Grid 11) := box36647_14_gram44_run32Rows.map Grid.ofRows
private theorem box36647_14_gram44_run32_eq : (box36647_14_gram44_run24.bind (run row36647Orientation.signs 8 0x53415431312054975397439774964385937576949574765493543254957374535342934132703120539743859375537493543254708353423270539785a64385875486547083938280613270539785a682a6)) = box36647_14_gram44_run32 := by decide +kernel

private def box36647_14_gram44_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram44_run32.bind (run row36647Orientation.signs 8 0x53415431312054975397439774964385937576949574765493543254957374535342934132703120539743859375537493543254708353423270539785a643858754))).map Grid.toRows)
private def box36647_14_gram44_run40 : Option (Grid 11) := box36647_14_gram44_run40Rows.map Grid.ofRows
private theorem box36647_14_gram44_run40_eq : (box36647_14_gram44_run32.bind (run row36647Orientation.signs 8 0x53415431312054975397439774964385937576949574765493543254957374535342934132703120539743859375537493543254708353423270539785a643858754)) = box36647_14_gram44_run40 := by decide +kernel

private def box36647_14_gram44_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram44_run40.bind (run row36647Orientation.signs 8 0x5341543131205497539743977496438593757694957476549354325495737453534293413270312053974385937553749354))).map Grid.toRows)
private def box36647_14_gram44_run48 : Option (Grid 11) := box36647_14_gram44_run48Rows.map Grid.ofRows
private theorem box36647_14_gram44_run48_eq : (box36647_14_gram44_run40.bind (run row36647Orientation.signs 8 0x5341543131205497539743977496438593757694957476549354325495737453534293413270312053974385937553749354)) = box36647_14_gram44_run48 := by decide +kernel

private def box36647_14_gram44_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram44_run48.bind (run row36647Orientation.signs 8 0x53415431312054975397439774964385937576949574765493543254957374535342))).map Grid.toRows)
private def box36647_14_gram44_run56 : Option (Grid 11) := box36647_14_gram44_run56Rows.map Grid.ofRows
private theorem box36647_14_gram44_run56_eq : (box36647_14_gram44_run48.bind (run row36647Orientation.signs 8 0x53415431312054975397439774964385937576949574765493543254957374535342)) = box36647_14_gram44_run56 := by decide +kernel

private def box36647_14_gram44_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram44_run56.bind (run row36647Orientation.signs 8 0x534154313120549753974397749643859375))).map Grid.toRows)
private def box36647_14_gram44_run64 : Option (Grid 11) := box36647_14_gram44_run64Rows.map Grid.ofRows
private theorem box36647_14_gram44_run64_eq : (box36647_14_gram44_run56.bind (run row36647Orientation.signs 8 0x534154313120549753974397749643859375)) = box36647_14_gram44_run64 := by decide +kernel

private def box36647_14_gram44_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram44_run64.bind (run row36647Orientation.signs 1 0x5341))).map Grid.toRows)
private def box36647_14_gram44_run72 : Option (Grid 11) := box36647_14_gram44_run72Rows.map Grid.ofRows
private theorem box36647_14_gram44_run72_eq : (box36647_14_gram44_run64.bind (run row36647Orientation.signs 1 0x5341)) = box36647_14_gram44_run72 := by decide +kernel

private theorem box36647_14_gram44_run : box36647_14_gram42_right.bind (run row36647Orientation.signs 73 0x53415431312054975397439774964385937576949574765493543254957374535342934132703120539743859375537493543254708353423270539785a64385875486547083938280613270539785a682a6749581659864875486547083827393828061954185a682a68265816580658194986487548654925472549154502185a674954265216561949564856486546154) = box36647_14_gram44_run72 :=
  run_from_eq row36647Orientation.signs 8 65 0x53415431312054975397439774964385937576949574765493543254957374535342934132703120539743859375537493543254708353423270539785a64385875486547083938280613270539785a682a6749581659864875486547083827393828061954185a682a68265816580658194986487548654925472549154502185a674954265216561949564856486546154 box36647_14_gram44_run0_eq (run_from_eq row36647Orientation.signs 8 57 0x53415431312054975397439774964385937576949574765493543254957374535342934132703120539743859375537493543254708353423270539785a64385875486547083938280613270539785a682a6749581659864875486547083827393828061954185a682a68265816580658194986487548654925472549154502185a6 box36647_14_gram44_run8_eq (run_from_eq row36647Orientation.signs 8 49 0x53415431312054975397439774964385937576949574765493543254957374535342934132703120539743859375537493543254708353423270539785a64385875486547083938280613270539785a682a6749581659864875486547083827393828061954185a682a68265816580658194 box36647_14_gram44_run16_eq (run_from_eq row36647Orientation.signs 8 41 0x53415431312054975397439774964385937576949574765493543254957374535342934132703120539743859375537493543254708353423270539785a64385875486547083938280613270539785a682a674958165986487548654708382739382 box36647_14_gram44_run24_eq (run_from_eq row36647Orientation.signs 8 33 0x53415431312054975397439774964385937576949574765493543254957374535342934132703120539743859375537493543254708353423270539785a64385875486547083938280613270539785a682a6 box36647_14_gram44_run32_eq (run_from_eq row36647Orientation.signs 8 25 0x53415431312054975397439774964385937576949574765493543254957374535342934132703120539743859375537493543254708353423270539785a643858754 box36647_14_gram44_run40_eq (run_from_eq row36647Orientation.signs 8 17 0x5341543131205497539743977496438593757694957476549354325495737453534293413270312053974385937553749354 box36647_14_gram44_run48_eq (run_from_eq row36647Orientation.signs 8 9 0x53415431312054975397439774964385937576949574765493543254957374535342 box36647_14_gram44_run56_eq (run_from_eq row36647Orientation.signs 8 1 0x534154313120549753974397749643859375 box36647_14_gram44_run64_eq (box36647_14_gram44_run72_eq)))))))))

def box36647_14_gram44 : Tree 11 := .close 73 0x53415431312054975397439774964385937576949574765493543254957374535342934132703120539743859375537493543254708353423270539785a64385875486547083938280613270539785a682a6749581659864875486547083827393828061954185a682a68265816580658194986487548654925472549154502185a674954265216561949564856486546154
private theorem box36647_14_gram44_checked : box36647_14_gram44.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram42_right = true :=
  Tree.checkToFrom_close_eq box36647_14_gram44_run (by decide +kernel)

def box36647_14_gram42 : Tree 11 := .split 15 0x85a6865485a6865485a6865485a68654327085a691547054605295415041 4 6 (-188337404563329) box36647_14_gram43 box36647_14_gram44
private theorem box36647_14_gram42_checked : box36647_14_gram42.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram41_left = true :=
  Tree.checkToFrom_split_eq box36647_14_gram42_run box36647_14_gram42_left_eq box36647_14_gram42_right_eq box36647_14_gram43_checked box36647_14_gram44_checked

private def box36647_14_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram41_right.bind (run row36647Orientation.signs 4 0x865485a6865485a6))).map Grid.toRows)
private def box36647_14_gram45_run0 : Option (Grid 11) := box36647_14_gram45_run0Rows.map Grid.ofRows
private theorem box36647_14_gram45_run0_eq : (box36647_14_gram41_right.bind (run row36647Orientation.signs 4 0x865485a6865485a6)) = box36647_14_gram45_run0 := by decide +kernel

private theorem box36647_14_gram45_run : box36647_14_gram41_right.bind (run row36647Orientation.signs 4 0x865485a6865485a6) = box36647_14_gram45_run0 :=
  box36647_14_gram45_run0_eq

private def box36647_14_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram45_run0 0 0 4 6 (-188337404563329) false).map Grid.toRows)
private def box36647_14_gram45_left : Option (Grid 11) := box36647_14_gram45_leftRows.map Grid.ofRows
private theorem box36647_14_gram45_left_eq : splitChild? row36647Orientation.signs box36647_14_gram45_run0 0 0 4 6 (-188337404563329) false = box36647_14_gram45_left := by decide +kernel

private def box36647_14_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram45_run0 0 0 4 6 (-188337404563329) true).map Grid.toRows)
private def box36647_14_gram45_right : Option (Grid 11) := box36647_14_gram45_rightRows.map Grid.ofRows
private theorem box36647_14_gram45_right_eq : splitChild? row36647Orientation.signs box36647_14_gram45_run0 0 0 4 6 (-188337404563329) true = box36647_14_gram45_right := by decide +kernel

private def box36647_14_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram45_left.bind (run row36647Orientation.signs 8 0x6594957474535342435132703120539732542154703293413120539742a643859354325421545342a498539785a6a98643859384986486545342539742a643859382a498539785a682a6a98698648654938285a682a69864865485a6865485a6856486549254915485a642a674952165869495646154))).map Grid.toRows)
private def box36647_14_gram46_run0 : Option (Grid 11) := box36647_14_gram46_run0Rows.map Grid.ofRows
private theorem box36647_14_gram46_run0_eq : (box36647_14_gram45_left.bind (run row36647Orientation.signs 8 0x6594957474535342435132703120539732542154703293413120539742a643859354325421545342a498539785a6a98643859384986486545342539742a643859382a498539785a682a6a98698648654938285a682a69864865485a6865485a6856486549254915485a642a674952165869495646154)) = box36647_14_gram46_run0 := by decide +kernel

private def box36647_14_gram46_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram46_run0.bind (run row36647Orientation.signs 8 0x6594957474535342435132703120539732542154703293413120539742a643859354325421545342a498539785a6a98643859384986486545342539742a643859382a498539785a682a6a98698648654938285a682a69864865485a6865485a6856486549254))).map Grid.toRows)
private def box36647_14_gram46_run8 : Option (Grid 11) := box36647_14_gram46_run8Rows.map Grid.ofRows
private theorem box36647_14_gram46_run8_eq : (box36647_14_gram46_run0.bind (run row36647Orientation.signs 8 0x6594957474535342435132703120539732542154703293413120539742a643859354325421545342a498539785a6a98643859384986486545342539742a643859382a498539785a682a6a98698648654938285a682a69864865485a6865485a6856486549254)) = box36647_14_gram46_run8 := by decide +kernel

private def box36647_14_gram46_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram46_run8.bind (run row36647Orientation.signs 8 0x6594957474535342435132703120539732542154703293413120539742a643859354325421545342a498539785a6a98643859384986486545342539742a643859382a498539785a682a6a98698648654938285a682a6))).map Grid.toRows)
private def box36647_14_gram46_run16 : Option (Grid 11) := box36647_14_gram46_run16Rows.map Grid.ofRows
private theorem box36647_14_gram46_run16_eq : (box36647_14_gram46_run8.bind (run row36647Orientation.signs 8 0x6594957474535342435132703120539732542154703293413120539742a643859354325421545342a498539785a6a98643859384986486545342539742a643859382a498539785a682a6a98698648654938285a682a6)) = box36647_14_gram46_run16 := by decide +kernel

private def box36647_14_gram46_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram46_run16.bind (run row36647Orientation.signs 8 0x6594957474535342435132703120539732542154703293413120539742a643859354325421545342a498539785a6a98643859384986486545342539742a643859382a4985397))).map Grid.toRows)
private def box36647_14_gram46_run24 : Option (Grid 11) := box36647_14_gram46_run24Rows.map Grid.ofRows
private theorem box36647_14_gram46_run24_eq : (box36647_14_gram46_run16.bind (run row36647Orientation.signs 8 0x6594957474535342435132703120539732542154703293413120539742a643859354325421545342a498539785a6a98643859384986486545342539742a643859382a4985397)) = box36647_14_gram46_run24 := by decide +kernel

private def box36647_14_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram46_run24.bind (run row36647Orientation.signs 8 0x6594957474535342435132703120539732542154703293413120539742a643859354325421545342a498539785a6a986438593849864))).map Grid.toRows)
private def box36647_14_gram46_run32 : Option (Grid 11) := box36647_14_gram46_run32Rows.map Grid.ofRows
private theorem box36647_14_gram46_run32_eq : (box36647_14_gram46_run24.bind (run row36647Orientation.signs 8 0x6594957474535342435132703120539732542154703293413120539742a643859354325421545342a498539785a6a986438593849864)) = box36647_14_gram46_run32 := by decide +kernel

private def box36647_14_gram46_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram46_run32.bind (run row36647Orientation.signs 8 0x6594957474535342435132703120539732542154703293413120539742a64385935432542154))).map Grid.toRows)
private def box36647_14_gram46_run40 : Option (Grid 11) := box36647_14_gram46_run40Rows.map Grid.ofRows
private theorem box36647_14_gram46_run40_eq : (box36647_14_gram46_run32.bind (run row36647Orientation.signs 8 0x6594957474535342435132703120539732542154703293413120539742a64385935432542154)) = box36647_14_gram46_run40 := by decide +kernel

private def box36647_14_gram46_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram46_run40.bind (run row36647Orientation.signs 8 0x65949574745353424351327031205397325421547032))).map Grid.toRows)
private def box36647_14_gram46_run48 : Option (Grid 11) := box36647_14_gram46_run48Rows.map Grid.ofRows
private theorem box36647_14_gram46_run48_eq : (box36647_14_gram46_run40.bind (run row36647Orientation.signs 8 0x65949574745353424351327031205397325421547032)) = box36647_14_gram46_run48 := by decide +kernel

private def box36647_14_gram46_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram46_run48.bind (run row36647Orientation.signs 3 0x659495747453))).map Grid.toRows)
private def box36647_14_gram46_run56 : Option (Grid 11) := box36647_14_gram46_run56Rows.map Grid.ofRows
private theorem box36647_14_gram46_run56_eq : (box36647_14_gram46_run48.bind (run row36647Orientation.signs 3 0x659495747453)) = box36647_14_gram46_run56 := by decide +kernel

private theorem box36647_14_gram46_run : box36647_14_gram45_left.bind (run row36647Orientation.signs 59 0x6594957474535342435132703120539732542154703293413120539742a643859354325421545342a498539785a6a98643859384986486545342539742a643859382a498539785a682a6a98698648654938285a682a69864865485a6865485a6856486549254915485a642a674952165869495646154) = box36647_14_gram46_run56 :=
  run_from_eq row36647Orientation.signs 8 51 0x6594957474535342435132703120539732542154703293413120539742a643859354325421545342a498539785a6a98643859384986486545342539742a643859382a498539785a682a6a98698648654938285a682a69864865485a6865485a6856486549254915485a642a674952165869495646154 box36647_14_gram46_run0_eq (run_from_eq row36647Orientation.signs 8 43 0x6594957474535342435132703120539732542154703293413120539742a643859354325421545342a498539785a6a98643859384986486545342539742a643859382a498539785a682a6a98698648654938285a682a69864865485a6865485a6856486549254 box36647_14_gram46_run8_eq (run_from_eq row36647Orientation.signs 8 35 0x6594957474535342435132703120539732542154703293413120539742a643859354325421545342a498539785a6a98643859384986486545342539742a643859382a498539785a682a6a98698648654938285a682a6 box36647_14_gram46_run16_eq (run_from_eq row36647Orientation.signs 8 27 0x6594957474535342435132703120539732542154703293413120539742a643859354325421545342a498539785a6a98643859384986486545342539742a643859382a4985397 box36647_14_gram46_run24_eq (run_from_eq row36647Orientation.signs 8 19 0x6594957474535342435132703120539732542154703293413120539742a643859354325421545342a498539785a6a986438593849864 box36647_14_gram46_run32_eq (run_from_eq row36647Orientation.signs 8 11 0x6594957474535342435132703120539732542154703293413120539742a64385935432542154 box36647_14_gram46_run40_eq (run_from_eq row36647Orientation.signs 8 3 0x65949574745353424351327031205397325421547032 box36647_14_gram46_run48_eq (box36647_14_gram46_run56_eq)))))))

def box36647_14_gram46 : Tree 11 := .close 59 0x6594957474535342435132703120539732542154703293413120539742a643859354325421545342a498539785a6a98643859384986486545342539742a643859382a498539785a682a6a98698648654938285a682a69864865485a6865485a6856486549254915485a642a674952165869495646154
private theorem box36647_14_gram46_checked : box36647_14_gram46.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram45_left = true :=
  Tree.checkToFrom_close_eq box36647_14_gram46_run (by decide +kernel)

private def box36647_14_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram45_right.bind (run row36647Orientation.signs 8 0x85a6865485a68654925485a64265956485648654))).map Grid.toRows)
private def box36647_14_gram47_run0 : Option (Grid 11) := box36647_14_gram47_run0Rows.map Grid.ofRows
private theorem box36647_14_gram47_run0_eq : (box36647_14_gram45_right.bind (run row36647Orientation.signs 8 0x85a6865485a68654925485a64265956485648654)) = box36647_14_gram47_run0 := by decide +kernel

private def box36647_14_gram47_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram47_run0.bind (run row36647Orientation.signs 2 0x85a68654))).map Grid.toRows)
private def box36647_14_gram47_run8 : Option (Grid 11) := box36647_14_gram47_run8Rows.map Grid.ofRows
private theorem box36647_14_gram47_run8_eq : (box36647_14_gram47_run0.bind (run row36647Orientation.signs 2 0x85a68654)) = box36647_14_gram47_run8 := by decide +kernel

private theorem box36647_14_gram47_run : box36647_14_gram45_right.bind (run row36647Orientation.signs 10 0x85a6865485a68654925485a64265956485648654) = box36647_14_gram47_run8 :=
  run_from_eq row36647Orientation.signs 8 2 0x85a6865485a68654925485a64265956485648654 box36647_14_gram47_run0_eq (box36647_14_gram47_run8_eq)

private def box36647_14_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram47_run8 0 0 5 6 (89710961707705) false).map Grid.toRows)
private def box36647_14_gram47_left : Option (Grid 11) := box36647_14_gram47_leftRows.map Grid.ofRows
private theorem box36647_14_gram47_left_eq : splitChild? row36647Orientation.signs box36647_14_gram47_run8 0 0 5 6 (89710961707705) false = box36647_14_gram47_left := by decide +kernel

private def box36647_14_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram47_run8 0 0 5 6 (89710961707705) true).map Grid.toRows)
private def box36647_14_gram47_right : Option (Grid 11) := box36647_14_gram47_rightRows.map Grid.ofRows
private theorem box36647_14_gram47_right_eq : splitChild? row36647Orientation.signs box36647_14_gram47_run8 0 0 5 6 (89710961707705) true = box36647_14_gram47_right := by decide +kernel

private def box36647_14_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram47_left.bind (run row36647Orientation.signs 8 0x43a8a398a3759375a7657694a384538495747654a792749243725342743232704385725470838792749280929041539785a692a6a984a964986486547254915493824051502185a682a67495a465a2654265216598649564856486546154))).map Grid.toRows)
private def box36647_14_gram48_run0 : Option (Grid 11) := box36647_14_gram48_run0Rows.map Grid.ofRows
private theorem box36647_14_gram48_run0_eq : (box36647_14_gram47_left.bind (run row36647Orientation.signs 8 0x43a8a398a3759375a7657694a384538495747654a792749243725342743232704385725470838792749280929041539785a692a6a984a964986486547254915493824051502185a682a67495a465a2654265216598649564856486546154)) = box36647_14_gram48_run0 := by decide +kernel

private def box36647_14_gram48_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram48_run0.bind (run row36647Orientation.signs 8 0x43a8a398a3759375a7657694a384538495747654a792749243725342743232704385725470838792749280929041539785a692a6a984a964986486547254915493824051502185a682a67495a465))).map Grid.toRows)
private def box36647_14_gram48_run8 : Option (Grid 11) := box36647_14_gram48_run8Rows.map Grid.ofRows
private theorem box36647_14_gram48_run8_eq : (box36647_14_gram48_run0.bind (run row36647Orientation.signs 8 0x43a8a398a3759375a7657694a384538495747654a792749243725342743232704385725470838792749280929041539785a692a6a984a964986486547254915493824051502185a682a67495a465)) = box36647_14_gram48_run8 := by decide +kernel

private def box36647_14_gram48_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram48_run8.bind (run row36647Orientation.signs 8 0x43a8a398a3759375a7657694a384538495747654a792749243725342743232704385725470838792749280929041539785a692a6a984a964986486547254))).map Grid.toRows)
private def box36647_14_gram48_run16 : Option (Grid 11) := box36647_14_gram48_run16Rows.map Grid.ofRows
private theorem box36647_14_gram48_run16_eq : (box36647_14_gram48_run8.bind (run row36647Orientation.signs 8 0x43a8a398a3759375a7657694a384538495747654a792749243725342743232704385725470838792749280929041539785a692a6a984a964986486547254)) = box36647_14_gram48_run16 := by decide +kernel

private def box36647_14_gram48_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram48_run16.bind (run row36647Orientation.signs 8 0x43a8a398a3759375a7657694a384538495747654a792749243725342743232704385725470838792749280929041))).map Grid.toRows)
private def box36647_14_gram48_run24 : Option (Grid 11) := box36647_14_gram48_run24Rows.map Grid.ofRows
private theorem box36647_14_gram48_run24_eq : (box36647_14_gram48_run16.bind (run row36647Orientation.signs 8 0x43a8a398a3759375a7657694a384538495747654a792749243725342743232704385725470838792749280929041)) = box36647_14_gram48_run24 := by decide +kernel

private def box36647_14_gram48_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram48_run24.bind (run row36647Orientation.signs 8 0x43a8a398a3759375a7657694a384538495747654a7927492437253427432))).map Grid.toRows)
private def box36647_14_gram48_run32 : Option (Grid 11) := box36647_14_gram48_run32Rows.map Grid.ofRows
private theorem box36647_14_gram48_run32_eq : (box36647_14_gram48_run24.bind (run row36647Orientation.signs 8 0x43a8a398a3759375a7657694a384538495747654a7927492437253427432)) = box36647_14_gram48_run32 := by decide +kernel

private def box36647_14_gram48_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram48_run32.bind (run row36647Orientation.signs 7 0x43a8a398a3759375a7657694a384))).map Grid.toRows)
private def box36647_14_gram48_run40 : Option (Grid 11) := box36647_14_gram48_run40Rows.map Grid.ofRows
private theorem box36647_14_gram48_run40_eq : (box36647_14_gram48_run32.bind (run row36647Orientation.signs 7 0x43a8a398a3759375a7657694a384)) = box36647_14_gram48_run40 := by decide +kernel

private theorem box36647_14_gram48_run : box36647_14_gram47_left.bind (run row36647Orientation.signs 47 0x43a8a398a3759375a7657694a384538495747654a792749243725342743232704385725470838792749280929041539785a692a6a984a964986486547254915493824051502185a682a67495a465a2654265216598649564856486546154) = box36647_14_gram48_run40 :=
  run_from_eq row36647Orientation.signs 8 39 0x43a8a398a3759375a7657694a384538495747654a792749243725342743232704385725470838792749280929041539785a692a6a984a964986486547254915493824051502185a682a67495a465a2654265216598649564856486546154 box36647_14_gram48_run0_eq (run_from_eq row36647Orientation.signs 8 31 0x43a8a398a3759375a7657694a384538495747654a792749243725342743232704385725470838792749280929041539785a692a6a984a964986486547254915493824051502185a682a67495a465 box36647_14_gram48_run8_eq (run_from_eq row36647Orientation.signs 8 23 0x43a8a398a3759375a7657694a384538495747654a792749243725342743232704385725470838792749280929041539785a692a6a984a964986486547254 box36647_14_gram48_run16_eq (run_from_eq row36647Orientation.signs 8 15 0x43a8a398a3759375a7657694a384538495747654a792749243725342743232704385725470838792749280929041 box36647_14_gram48_run24_eq (run_from_eq row36647Orientation.signs 8 7 0x43a8a398a3759375a7657694a384538495747654a7927492437253427432 box36647_14_gram48_run32_eq (box36647_14_gram48_run40_eq)))))

def box36647_14_gram48 : Tree 11 := .close 47 0x43a8a398a3759375a7657694a384538495747654a792749243725342743232704385725470838792749280929041539785a692a6a984a964986486547254915493824051502185a682a67495a465a2654265216598649564856486546154
private theorem box36647_14_gram48_checked : box36647_14_gram48.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram47_left = true :=
  Tree.checkToFrom_close_eq box36647_14_gram48_run (by decide +kernel)

private def box36647_14_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram47_right.bind (run row36647Orientation.signs 8 0x5341543131203210329853979276438593757694957453749864865476549354827374924372874253427432327082303120539785a682a64385865472543254708374929382539785a682a680659864875486547254749293826052506185a692a682a6a9849864865472546052502185a642a67495a465a26542652165956486546154))).map Grid.toRows)
private def box36647_14_gram49_run0 : Option (Grid 11) := box36647_14_gram49_run0Rows.map Grid.ofRows
private theorem box36647_14_gram49_run0_eq : (box36647_14_gram47_right.bind (run row36647Orientation.signs 8 0x5341543131203210329853979276438593757694957453749864865476549354827374924372874253427432327082303120539785a682a64385865472543254708374929382539785a682a680659864875486547254749293826052506185a692a682a6a9849864865472546052502185a642a67495a465a26542652165956486546154)) = box36647_14_gram49_run0 := by decide +kernel

private def box36647_14_gram49_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram49_run0.bind (run row36647Orientation.signs 8 0x5341543131203210329853979276438593757694957453749864865476549354827374924372874253427432327082303120539785a682a64385865472543254708374929382539785a682a680659864875486547254749293826052506185a692a682a6a9849864865472546052502185a642a6))).map Grid.toRows)
private def box36647_14_gram49_run8 : Option (Grid 11) := box36647_14_gram49_run8Rows.map Grid.ofRows
private theorem box36647_14_gram49_run8_eq : (box36647_14_gram49_run0.bind (run row36647Orientation.signs 8 0x5341543131203210329853979276438593757694957453749864865476549354827374924372874253427432327082303120539785a682a64385865472543254708374929382539785a682a680659864875486547254749293826052506185a692a682a6a9849864865472546052502185a642a6)) = box36647_14_gram49_run8 := by decide +kernel

private def box36647_14_gram49_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram49_run8.bind (run row36647Orientation.signs 8 0x5341543131203210329853979276438593757694957453749864865476549354827374924372874253427432327082303120539785a682a64385865472543254708374929382539785a682a680659864875486547254749293826052506185a692a682a6))).map Grid.toRows)
private def box36647_14_gram49_run16 : Option (Grid 11) := box36647_14_gram49_run16Rows.map Grid.ofRows
private theorem box36647_14_gram49_run16_eq : (box36647_14_gram49_run8.bind (run row36647Orientation.signs 8 0x5341543131203210329853979276438593757694957453749864865476549354827374924372874253427432327082303120539785a682a64385865472543254708374929382539785a682a680659864875486547254749293826052506185a692a682a6)) = box36647_14_gram49_run16 := by decide +kernel

private def box36647_14_gram49_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram49_run16.bind (run row36647Orientation.signs 8 0x5341543131203210329853979276438593757694957453749864865476549354827374924372874253427432327082303120539785a682a64385865472543254708374929382539785a682a68065986487548654))).map Grid.toRows)
private def box36647_14_gram49_run24 : Option (Grid 11) := box36647_14_gram49_run24Rows.map Grid.ofRows
private theorem box36647_14_gram49_run24_eq : (box36647_14_gram49_run16.bind (run row36647Orientation.signs 8 0x5341543131203210329853979276438593757694957453749864865476549354827374924372874253427432327082303120539785a682a64385865472543254708374929382539785a682a68065986487548654)) = box36647_14_gram49_run24 := by decide +kernel

private def box36647_14_gram49_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram49_run24.bind (run row36647Orientation.signs 8 0x5341543131203210329853979276438593757694957453749864865476549354827374924372874253427432327082303120539785a682a6438586547254325470837492))).map Grid.toRows)
private def box36647_14_gram49_run32 : Option (Grid 11) := box36647_14_gram49_run32Rows.map Grid.ofRows
private theorem box36647_14_gram49_run32_eq : (box36647_14_gram49_run24.bind (run row36647Orientation.signs 8 0x5341543131203210329853979276438593757694957453749864865476549354827374924372874253427432327082303120539785a682a6438586547254325470837492)) = box36647_14_gram49_run32 := by decide +kernel

private def box36647_14_gram49_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram49_run32.bind (run row36647Orientation.signs 8 0x53415431312032103298539792764385937576949574537498648654765493548273749243728742534274323270823031205397))).map Grid.toRows)
private def box36647_14_gram49_run40 : Option (Grid 11) := box36647_14_gram49_run40Rows.map Grid.ofRows
private theorem box36647_14_gram49_run40_eq : (box36647_14_gram49_run32.bind (run row36647Orientation.signs 8 0x53415431312032103298539792764385937576949574537498648654765493548273749243728742534274323270823031205397)) = box36647_14_gram49_run40 := by decide +kernel

private def box36647_14_gram49_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram49_run40.bind (run row36647Orientation.signs 8 0x534154313120321032985397927643859375769495745374986486547654935482737492))).map Grid.toRows)
private def box36647_14_gram49_run48 : Option (Grid 11) := box36647_14_gram49_run48Rows.map Grid.ofRows
private theorem box36647_14_gram49_run48_eq : (box36647_14_gram49_run40.bind (run row36647Orientation.signs 8 0x534154313120321032985397927643859375769495745374986486547654935482737492)) = box36647_14_gram49_run48 := by decide +kernel

private def box36647_14_gram49_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram49_run48.bind (run row36647Orientation.signs 8 0x5341543131203210329853979276438593757694))).map Grid.toRows)
private def box36647_14_gram49_run56 : Option (Grid 11) := box36647_14_gram49_run56Rows.map Grid.ofRows
private theorem box36647_14_gram49_run56_eq : (box36647_14_gram49_run48.bind (run row36647Orientation.signs 8 0x5341543131203210329853979276438593757694)) = box36647_14_gram49_run56 := by decide +kernel

private def box36647_14_gram49_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram49_run56.bind (run row36647Orientation.signs 2 0x53415431))).map Grid.toRows)
private def box36647_14_gram49_run64 : Option (Grid 11) := box36647_14_gram49_run64Rows.map Grid.ofRows
private theorem box36647_14_gram49_run64_eq : (box36647_14_gram49_run56.bind (run row36647Orientation.signs 2 0x53415431)) = box36647_14_gram49_run64 := by decide +kernel

private theorem box36647_14_gram49_run : box36647_14_gram47_right.bind (run row36647Orientation.signs 66 0x5341543131203210329853979276438593757694957453749864865476549354827374924372874253427432327082303120539785a682a64385865472543254708374929382539785a682a680659864875486547254749293826052506185a692a682a6a9849864865472546052502185a642a67495a465a26542652165956486546154) = box36647_14_gram49_run64 :=
  run_from_eq row36647Orientation.signs 8 58 0x5341543131203210329853979276438593757694957453749864865476549354827374924372874253427432327082303120539785a682a64385865472543254708374929382539785a682a680659864875486547254749293826052506185a692a682a6a9849864865472546052502185a642a67495a465a26542652165956486546154 box36647_14_gram49_run0_eq (run_from_eq row36647Orientation.signs 8 50 0x5341543131203210329853979276438593757694957453749864865476549354827374924372874253427432327082303120539785a682a64385865472543254708374929382539785a682a680659864875486547254749293826052506185a692a682a6a9849864865472546052502185a642a6 box36647_14_gram49_run8_eq (run_from_eq row36647Orientation.signs 8 42 0x5341543131203210329853979276438593757694957453749864865476549354827374924372874253427432327082303120539785a682a64385865472543254708374929382539785a682a680659864875486547254749293826052506185a692a682a6 box36647_14_gram49_run16_eq (run_from_eq row36647Orientation.signs 8 34 0x5341543131203210329853979276438593757694957453749864865476549354827374924372874253427432327082303120539785a682a64385865472543254708374929382539785a682a68065986487548654 box36647_14_gram49_run24_eq (run_from_eq row36647Orientation.signs 8 26 0x5341543131203210329853979276438593757694957453749864865476549354827374924372874253427432327082303120539785a682a6438586547254325470837492 box36647_14_gram49_run32_eq (run_from_eq row36647Orientation.signs 8 18 0x53415431312032103298539792764385937576949574537498648654765493548273749243728742534274323270823031205397 box36647_14_gram49_run40_eq (run_from_eq row36647Orientation.signs 8 10 0x534154313120321032985397927643859375769495745374986486547654935482737492 box36647_14_gram49_run48_eq (run_from_eq row36647Orientation.signs 8 2 0x5341543131203210329853979276438593757694 box36647_14_gram49_run56_eq (box36647_14_gram49_run64_eq))))))))

def box36647_14_gram49 : Tree 11 := .close 66 0x5341543131203210329853979276438593757694957453749864865476549354827374924372874253427432327082303120539785a682a64385865472543254708374929382539785a682a680659864875486547254749293826052506185a692a682a6a9849864865472546052502185a642a67495a465a26542652165956486546154
private theorem box36647_14_gram49_checked : box36647_14_gram49.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram47_right = true :=
  Tree.checkToFrom_close_eq box36647_14_gram49_run (by decide +kernel)

def box36647_14_gram47 : Tree 11 := .split 10 0x85a6865485a68654925485a64265956485648654 5 6 (89710961707705) box36647_14_gram48 box36647_14_gram49
private theorem box36647_14_gram47_checked : box36647_14_gram47.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram45_right = true :=
  Tree.checkToFrom_split_eq box36647_14_gram47_run box36647_14_gram47_left_eq box36647_14_gram47_right_eq box36647_14_gram48_checked box36647_14_gram49_checked

def box36647_14_gram45 : Tree 11 := .split 4 0x865485a6865485a6 4 6 (-188337404563329) box36647_14_gram46 box36647_14_gram47
private theorem box36647_14_gram45_checked : box36647_14_gram45.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram41_right = true :=
  Tree.checkToFrom_split_eq box36647_14_gram45_run box36647_14_gram45_left_eq box36647_14_gram45_right_eq box36647_14_gram46_checked box36647_14_gram47_checked

def box36647_14_gram41 : Tree 11 := .split 6 0x86a443a8a465a452a2654265 4 5 (15741129565987) box36647_14_gram42 box36647_14_gram45
private theorem box36647_14_gram41_checked : box36647_14_gram41.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram29_right = true :=
  Tree.checkToFrom_split_eq box36647_14_gram41_run box36647_14_gram41_left_eq box36647_14_gram41_right_eq box36647_14_gram42_checked box36647_14_gram45_checked

def box36647_14_gram29 : Tree 11 := .split 4 0x42a621a686946194 5 6 (77382656350752) box36647_14_gram30 box36647_14_gram41
theorem box36647_14_gram29_checked : box36647_14_gram29.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram28_left = true :=
  Tree.checkToFrom_split_eq box36647_14_gram29_run box36647_14_gram29_left_eq box36647_14_gram29_right_eq box36647_14_gram30_checked box36647_14_gram41_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
