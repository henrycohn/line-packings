module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box26.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box26.Bounds

/-! # Gram checks for row 12112 on coherence interval 26

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_26_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram121_left.bind (run row12112Orientation.signs 1 0xa285))).map Grid.toRows)
private def box12112_26_gram122_run0 : Option (Grid 12) := box12112_26_gram122_run0Rows.map Grid.ofRows
private theorem box12112_26_gram122_run0_eq : (box12112_26_gram121_left.bind (run row12112Orientation.signs 1 0xa285)) = box12112_26_gram122_run0 := by decide +kernel

private theorem box12112_26_gram122_run : box12112_26_gram121_left.bind (run row12112Orientation.signs 1 0xa285) = box12112_26_gram122_run0 :=
  box12112_26_gram122_run0_eq

private def box12112_26_gram122_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram122_run0 0 0 2 3 (40203911896087) false).map Grid.toRows)
private def box12112_26_gram122_left : Option (Grid 12) := box12112_26_gram122_leftRows.map Grid.ofRows
private theorem box12112_26_gram122_left_eq : splitChild? row12112Orientation.signs box12112_26_gram122_run0 0 0 2 3 (40203911896087) false = box12112_26_gram122_left := by decide +kernel

private def box12112_26_gram122_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram122_run0 0 0 2 3 (40203911896087) true).map Grid.toRows)
private def box12112_26_gram122_right : Option (Grid 12) := box12112_26_gram122_rightRows.map Grid.ofRows
private theorem box12112_26_gram122_right_eq : splitChild? row12112Orientation.signs box12112_26_gram122_run0 0 0 2 3 (40203911896087) true = box12112_26_gram122_right := by decide +kernel

private def box12112_26_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram122_left.bind (run row12112Orientation.signs 1 0x2130))).map Grid.toRows)
private def box12112_26_gram123_run0 : Option (Grid 12) := box12112_26_gram123_run0Rows.map Grid.ofRows
private theorem box12112_26_gram123_run0_eq : (box12112_26_gram122_left.bind (run row12112Orientation.signs 1 0x2130)) = box12112_26_gram123_run0 := by decide +kernel

private theorem box12112_26_gram123_run : box12112_26_gram122_left.bind (run row12112Orientation.signs 1 0x2130) = box12112_26_gram123_run0 :=
  box12112_26_gram123_run0_eq

private def box12112_26_gram123_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram123_run0 0 0 3 6 (-38851725637556) false).map Grid.toRows)
private def box12112_26_gram123_left : Option (Grid 12) := box12112_26_gram123_leftRows.map Grid.ofRows
private theorem box12112_26_gram123_left_eq : splitChild? row12112Orientation.signs box12112_26_gram123_run0 0 0 3 6 (-38851725637556) false = box12112_26_gram123_left := by decide +kernel

private def box12112_26_gram123_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram123_run0 0 0 3 6 (-38851725637556) true).map Grid.toRows)
private def box12112_26_gram123_right : Option (Grid 12) := box12112_26_gram123_rightRows.map Grid.ofRows
private theorem box12112_26_gram123_right_eq : splitChild? row12112Orientation.signs box12112_26_gram123_run0 0 0 3 6 (-38851725637556) true = box12112_26_gram123_right := by decide +kernel

private def box12112_26_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram123_left.bind (run row12112Orientation.signs 2 0x86737263))).map Grid.toRows)
private def box12112_26_gram124_run0 : Option (Grid 12) := box12112_26_gram124_run0Rows.map Grid.ofRows
private theorem box12112_26_gram124_run0_eq : (box12112_26_gram123_left.bind (run row12112Orientation.signs 2 0x86737263)) = box12112_26_gram124_run0 := by decide +kernel

private theorem box12112_26_gram124_run : box12112_26_gram123_left.bind (run row12112Orientation.signs 2 0x86737263) = box12112_26_gram124_run0 :=
  box12112_26_gram124_run0_eq

private def box12112_26_gram124_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram124_run0 0 0 2 8 (-150307357547890) false).map Grid.toRows)
private def box12112_26_gram124_left : Option (Grid 12) := box12112_26_gram124_leftRows.map Grid.ofRows
private theorem box12112_26_gram124_left_eq : splitChild? row12112Orientation.signs box12112_26_gram124_run0 0 0 2 8 (-150307357547890) false = box12112_26_gram124_left := by decide +kernel

private def box12112_26_gram124_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram124_run0 0 0 2 8 (-150307357547890) true).map Grid.toRows)
private def box12112_26_gram124_right : Option (Grid 12) := box12112_26_gram124_rightRows.map Grid.ofRows
private theorem box12112_26_gram124_right_eq : splitChild? row12112Orientation.signs box12112_26_gram124_run0 0 0 2 8 (-150307357547890) true = box12112_26_gram124_right := by decide +kernel

private def box12112_26_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram124_left.bind (run row12112Orientation.signs 8 0x72859172753271329286a28572838632))).map Grid.toRows)
private def box12112_26_gram125_run0 : Option (Grid 12) := box12112_26_gram125_run0Rows.map Grid.ofRows
private theorem box12112_26_gram125_run0_eq : (box12112_26_gram124_left.bind (run row12112Orientation.signs 8 0x72859172753271329286a28572838632)) = box12112_26_gram125_run0 := by decide +kernel

private theorem box12112_26_gram125_run : box12112_26_gram124_left.bind (run row12112Orientation.signs 8 0x72859172753271329286a28572838632) = box12112_26_gram125_run0 :=
  box12112_26_gram125_run0_eq

private def box12112_26_gram125_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram125_run0 0 0 2 3 (33943101999207) false).map Grid.toRows)
private def box12112_26_gram125_left : Option (Grid 12) := box12112_26_gram125_leftRows.map Grid.ofRows
private theorem box12112_26_gram125_left_eq : splitChild? row12112Orientation.signs box12112_26_gram125_run0 0 0 2 3 (33943101999207) false = box12112_26_gram125_left := by decide +kernel

private def box12112_26_gram125_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram125_run0 0 0 2 3 (33943101999207) true).map Grid.toRows)
private def box12112_26_gram125_right : Option (Grid 12) := box12112_26_gram125_rightRows.map Grid.ofRows
private theorem box12112_26_gram125_right_eq : splitChild? row12112Orientation.signs box12112_26_gram125_run0 0 0 2 3 (33943101999207) true = box12112_26_gram125_right := by decide +kernel

private def box12112_26_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram125_left.bind (run row12112Orientation.signs 15 0x95829271619792769176a194763271329176768372837132613280322130))).map Grid.toRows)
private def box12112_26_gram126_run0 : Option (Grid 12) := box12112_26_gram126_run0Rows.map Grid.ofRows
private theorem box12112_26_gram126_run0_eq : (box12112_26_gram125_left.bind (run row12112Orientation.signs 15 0x95829271619792769176a194763271329176768372837132613280322130)) = box12112_26_gram126_run0 := by decide +kernel

private theorem box12112_26_gram126_run : box12112_26_gram125_left.bind (run row12112Orientation.signs 15 0x95829271619792769176a194763271329176768372837132613280322130) = box12112_26_gram126_run0 :=
  box12112_26_gram126_run0_eq

private def box12112_26_gram126_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram126_run0 0 0 3 6 (-44747606435643) false).map Grid.toRows)
private def box12112_26_gram126_left : Option (Grid 12) := box12112_26_gram126_leftRows.map Grid.ofRows
private theorem box12112_26_gram126_left_eq : splitChild? row12112Orientation.signs box12112_26_gram126_run0 0 0 3 6 (-44747606435643) false = box12112_26_gram126_left := by decide +kernel

private def box12112_26_gram126_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram126_run0 0 0 3 6 (-44747606435643) true).map Grid.toRows)
private def box12112_26_gram126_right : Option (Grid 12) := box12112_26_gram126_rightRows.map Grid.ofRows
private theorem box12112_26_gram126_right_eq : splitChild? row12112Orientation.signs box12112_26_gram126_run0 0 0 3 6 (-44747606435643) true = box12112_26_gram126_right := by decide +kernel

private def box12112_26_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram126_left.bind (run row12112Orientation.signs 9 0x972172982197926392868693936586326532))).map Grid.toRows)
private def box12112_26_gram127_run0 : Option (Grid 12) := box12112_26_gram127_run0Rows.map Grid.ofRows
private theorem box12112_26_gram127_run0_eq : (box12112_26_gram126_left.bind (run row12112Orientation.signs 9 0x972172982197926392868693936586326532)) = box12112_26_gram127_run0 := by decide +kernel

private theorem box12112_26_gram127_run : box12112_26_gram126_left.bind (run row12112Orientation.signs 9 0x972172982197926392868693936586326532) = box12112_26_gram127_run0 :=
  box12112_26_gram127_run0_eq

def box12112_26_gram127 : Tree 12 := .close 9 0x972172982197926392868693936586326532
private theorem box12112_26_gram127_checked : box12112_26_gram127.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram126_left = true :=
  Tree.checkToFrom_close_eq box12112_26_gram127_run (by decide +kernel)

private def box12112_26_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram126_right.bind (run row12112Orientation.signs 32 0x74baa27442632163a2534372a34274326432a34142314031a721432174baa1946194a96442632163a2534372a142a63264327132a3414231a721432174ba619442632163a2534372713264814361a341a721432174ba6194426381632163a253b4327132648142814361a341a7214321849043986194426381632163a2539062648140814361a3416031432184904398619484634263816364814081436164318490648042104398619740818431903143616480431097838491408140314398917693658163958290628491439192716197928691769783b26381638632a3b76197b3769176936576838652653261326032))).map Grid.toRows)
private def box12112_26_gram128_run0 : Option (Grid 12) := box12112_26_gram128_run0Rows.map Grid.ofRows
private theorem box12112_26_gram128_run0_eq : (box12112_26_gram126_right.bind (run row12112Orientation.signs 32 0x74baa27442632163a2534372a34274326432a34142314031a721432174baa1946194a96442632163a2534372a142a63264327132a3414231a721432174ba619442632163a2534372713264814361a341a721432174ba6194426381632163a253b4327132648142814361a341a7214321849043986194426381632163a2539062648140814361a3416031432184904398619484634263816364814081436164318490648042104398619740818431903143616480431097838491408140314398917693658163958290628491439192716197928691769783b26381638632a3b76197b3769176936576838652653261326032)) = box12112_26_gram128_run0 := by decide +kernel

private def box12112_26_gram128_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram128_run0.bind (run row12112Orientation.signs 32 0x74baa27442632163a2534372a34274326432a34142314031a721432174baa1946194a96442632163a2534372a142a63264327132a3414231a721432174ba619442632163a2534372713264814361a341a721432174ba6194426381632163a253b4327132648142814361a341a7214321849043986194426381632163a2539062648140814361a341603143218490439861948463426381636481408143616431849064804210439861974081843190314361))).map Grid.toRows)
private def box12112_26_gram128_run32 : Option (Grid 12) := box12112_26_gram128_run32Rows.map Grid.ofRows
private theorem box12112_26_gram128_run32_eq : (box12112_26_gram128_run0.bind (run row12112Orientation.signs 32 0x74baa27442632163a2534372a34274326432a34142314031a721432174baa1946194a96442632163a2534372a142a63264327132a3414231a721432174ba619442632163a2534372713264814361a341a721432174ba6194426381632163a253b4327132648142814361a341a7214321849043986194426381632163a2539062648140814361a341603143218490439861948463426381636481408143616431849064804210439861974081843190314361)) = box12112_26_gram128_run32 := by decide +kernel

private def box12112_26_gram128_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram128_run32.bind (run row12112Orientation.signs 32 0x74baa27442632163a2534372a34274326432a34142314031a721432174baa1946194a96442632163a2534372a142a63264327132a3414231a721432174ba619442632163a2534372713264814361a341a721432174ba6194426381632163a253b4327132648142814361a341a72143218490))).map Grid.toRows)
private def box12112_26_gram128_run64 : Option (Grid 12) := box12112_26_gram128_run64Rows.map Grid.ofRows
private theorem box12112_26_gram128_run64_eq : (box12112_26_gram128_run32.bind (run row12112Orientation.signs 32 0x74baa27442632163a2534372a34274326432a34142314031a721432174baa1946194a96442632163a2534372a142a63264327132a3414231a721432174ba619442632163a2534372713264814361a341a721432174ba6194426381632163a253b4327132648142814361a341a72143218490)) = box12112_26_gram128_run64 := by decide +kernel

private def box12112_26_gram128_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram128_run64.bind (run row12112Orientation.signs 25 0x74baa27442632163a2534372a34274326432a34142314031a721432174baa1946194a96442632163a2534372a142a6326432))).map Grid.toRows)
private def box12112_26_gram128_run96 : Option (Grid 12) := box12112_26_gram128_run96Rows.map Grid.ofRows
private theorem box12112_26_gram128_run96_eq : (box12112_26_gram128_run64.bind (run row12112Orientation.signs 25 0x74baa27442632163a2534372a34274326432a34142314031a721432174baa1946194a96442632163a2534372a142a6326432)) = box12112_26_gram128_run96 := by decide +kernel

private theorem box12112_26_gram128_run : box12112_26_gram126_right.bind (run row12112Orientation.signs 121 0x74baa27442632163a2534372a34274326432a34142314031a721432174baa1946194a96442632163a2534372a142a63264327132a3414231a721432174ba619442632163a2534372713264814361a341a721432174ba6194426381632163a253b4327132648142814361a341a7214321849043986194426381632163a2539062648140814361a3416031432184904398619484634263816364814081436164318490648042104398619740818431903143616480431097838491408140314398917693658163958290628491439192716197928691769783b26381638632a3b76197b3769176936576838652653261326032) = box12112_26_gram128_run96 :=
  run_from_eq row12112Orientation.signs 32 89 0x74baa27442632163a2534372a34274326432a34142314031a721432174baa1946194a96442632163a2534372a142a63264327132a3414231a721432174ba619442632163a2534372713264814361a341a721432174ba6194426381632163a253b4327132648142814361a341a7214321849043986194426381632163a2539062648140814361a3416031432184904398619484634263816364814081436164318490648042104398619740818431903143616480431097838491408140314398917693658163958290628491439192716197928691769783b26381638632a3b76197b3769176936576838652653261326032 box12112_26_gram128_run0_eq (run_from_eq row12112Orientation.signs 32 57 0x74baa27442632163a2534372a34274326432a34142314031a721432174baa1946194a96442632163a2534372a142a63264327132a3414231a721432174ba619442632163a2534372713264814361a341a721432174ba6194426381632163a253b4327132648142814361a341a7214321849043986194426381632163a2539062648140814361a341603143218490439861948463426381636481408143616431849064804210439861974081843190314361 box12112_26_gram128_run32_eq (run_from_eq row12112Orientation.signs 32 25 0x74baa27442632163a2534372a34274326432a34142314031a721432174baa1946194a96442632163a2534372a142a63264327132a3414231a721432174ba619442632163a2534372713264814361a341a721432174ba6194426381632163a253b4327132648142814361a341a72143218490 box12112_26_gram128_run64_eq (box12112_26_gram128_run96_eq)))

private def box12112_26_gram128_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram128_run96 0 0 2 8 (-155653787140502) false).map Grid.toRows)
private def box12112_26_gram128_left : Option (Grid 12) := box12112_26_gram128_leftRows.map Grid.ofRows
private theorem box12112_26_gram128_left_eq : splitChild? row12112Orientation.signs box12112_26_gram128_run96 0 0 2 8 (-155653787140502) false = box12112_26_gram128_left := by decide +kernel

private def box12112_26_gram128_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram128_run96 0 0 2 8 (-155653787140502) true).map Grid.toRows)
private def box12112_26_gram128_right : Option (Grid 12) := box12112_26_gram128_rightRows.map Grid.ofRows
private theorem box12112_26_gram128_right_eq : splitChild? row12112Orientation.signs box12112_26_gram128_run96 0 0 2 8 (-155653787140502) true = box12112_26_gram128_right := by decide +kernel

private def box12112_26_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram128_left.bind (run row12112Orientation.signs 6 0x72a47283a253a372a742a342))).map Grid.toRows)
private def box12112_26_gram129_run0 : Option (Grid 12) := box12112_26_gram129_run0Rows.map Grid.ofRows
private theorem box12112_26_gram129_run0_eq : (box12112_26_gram128_left.bind (run row12112Orientation.signs 6 0x72a47283a253a372a742a342)) = box12112_26_gram129_run0 := by decide +kernel

private theorem box12112_26_gram129_run : box12112_26_gram128_left.bind (run row12112Orientation.signs 6 0x72a47283a253a372a742a342) = box12112_26_gram129_run0 :=
  box12112_26_gram129_run0_eq

def box12112_26_gram129 : Tree 12 := .close 6 0x72a47283a253a372a742a342
private theorem box12112_26_gram129_checked : box12112_26_gram129.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram128_left = true :=
  Tree.checkToFrom_close_eq box12112_26_gram129_run (by decide +kernel)

private def box12112_26_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram128_right.bind (run row12112Orientation.signs 18 0x61a4a1747483a163a653a64365825382a3724372a742a342a63286328432713243218490))).map Grid.toRows)
private def box12112_26_gram130_run0 : Option (Grid 12) := box12112_26_gram130_run0Rows.map Grid.ofRows
private theorem box12112_26_gram130_run0_eq : (box12112_26_gram128_right.bind (run row12112Orientation.signs 18 0x61a4a1747483a163a653a64365825382a3724372a742a342a63286328432713243218490)) = box12112_26_gram130_run0 := by decide +kernel

private theorem box12112_26_gram130_run : box12112_26_gram128_right.bind (run row12112Orientation.signs 18 0x61a4a1747483a163a653a64365825382a3724372a742a342a63286328432713243218490) = box12112_26_gram130_run0 :=
  box12112_26_gram130_run0_eq

def box12112_26_gram130 : Tree 12 := .close 18 0x61a4a1747483a163a653a64365825382a3724372a742a342a63286328432713243218490
private theorem box12112_26_gram130_checked : box12112_26_gram130.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram128_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram130_run (by decide +kernel)

def box12112_26_gram128 : Tree 12 := .split 121 0x74baa27442632163a2534372a34274326432a34142314031a721432174baa1946194a96442632163a2534372a142a63264327132a3414231a721432174ba619442632163a2534372713264814361a341a721432174ba6194426381632163a253b4327132648142814361a341a7214321849043986194426381632163a2539062648140814361a3416031432184904398619484634263816364814081436164318490648042104398619740818431903143616480431097838491408140314398917693658163958290628491439192716197928691769783b26381638632a3b76197b3769176936576838652653261326032 2 8 (-155653787140502) box12112_26_gram129 box12112_26_gram130
private theorem box12112_26_gram128_checked : box12112_26_gram128.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram126_right = true :=
  Tree.checkToFrom_split_eq box12112_26_gram128_run box12112_26_gram128_left_eq box12112_26_gram128_right_eq box12112_26_gram129_checked box12112_26_gram130_checked

def box12112_26_gram126 : Tree 12 := .split 15 0x95829271619792769176a194763271329176768372837132613280322130 3 6 (-44747606435643) box12112_26_gram127 box12112_26_gram128
private theorem box12112_26_gram126_checked : box12112_26_gram126.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram125_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram126_run box12112_26_gram126_left_eq box12112_26_gram126_right_eq box12112_26_gram127_checked box12112_26_gram128_checked

private def box12112_26_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram125_right.bind (run row12112Orientation.signs 5 0x82969263936292712130))).map Grid.toRows)
private def box12112_26_gram131_run0 : Option (Grid 12) := box12112_26_gram131_run0Rows.map Grid.ofRows
private theorem box12112_26_gram131_run0_eq : (box12112_26_gram125_right.bind (run row12112Orientation.signs 5 0x82969263936292712130)) = box12112_26_gram131_run0 := by decide +kernel

private theorem box12112_26_gram131_run : box12112_26_gram125_right.bind (run row12112Orientation.signs 5 0x82969263936292712130) = box12112_26_gram131_run0 :=
  box12112_26_gram131_run0_eq

def box12112_26_gram131 : Tree 12 := .close 5 0x82969263936292712130
private theorem box12112_26_gram131_checked : box12112_26_gram131.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram125_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram131_run (by decide +kernel)

def box12112_26_gram125 : Tree 12 := .split 8 0x72859172753271329286a28572838632 2 3 (33943101999207) box12112_26_gram126 box12112_26_gram131
private theorem box12112_26_gram125_checked : box12112_26_gram125.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram124_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram125_run box12112_26_gram125_left_eq box12112_26_gram125_right_eq box12112_26_gram126_checked box12112_26_gram131_checked

private def box12112_26_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram124_right.bind (run row12112Orientation.signs 7 0x9365958292716532928672838632))).map Grid.toRows)
private def box12112_26_gram132_run0 : Option (Grid 12) := box12112_26_gram132_run0Rows.map Grid.ofRows
private theorem box12112_26_gram132_run0_eq : (box12112_26_gram124_right.bind (run row12112Orientation.signs 7 0x9365958292716532928672838632)) = box12112_26_gram132_run0 := by decide +kernel

private theorem box12112_26_gram132_run : box12112_26_gram124_right.bind (run row12112Orientation.signs 7 0x9365958292716532928672838632) = box12112_26_gram132_run0 :=
  box12112_26_gram132_run0_eq

private def box12112_26_gram132_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram132_run0 0 0 2 3 (33943101999207) false).map Grid.toRows)
private def box12112_26_gram132_left : Option (Grid 12) := box12112_26_gram132_leftRows.map Grid.ofRows
private theorem box12112_26_gram132_left_eq : splitChild? row12112Orientation.signs box12112_26_gram132_run0 0 0 2 3 (33943101999207) false = box12112_26_gram132_left := by decide +kernel

private def box12112_26_gram132_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram132_run0 0 0 2 3 (33943101999207) true).map Grid.toRows)
private def box12112_26_gram132_right : Option (Grid 12) := box12112_26_gram132_rightRows.map Grid.ofRows
private theorem box12112_26_gram132_right_eq : splitChild? row12112Orientation.signs box12112_26_gram132_run0 0 0 2 3 (33943101999207) true = box12112_26_gram132_right := by decide +kernel

private def box12112_26_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram132_left.bind (run row12112Orientation.signs 8 0x98628632829692639362928392712130))).map Grid.toRows)
private def box12112_26_gram133_run0 : Option (Grid 12) := box12112_26_gram133_run0Rows.map Grid.ofRows
private theorem box12112_26_gram133_run0_eq : (box12112_26_gram132_left.bind (run row12112Orientation.signs 8 0x98628632829692639362928392712130)) = box12112_26_gram133_run0 := by decide +kernel

private theorem box12112_26_gram133_run : box12112_26_gram132_left.bind (run row12112Orientation.signs 8 0x98628632829692639362928392712130) = box12112_26_gram133_run0 :=
  box12112_26_gram133_run0_eq

def box12112_26_gram133 : Tree 12 := .close 8 0x98628632829692639362928392712130
private theorem box12112_26_gram133_checked : box12112_26_gram133.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram132_left = true :=
  Tree.checkToFrom_close_eq box12112_26_gram133_run (by decide +kernel)

private def box12112_26_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram132_right.bind (run row12112Orientation.signs 8 0x82969263936292719286863271322130))).map Grid.toRows)
private def box12112_26_gram134_run0 : Option (Grid 12) := box12112_26_gram134_run0Rows.map Grid.ofRows
private theorem box12112_26_gram134_run0_eq : (box12112_26_gram132_right.bind (run row12112Orientation.signs 8 0x82969263936292719286863271322130)) = box12112_26_gram134_run0 := by decide +kernel

private theorem box12112_26_gram134_run : box12112_26_gram132_right.bind (run row12112Orientation.signs 8 0x82969263936292719286863271322130) = box12112_26_gram134_run0 :=
  box12112_26_gram134_run0_eq

def box12112_26_gram134 : Tree 12 := .close 8 0x82969263936292719286863271322130
private theorem box12112_26_gram134_checked : box12112_26_gram134.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram132_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram134_run (by decide +kernel)

def box12112_26_gram132 : Tree 12 := .split 7 0x9365958292716532928672838632 2 3 (33943101999207) box12112_26_gram133 box12112_26_gram134
private theorem box12112_26_gram132_checked : box12112_26_gram132.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram124_right = true :=
  Tree.checkToFrom_split_eq box12112_26_gram132_run box12112_26_gram132_left_eq box12112_26_gram132_right_eq box12112_26_gram133_checked box12112_26_gram134_checked

def box12112_26_gram124 : Tree 12 := .split 2 0x86737263 2 8 (-150307357547890) box12112_26_gram125 box12112_26_gram132
private theorem box12112_26_gram124_checked : box12112_26_gram124.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram123_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram124_run box12112_26_gram124_left_eq box12112_26_gram124_right_eq box12112_26_gram125_checked box12112_26_gram132_checked

private def box12112_26_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram123_right.bind (run row12112Orientation.signs 3 0x865265326132))).map Grid.toRows)
private def box12112_26_gram135_run0 : Option (Grid 12) := box12112_26_gram135_run0Rows.map Grid.ofRows
private theorem box12112_26_gram135_run0_eq : (box12112_26_gram123_right.bind (run row12112Orientation.signs 3 0x865265326132)) = box12112_26_gram135_run0 := by decide +kernel

private theorem box12112_26_gram135_run : box12112_26_gram123_right.bind (run row12112Orientation.signs 3 0x865265326132) = box12112_26_gram135_run0 :=
  box12112_26_gram135_run0_eq

private def box12112_26_gram135_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram135_run0 0 0 2 8 (-150307357547890) false).map Grid.toRows)
private def box12112_26_gram135_left : Option (Grid 12) := box12112_26_gram135_leftRows.map Grid.ofRows
private theorem box12112_26_gram135_left_eq : splitChild? row12112Orientation.signs box12112_26_gram135_run0 0 0 2 8 (-150307357547890) false = box12112_26_gram135_left := by decide +kernel

private def box12112_26_gram135_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram135_run0 0 0 2 8 (-150307357547890) true).map Grid.toRows)
private def box12112_26_gram135_right : Option (Grid 12) := box12112_26_gram135_rightRows.map Grid.ofRows
private theorem box12112_26_gram135_right_eq : splitChild? row12112Orientation.signs box12112_26_gram135_run0 0 0 2 8 (-150307357547890) true = box12112_26_gram135_right := by decide +kernel

private def box12112_26_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram135_left.bind (run row12112Orientation.signs 1 0x7285))).map Grid.toRows)
private def box12112_26_gram136_run0 : Option (Grid 12) := box12112_26_gram136_run0Rows.map Grid.ofRows
private theorem box12112_26_gram136_run0_eq : (box12112_26_gram135_left.bind (run row12112Orientation.signs 1 0x7285)) = box12112_26_gram136_run0 := by decide +kernel

private theorem box12112_26_gram136_run : box12112_26_gram135_left.bind (run row12112Orientation.signs 1 0x7285) = box12112_26_gram136_run0 :=
  box12112_26_gram136_run0_eq

private def box12112_26_gram136_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram136_run0 0 0 2 3 (33943101999207) false).map Grid.toRows)
private def box12112_26_gram136_left : Option (Grid 12) := box12112_26_gram136_leftRows.map Grid.ofRows
private theorem box12112_26_gram136_left_eq : splitChild? row12112Orientation.signs box12112_26_gram136_run0 0 0 2 3 (33943101999207) false = box12112_26_gram136_left := by decide +kernel

private def box12112_26_gram136_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram136_run0 0 0 2 3 (33943101999207) true).map Grid.toRows)
private def box12112_26_gram136_right : Option (Grid 12) := box12112_26_gram136_rightRows.map Grid.ofRows
private theorem box12112_26_gram136_right_eq : splitChild? row12112Orientation.signs box12112_26_gram136_run0 0 0 2 3 (33943101999207) true = box12112_26_gram136_right := by decide +kernel

private def box12112_26_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram136_left.bind (run row12112Orientation.signs 7 0x7132b16572835163865265322130))).map Grid.toRows)
private def box12112_26_gram137_run0 : Option (Grid 12) := box12112_26_gram137_run0Rows.map Grid.ofRows
private theorem box12112_26_gram137_run0_eq : (box12112_26_gram136_left.bind (run row12112Orientation.signs 7 0x7132b16572835163865265322130)) = box12112_26_gram137_run0 := by decide +kernel

private theorem box12112_26_gram137_run : box12112_26_gram136_left.bind (run row12112Orientation.signs 7 0x7132b16572835163865265322130) = box12112_26_gram137_run0 :=
  box12112_26_gram137_run0_eq

private def box12112_26_gram137_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram137_run0 0 0 3 6 (-32955844839469) false).map Grid.toRows)
private def box12112_26_gram137_left : Option (Grid 12) := box12112_26_gram137_leftRows.map Grid.ofRows
private theorem box12112_26_gram137_left_eq : splitChild? row12112Orientation.signs box12112_26_gram137_run0 0 0 3 6 (-32955844839469) false = box12112_26_gram137_left := by decide +kernel

private def box12112_26_gram137_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram137_run0 0 0 3 6 (-32955844839469) true).map Grid.toRows)
private def box12112_26_gram137_right : Option (Grid 12) := box12112_26_gram137_rightRows.map Grid.ofRows
private theorem box12112_26_gram137_right_eq : splitChild? row12112Orientation.signs box12112_26_gram137_run0 0 0 3 6 (-32955844839469) true = box12112_26_gram137_right := by decide +kernel

private def box12112_26_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram137_left.bind (run row12112Orientation.signs 12 0x6197a1949172927192867683506286327632653261326032))).map Grid.toRows)
private def box12112_26_gram138_run0 : Option (Grid 12) := box12112_26_gram138_run0Rows.map Grid.ofRows
private theorem box12112_26_gram138_run0_eq : (box12112_26_gram137_left.bind (run row12112Orientation.signs 12 0x6197a1949172927192867683506286327632653261326032)) = box12112_26_gram138_run0 := by decide +kernel

private theorem box12112_26_gram138_run : box12112_26_gram137_left.bind (run row12112Orientation.signs 12 0x6197a1949172927192867683506286327632653261326032) = box12112_26_gram138_run0 :=
  box12112_26_gram138_run0_eq

private def box12112_26_gram138_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram138_run0 0 0 2 8 (-155653787140502) false).map Grid.toRows)
private def box12112_26_gram138_left : Option (Grid 12) := box12112_26_gram138_leftRows.map Grid.ofRows
private theorem box12112_26_gram138_left_eq : splitChild? row12112Orientation.signs box12112_26_gram138_run0 0 0 2 8 (-155653787140502) false = box12112_26_gram138_left := by decide +kernel

private def box12112_26_gram138_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram138_run0 0 0 2 8 (-155653787140502) true).map Grid.toRows)
private def box12112_26_gram138_right : Option (Grid 12) := box12112_26_gram138_rightRows.map Grid.ofRows
private theorem box12112_26_gram138_right_eq : splitChild? row12112Orientation.signs box12112_26_gram138_run0 0 0 2 8 (-155653787140502) true = box12112_26_gram138_right := by decide +kernel

private def box12112_26_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram138_left.bind (run row12112Orientation.signs 32 0xa372a742a34272a1a1b772a4b1a4a764a16442a34263a1632163a653a253a372a742a342a63274326432b13271324271a321432174ba43989365a1946194a964b26342632163a653a2539582a632b432643271329271a3414231a721432184904398a3b793656194426321639582b372a172713264814081927143616431a721849064804310421043986197936590659783b263816321639582b372917284914081927190716197936590659783b263816395829172653271327032849161979286b3769176a285936576837283816395825382508286328032))).map Grid.toRows)
private def box12112_26_gram139_run0 : Option (Grid 12) := box12112_26_gram139_run0Rows.map Grid.ofRows
private theorem box12112_26_gram139_run0_eq : (box12112_26_gram138_left.bind (run row12112Orientation.signs 32 0xa372a742a34272a1a1b772a4b1a4a764a16442a34263a1632163a653a253a372a742a342a63274326432b13271324271a321432174ba43989365a1946194a964b26342632163a653a2539582a632b432643271329271a3414231a721432184904398a3b793656194426321639582b372a172713264814081927143616431a721849064804310421043986197936590659783b263816321639582b372917284914081927190716197936590659783b263816395829172653271327032849161979286b3769176a285936576837283816395825382508286328032)) = box12112_26_gram139_run0 := by decide +kernel

private def box12112_26_gram139_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram139_run0.bind (run row12112Orientation.signs 32 0xa372a742a34272a1a1b772a4b1a4a764a16442a34263a1632163a653a253a372a742a342a63274326432b13271324271a321432174ba43989365a1946194a964b26342632163a653a2539582a632b432643271329271a3414231a721432184904398a3b793656194426321639582b372a172713264814081927143616431a721849064804310421043986197936590659783b263816321639582))).map Grid.toRows)
private def box12112_26_gram139_run32 : Option (Grid 12) := box12112_26_gram139_run32Rows.map Grid.ofRows
private theorem box12112_26_gram139_run32_eq : (box12112_26_gram139_run0.bind (run row12112Orientation.signs 32 0xa372a742a34272a1a1b772a4b1a4a764a16442a34263a1632163a653a253a372a742a342a63274326432b13271324271a321432174ba43989365a1946194a964b26342632163a653a2539582a632b432643271329271a3414231a721432184904398a3b793656194426321639582b372a172713264814081927143616431a721849064804310421043986197936590659783b263816321639582)) = box12112_26_gram139_run32 := by decide +kernel

private def box12112_26_gram139_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram139_run32.bind (run row12112Orientation.signs 32 0xa372a742a34272a1a1b772a4b1a4a764a16442a34263a1632163a653a253a372a742a342a63274326432b13271324271a321432174ba43989365a1946194a964b26342632163a653a2539582a632b432643271329271a3414231))).map Grid.toRows)
private def box12112_26_gram139_run64 : Option (Grid 12) := box12112_26_gram139_run64Rows.map Grid.ofRows
private theorem box12112_26_gram139_run64_eq : (box12112_26_gram139_run32.bind (run row12112Orientation.signs 32 0xa372a742a34272a1a1b772a4b1a4a764a16442a34263a1632163a653a253a372a742a342a63274326432b13271324271a321432174ba43989365a1946194a964b26342632163a653a2539582a632b432643271329271a3414231)) = box12112_26_gram139_run64 := by decide +kernel

private def box12112_26_gram139_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram139_run64.bind (run row12112Orientation.signs 13 0xa372a742a34272a1a1b772a4b1a4a764a16442a34263a1632163))).map Grid.toRows)
private def box12112_26_gram139_run96 : Option (Grid 12) := box12112_26_gram139_run96Rows.map Grid.ofRows
private theorem box12112_26_gram139_run96_eq : (box12112_26_gram139_run64.bind (run row12112Orientation.signs 13 0xa372a742a34272a1a1b772a4b1a4a764a16442a34263a1632163)) = box12112_26_gram139_run96 := by decide +kernel

private theorem box12112_26_gram139_run : box12112_26_gram138_left.bind (run row12112Orientation.signs 109 0xa372a742a34272a1a1b772a4b1a4a764a16442a34263a1632163a653a253a372a742a342a63274326432b13271324271a321432174ba43989365a1946194a964b26342632163a653a2539582a632b432643271329271a3414231a721432184904398a3b793656194426321639582b372a172713264814081927143616431a721849064804310421043986197936590659783b263816321639582b372917284914081927190716197936590659783b263816395829172653271327032849161979286b3769176a285936576837283816395825382508286328032) = box12112_26_gram139_run96 :=
  run_from_eq row12112Orientation.signs 32 77 0xa372a742a34272a1a1b772a4b1a4a764a16442a34263a1632163a653a253a372a742a342a63274326432b13271324271a321432174ba43989365a1946194a964b26342632163a653a2539582a632b432643271329271a3414231a721432184904398a3b793656194426321639582b372a172713264814081927143616431a721849064804310421043986197936590659783b263816321639582b372917284914081927190716197936590659783b263816395829172653271327032849161979286b3769176a285936576837283816395825382508286328032 box12112_26_gram139_run0_eq (run_from_eq row12112Orientation.signs 32 45 0xa372a742a34272a1a1b772a4b1a4a764a16442a34263a1632163a653a253a372a742a342a63274326432b13271324271a321432174ba43989365a1946194a964b26342632163a653a2539582a632b432643271329271a3414231a721432184904398a3b793656194426321639582b372a172713264814081927143616431a721849064804310421043986197936590659783b263816321639582 box12112_26_gram139_run32_eq (run_from_eq row12112Orientation.signs 32 13 0xa372a742a34272a1a1b772a4b1a4a764a16442a34263a1632163a653a253a372a742a342a63274326432b13271324271a321432174ba43989365a1946194a964b26342632163a653a2539582a632b432643271329271a3414231 box12112_26_gram139_run64_eq (box12112_26_gram139_run96_eq)))

def box12112_26_gram139 : Tree 12 := .close 109 0xa372a742a34272a1a1b772a4b1a4a764a16442a34263a1632163a653a253a372a742a342a63274326432b13271324271a321432174ba43989365a1946194a964b26342632163a653a2539582a632b432643271329271a3414231a721432184904398a3b793656194426321639582b372a172713264814081927143616431a721849064804310421043986197936590659783b263816321639582b372917284914081927190716197936590659783b263816395829172653271327032849161979286b3769176a285936576837283816395825382508286328032
private theorem box12112_26_gram139_checked : box12112_26_gram139.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram138_left = true :=
  Tree.checkToFrom_close_eq box12112_26_gram139_run (by decide +kernel)

private def box12112_26_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram138_right.bind (run row12112Orientation.signs 19 0x51baa1b8a8b5b1a5b563b16381635163b872b372b172b863b263b37676837283658253828632))).map Grid.toRows)
private def box12112_26_gram140_run0 : Option (Grid 12) := box12112_26_gram140_run0Rows.map Grid.ofRows
private theorem box12112_26_gram140_run0_eq : (box12112_26_gram138_right.bind (run row12112Orientation.signs 19 0x51baa1b8a8b5b1a5b563b16381635163b872b372b172b863b263b37676837283658253828632)) = box12112_26_gram140_run0 := by decide +kernel

private theorem box12112_26_gram140_run : box12112_26_gram138_right.bind (run row12112Orientation.signs 19 0x51baa1b8a8b5b1a5b563b16381635163b872b372b172b863b263b37676837283658253828632) = box12112_26_gram140_run0 :=
  box12112_26_gram140_run0_eq

def box12112_26_gram140 : Tree 12 := .close 19 0x51baa1b8a8b5b1a5b563b16381635163b872b372b172b863b263b37676837283658253828632
private theorem box12112_26_gram140_checked : box12112_26_gram140.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram138_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram140_run (by decide +kernel)

def box12112_26_gram138 : Tree 12 := .split 12 0x6197a1949172927192867683506286327632653261326032 2 8 (-155653787140502) box12112_26_gram139 box12112_26_gram140
private theorem box12112_26_gram138_checked : box12112_26_gram138.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram137_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram138_run box12112_26_gram138_left_eq box12112_26_gram138_right_eq box12112_26_gram139_checked box12112_26_gram140_checked

private def box12112_26_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram137_right.bind (run row12112Orientation.signs 20 0xb863b372b263b372b263b372b263b372b263b3729172b263b372b263b37681638652763265326132))).map Grid.toRows)
private def box12112_26_gram141_run0 : Option (Grid 12) := box12112_26_gram141_run0Rows.map Grid.ofRows
private theorem box12112_26_gram141_run0_eq : (box12112_26_gram137_right.bind (run row12112Orientation.signs 20 0xb863b372b263b372b263b372b263b372b263b3729172b263b372b263b37681638652763265326132)) = box12112_26_gram141_run0 := by decide +kernel

private theorem box12112_26_gram141_run : box12112_26_gram137_right.bind (run row12112Orientation.signs 20 0xb863b372b263b372b263b372b263b372b263b3729172b263b372b263b37681638652763265326132) = box12112_26_gram141_run0 :=
  box12112_26_gram141_run0_eq

private def box12112_26_gram141_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram141_run0 0 0 2 8 (-155653787140502) false).map Grid.toRows)
private def box12112_26_gram141_left : Option (Grid 12) := box12112_26_gram141_leftRows.map Grid.ofRows
private theorem box12112_26_gram141_left_eq : splitChild? row12112Orientation.signs box12112_26_gram141_run0 0 0 2 8 (-155653787140502) false = box12112_26_gram141_left := by decide +kernel

private def box12112_26_gram141_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram141_run0 0 0 2 8 (-155653787140502) true).map Grid.toRows)
private def box12112_26_gram141_right : Option (Grid 12) := box12112_26_gram141_rightRows.map Grid.ofRows
private theorem box12112_26_gram141_right_eq : splitChild? row12112Orientation.signs box12112_26_gram141_run0 0 0 2 8 (-155653787140502) true = box12112_26_gram141_right := by decide +kernel

private def box12112_26_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram141_left.bind (run row12112Orientation.signs 32 0x54bab563b4635463b372b43264814361849064804310421043986197936590659783b26381639582b372849140819271619793659783b26381639582b372849192719071903161979365b26381639582b3729172653271327032927161979286917676837283b2635382508286328032))).map Grid.toRows)
private def box12112_26_gram142_run0 : Option (Grid 12) := box12112_26_gram142_run0Rows.map Grid.ofRows
private theorem box12112_26_gram142_run0_eq : (box12112_26_gram141_left.bind (run row12112Orientation.signs 32 0x54bab563b4635463b372b43264814361849064804310421043986197936590659783b26381639582b372849140819271619793659783b26381639582b372849192719071903161979365b26381639582b3729172653271327032927161979286917676837283b2635382508286328032)) = box12112_26_gram142_run0 := by decide +kernel

private def box12112_26_gram142_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram142_run0.bind (run row12112Orientation.signs 24 0x54bab563b4635463b372b43264814361849064804310421043986197936590659783b26381639582b372849140819271))).map Grid.toRows)
private def box12112_26_gram142_run32 : Option (Grid 12) := box12112_26_gram142_run32Rows.map Grid.ofRows
private theorem box12112_26_gram142_run32_eq : (box12112_26_gram142_run0.bind (run row12112Orientation.signs 24 0x54bab563b4635463b372b43264814361849064804310421043986197936590659783b26381639582b372849140819271)) = box12112_26_gram142_run32 := by decide +kernel

private theorem box12112_26_gram142_run : box12112_26_gram141_left.bind (run row12112Orientation.signs 56 0x54bab563b4635463b372b43264814361849064804310421043986197936590659783b26381639582b372849140819271619793659783b26381639582b372849192719071903161979365b26381639582b3729172653271327032927161979286917676837283b2635382508286328032) = box12112_26_gram142_run32 :=
  run_from_eq row12112Orientation.signs 32 24 0x54bab563b4635463b372b43264814361849064804310421043986197936590659783b26381639582b372849140819271619793659783b26381639582b372849192719071903161979365b26381639582b3729172653271327032927161979286917676837283b2635382508286328032 box12112_26_gram142_run0_eq (box12112_26_gram142_run32_eq)

def box12112_26_gram142 : Tree 12 := .close 56 0x54bab563b4635463b372b43264814361849064804310421043986197936590659783b26381639582b372849140819271619793659783b26381639582b372849192719071903161979365b26381639582b3729172653271327032927161979286917676837283b2635382508286328032
private theorem box12112_26_gram142_checked : box12112_26_gram142.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram141_left = true :=
  Tree.checkToFrom_close_eq box12112_26_gram142_run (by decide +kernel)

private def box12112_26_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram141_right.bind (run row12112Orientation.signs 19 0x51baa1b8a8b5b1a5a194b563b1635163b872b372b1729172653292867283b263538286328132))).map Grid.toRows)
private def box12112_26_gram143_run0 : Option (Grid 12) := box12112_26_gram143_run0Rows.map Grid.ofRows
private theorem box12112_26_gram143_run0_eq : (box12112_26_gram141_right.bind (run row12112Orientation.signs 19 0x51baa1b8a8b5b1a5a194b563b1635163b872b372b1729172653292867283b263538286328132)) = box12112_26_gram143_run0 := by decide +kernel

private theorem box12112_26_gram143_run : box12112_26_gram141_right.bind (run row12112Orientation.signs 19 0x51baa1b8a8b5b1a5a194b563b1635163b872b372b1729172653292867283b263538286328132) = box12112_26_gram143_run0 :=
  box12112_26_gram143_run0_eq

def box12112_26_gram143 : Tree 12 := .close 19 0x51baa1b8a8b5b1a5a194b563b1635163b872b372b1729172653292867283b263538286328132
private theorem box12112_26_gram143_checked : box12112_26_gram143.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram141_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram143_run (by decide +kernel)

def box12112_26_gram141 : Tree 12 := .split 20 0xb863b372b263b372b263b372b263b372b263b3729172b263b372b263b37681638652763265326132 2 8 (-155653787140502) box12112_26_gram142 box12112_26_gram143
private theorem box12112_26_gram141_checked : box12112_26_gram141.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram137_right = true :=
  Tree.checkToFrom_split_eq box12112_26_gram141_run box12112_26_gram141_left_eq box12112_26_gram141_right_eq box12112_26_gram142_checked box12112_26_gram143_checked

def box12112_26_gram137 : Tree 12 := .split 7 0x7132b16572835163865265322130 3 6 (-32955844839469) box12112_26_gram138 box12112_26_gram141
private theorem box12112_26_gram137_checked : box12112_26_gram137.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram136_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram137_run box12112_26_gram137_left_eq box12112_26_gram137_right_eq box12112_26_gram138_checked box12112_26_gram141_checked

private def box12112_26_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram136_right.bind (run row12112Orientation.signs 21 0x619464818621619781967632849161978196917676837283918393628152863281326132513292712130))).map Grid.toRows)
private def box12112_26_gram144_run0 : Option (Grid 12) := box12112_26_gram144_run0Rows.map Grid.ofRows
private theorem box12112_26_gram144_run0_eq : (box12112_26_gram136_right.bind (run row12112Orientation.signs 21 0x619464818621619781967632849161978196917676837283918393628152863281326132513292712130)) = box12112_26_gram144_run0 := by decide +kernel

private theorem box12112_26_gram144_run : box12112_26_gram136_right.bind (run row12112Orientation.signs 21 0x619464818621619781967632849161978196917676837283918393628152863281326132513292712130) = box12112_26_gram144_run0 :=
  box12112_26_gram144_run0_eq

def box12112_26_gram144 : Tree 12 := .close 21 0x619464818621619781967632849161978196917676837283918393628152863281326132513292712130
private theorem box12112_26_gram144_checked : box12112_26_gram144.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram136_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram144_run (by decide +kernel)

def box12112_26_gram136 : Tree 12 := .split 1 0x7285 2 3 (33943101999207) box12112_26_gram137 box12112_26_gram144
private theorem box12112_26_gram136_checked : box12112_26_gram136.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram135_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram136_run box12112_26_gram136_left_eq box12112_26_gram136_right_eq box12112_26_gram137_checked box12112_26_gram144_checked

private def box12112_26_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram135_right.bind (run row12112Orientation.signs 26 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b26391729286b376b1657683816386327132728353828652))).map Grid.toRows)
private def box12112_26_gram145_run0 : Option (Grid 12) := box12112_26_gram145_run0Rows.map Grid.ofRows
private theorem box12112_26_gram145_run0_eq : (box12112_26_gram135_right.bind (run row12112Orientation.signs 26 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b26391729286b376b1657683816386327132728353828652)) = box12112_26_gram145_run0 := by decide +kernel

private theorem box12112_26_gram145_run : box12112_26_gram135_right.bind (run row12112Orientation.signs 26 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b26391729286b376b1657683816386327132728353828652) = box12112_26_gram145_run0 :=
  box12112_26_gram145_run0_eq

private def box12112_26_gram145_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram145_run0 0 0 2 3 (33943101999207) false).map Grid.toRows)
private def box12112_26_gram145_left : Option (Grid 12) := box12112_26_gram145_leftRows.map Grid.ofRows
private theorem box12112_26_gram145_left_eq : splitChild? row12112Orientation.signs box12112_26_gram145_run0 0 0 2 3 (33943101999207) false = box12112_26_gram145_left := by decide +kernel

private def box12112_26_gram145_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram145_run0 0 0 2 3 (33943101999207) true).map Grid.toRows)
private def box12112_26_gram145_right : Option (Grid 12) := box12112_26_gram145_rightRows.map Grid.ofRows
private theorem box12112_26_gram145_right_eq : splitChild? row12112Orientation.signs box12112_26_gram145_run0 0 0 2 3 (33943101999207) true = box12112_26_gram145_right := by decide +kernel

private def box12112_26_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram145_left.bind (run row12112Orientation.signs 29 0x51baa1b8a8b5b1a5a194a1829172b832b532b132a8b5b873b563b2635163b37265327132513292867283b2635382b372b8328632813261322130))).map Grid.toRows)
private def box12112_26_gram146_run0 : Option (Grid 12) := box12112_26_gram146_run0Rows.map Grid.ofRows
private theorem box12112_26_gram146_run0_eq : (box12112_26_gram145_left.bind (run row12112Orientation.signs 29 0x51baa1b8a8b5b1a5a194a1829172b832b532b132a8b5b873b563b2635163b37265327132513292867283b2635382b372b8328632813261322130)) = box12112_26_gram146_run0 := by decide +kernel

private theorem box12112_26_gram146_run : box12112_26_gram145_left.bind (run row12112Orientation.signs 29 0x51baa1b8a8b5b1a5a194a1829172b832b532b132a8b5b873b563b2635163b37265327132513292867283b2635382b372b8328632813261322130) = box12112_26_gram146_run0 :=
  box12112_26_gram146_run0_eq

def box12112_26_gram146 : Tree 12 := .close 29 0x51baa1b8a8b5b1a5a194a1829172b832b532b132a8b5b873b563b2635163b37265327132513292867283b2635382b372b8328632813261322130
private theorem box12112_26_gram146_checked : box12112_26_gram146.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram145_left = true :=
  Tree.checkToFrom_close_eq box12112_26_gram146_run (by decide +kernel)

private def box12112_26_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram145_right.bind (run row12112Orientation.signs 27 0xb231b1a5a194b563b263b3729172b532653251ba9286b1a5a19472839183b563b263538293628632b5326532b1328132513292712130))).map Grid.toRows)
private def box12112_26_gram147_run0 : Option (Grid 12) := box12112_26_gram147_run0Rows.map Grid.ofRows
private theorem box12112_26_gram147_run0_eq : (box12112_26_gram145_right.bind (run row12112Orientation.signs 27 0xb231b1a5a194b563b263b3729172b532653251ba9286b1a5a19472839183b563b263538293628632b5326532b1328132513292712130)) = box12112_26_gram147_run0 := by decide +kernel

private theorem box12112_26_gram147_run : box12112_26_gram145_right.bind (run row12112Orientation.signs 27 0xb231b1a5a194b563b263b3729172b532653251ba9286b1a5a19472839183b563b263538293628632b5326532b1328132513292712130) = box12112_26_gram147_run0 :=
  box12112_26_gram147_run0_eq

def box12112_26_gram147 : Tree 12 := .close 27 0xb231b1a5a194b563b263b3729172b532653251ba9286b1a5a19472839183b563b263538293628632b5326532b1328132513292712130
private theorem box12112_26_gram147_checked : box12112_26_gram147.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram145_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram147_run (by decide +kernel)

def box12112_26_gram145 : Tree 12 := .split 26 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b26391729286b376b1657683816386327132728353828652 2 3 (33943101999207) box12112_26_gram146 box12112_26_gram147
private theorem box12112_26_gram145_checked : box12112_26_gram145.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram135_right = true :=
  Tree.checkToFrom_split_eq box12112_26_gram145_run box12112_26_gram145_left_eq box12112_26_gram145_right_eq box12112_26_gram146_checked box12112_26_gram147_checked

def box12112_26_gram135 : Tree 12 := .split 3 0x865265326132 2 8 (-150307357547890) box12112_26_gram136 box12112_26_gram145
private theorem box12112_26_gram135_checked : box12112_26_gram135.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram123_right = true :=
  Tree.checkToFrom_split_eq box12112_26_gram135_run box12112_26_gram135_left_eq box12112_26_gram135_right_eq box12112_26_gram136_checked box12112_26_gram145_checked

def box12112_26_gram123 : Tree 12 := .split 1 0x2130 3 6 (-38851725637556) box12112_26_gram124 box12112_26_gram135
private theorem box12112_26_gram123_checked : box12112_26_gram123.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram122_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram123_run box12112_26_gram123_left_eq box12112_26_gram123_right_eq box12112_26_gram124_checked box12112_26_gram135_checked

private def box12112_26_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram122_right.bind (run row12112Orientation.signs 15 0x713292717285918393627532713292717521728372638632813251322130))).map Grid.toRows)
private def box12112_26_gram148_run0 : Option (Grid 12) := box12112_26_gram148_run0Rows.map Grid.ofRows
private theorem box12112_26_gram148_run0_eq : (box12112_26_gram122_right.bind (run row12112Orientation.signs 15 0x713292717285918393627532713292717521728372638632813251322130)) = box12112_26_gram148_run0 := by decide +kernel

private theorem box12112_26_gram148_run : box12112_26_gram122_right.bind (run row12112Orientation.signs 15 0x713292717285918393627532713292717521728372638632813251322130) = box12112_26_gram148_run0 :=
  box12112_26_gram148_run0_eq

private def box12112_26_gram148_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram148_run0 0 0 3 6 (-38851725637556) false).map Grid.toRows)
private def box12112_26_gram148_left : Option (Grid 12) := box12112_26_gram148_leftRows.map Grid.ofRows
private theorem box12112_26_gram148_left_eq : splitChild? row12112Orientation.signs box12112_26_gram148_run0 0 0 3 6 (-38851725637556) false = box12112_26_gram148_left := by decide +kernel

private def box12112_26_gram148_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram148_run0 0 0 3 6 (-38851725637556) true).map Grid.toRows)
private def box12112_26_gram148_right : Option (Grid 12) := box12112_26_gram148_rightRows.map Grid.ofRows
private theorem box12112_26_gram148_right_eq : splitChild? row12112Orientation.signs box12112_26_gram148_run0 0 0 3 6 (-38851725637556) true = box12112_26_gram148_right := by decide +kernel

private def box12112_26_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram148_left.bind (run row12112Orientation.signs 6 0x829692868673926393628632))).map Grid.toRows)
private def box12112_26_gram149_run0 : Option (Grid 12) := box12112_26_gram149_run0Rows.map Grid.ofRows
private theorem box12112_26_gram149_run0_eq : (box12112_26_gram148_left.bind (run row12112Orientation.signs 6 0x829692868673926393628632)) = box12112_26_gram149_run0 := by decide +kernel

private theorem box12112_26_gram149_run : box12112_26_gram148_left.bind (run row12112Orientation.signs 6 0x829692868673926393628632) = box12112_26_gram149_run0 :=
  box12112_26_gram149_run0_eq

def box12112_26_gram149 : Tree 12 := .close 6 0x829692868673926393628632
private theorem box12112_26_gram149_checked : box12112_26_gram149.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram148_left = true :=
  Tree.checkToFrom_close_eq box12112_26_gram149_run (by decide +kernel)

private def box12112_26_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram148_right.bind (run row12112Orientation.signs 10 0x9362906292718193918393629286867361326032))).map Grid.toRows)
private def box12112_26_gram150_run0 : Option (Grid 12) := box12112_26_gram150_run0Rows.map Grid.ofRows
private theorem box12112_26_gram150_run0_eq : (box12112_26_gram148_right.bind (run row12112Orientation.signs 10 0x9362906292718193918393629286867361326032)) = box12112_26_gram150_run0 := by decide +kernel

private theorem box12112_26_gram150_run : box12112_26_gram148_right.bind (run row12112Orientation.signs 10 0x9362906292718193918393629286867361326032) = box12112_26_gram150_run0 :=
  box12112_26_gram150_run0_eq

private def box12112_26_gram150_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram150_run0 0 0 2 8 (-150307357547890) false).map Grid.toRows)
private def box12112_26_gram150_left : Option (Grid 12) := box12112_26_gram150_leftRows.map Grid.ofRows
private theorem box12112_26_gram150_left_eq : splitChild? row12112Orientation.signs box12112_26_gram150_run0 0 0 2 8 (-150307357547890) false = box12112_26_gram150_left := by decide +kernel

private def box12112_26_gram150_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram150_run0 0 0 2 8 (-150307357547890) true).map Grid.toRows)
private def box12112_26_gram150_right : Option (Grid 12) := box12112_26_gram150_rightRows.map Grid.ofRows
private theorem box12112_26_gram150_right_eq : splitChild? row12112Orientation.signs box12112_26_gram150_run0 0 0 2 8 (-150307357547890) true = box12112_26_gram150_right := by decide +kernel

private def box12112_26_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram150_left.bind (run row12112Orientation.signs 3 0x719676838632))).map Grid.toRows)
private def box12112_26_gram151_run0 : Option (Grid 12) := box12112_26_gram151_run0Rows.map Grid.ofRows
private theorem box12112_26_gram151_run0_eq : (box12112_26_gram150_left.bind (run row12112Orientation.signs 3 0x719676838632)) = box12112_26_gram151_run0 := by decide +kernel

private theorem box12112_26_gram151_run : box12112_26_gram150_left.bind (run row12112Orientation.signs 3 0x719676838632) = box12112_26_gram151_run0 :=
  box12112_26_gram151_run0_eq

def box12112_26_gram151 : Tree 12 := .close 3 0x719676838632
private theorem box12112_26_gram151_checked : box12112_26_gram151.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram150_left = true :=
  Tree.checkToFrom_close_eq box12112_26_gram151_run (by decide +kernel)

private def box12112_26_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram150_right.bind (run row12112Orientation.signs 32 0x986292718641869084906480619781969286908697837683918371838692936284914081927190714031619881969286728581939183869293627532713270328491439192719286728591838132))).map Grid.toRows)
private def box12112_26_gram152_run0 : Option (Grid 12) := box12112_26_gram152_run0Rows.map Grid.ofRows
private theorem box12112_26_gram152_run0_eq : (box12112_26_gram150_right.bind (run row12112Orientation.signs 32 0x986292718641869084906480619781969286908697837683918371838692936284914081927190714031619881969286728581939183869293627532713270328491439192719286728591838132)) = box12112_26_gram152_run0 := by decide +kernel

private def box12112_26_gram152_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram152_run0.bind (run row12112Orientation.signs 7 0x9862927186418690849064806197))).map Grid.toRows)
private def box12112_26_gram152_run32 : Option (Grid 12) := box12112_26_gram152_run32Rows.map Grid.ofRows
private theorem box12112_26_gram152_run32_eq : (box12112_26_gram152_run0.bind (run row12112Orientation.signs 7 0x9862927186418690849064806197)) = box12112_26_gram152_run32 := by decide +kernel

private theorem box12112_26_gram152_run : box12112_26_gram150_right.bind (run row12112Orientation.signs 39 0x986292718641869084906480619781969286908697837683918371838692936284914081927190714031619881969286728581939183869293627532713270328491439192719286728591838132) = box12112_26_gram152_run32 :=
  run_from_eq row12112Orientation.signs 32 7 0x986292718641869084906480619781969286908697837683918371838692936284914081927190714031619881969286728581939183869293627532713270328491439192719286728591838132 box12112_26_gram152_run0_eq (box12112_26_gram152_run32_eq)

def box12112_26_gram152 : Tree 12 := .close 39 0x986292718641869084906480619781969286908697837683918371838692936284914081927190714031619881969286728581939183869293627532713270328491439192719286728591838132
private theorem box12112_26_gram152_checked : box12112_26_gram152.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram150_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram152_run (by decide +kernel)

def box12112_26_gram150 : Tree 12 := .split 10 0x9362906292718193918393629286867361326032 2 8 (-150307357547890) box12112_26_gram151 box12112_26_gram152
private theorem box12112_26_gram150_checked : box12112_26_gram150.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram148_right = true :=
  Tree.checkToFrom_split_eq box12112_26_gram150_run box12112_26_gram150_left_eq box12112_26_gram150_right_eq box12112_26_gram151_checked box12112_26_gram152_checked

def box12112_26_gram148 : Tree 12 := .split 15 0x713292717285918393627532713292717521728372638632813251322130 3 6 (-38851725637556) box12112_26_gram149 box12112_26_gram150
private theorem box12112_26_gram148_checked : box12112_26_gram148.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram122_right = true :=
  Tree.checkToFrom_split_eq box12112_26_gram148_run box12112_26_gram148_left_eq box12112_26_gram148_right_eq box12112_26_gram149_checked box12112_26_gram150_checked

def box12112_26_gram122 : Tree 12 := .split 1 0xa285 2 3 (40203911896087) box12112_26_gram123 box12112_26_gram148
theorem box12112_26_gram122_checked : box12112_26_gram122.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram121_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram122_run box12112_26_gram122_left_eq box12112_26_gram122_right_eq box12112_26_gram123_checked box12112_26_gram148_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
