module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30502Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30502Box13.Bounds

/-! # Gram checks for row 30502 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30502_13_gram62_run : box30502_13_gram61_left.bind (run row30502Orientation.signs 0 0x0) = box30502_13_gram61_left :=
  run_from_zero row30502Orientation.signs 0 box30502_13_gram61_left

private def box30502_13_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_13_gram61_left 0 0 0 5 (189860125100616) false).map Grid.toRows)
private def box30502_13_gram62_left : Option (Grid 12) := box30502_13_gram62_leftRows.map Grid.ofRows
private theorem box30502_13_gram62_left_eq : splitChild? row30502Orientation.signs box30502_13_gram61_left 0 0 0 5 (189860125100616) false = box30502_13_gram62_left := by decide +kernel

private def box30502_13_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_13_gram61_left 0 0 0 5 (189860125100616) true).map Grid.toRows)
private def box30502_13_gram62_right : Option (Grid 12) := box30502_13_gram62_rightRows.map Grid.ofRows
private theorem box30502_13_gram62_right_eq : splitChild? row30502Orientation.signs box30502_13_gram61_left 0 0 0 5 (189860125100616) true = box30502_13_gram62_right := by decide +kernel

private def box30502_13_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_13_gram62_left.bind (run row30502Orientation.signs 32 0x4395b295b932b0515431b680b1604230b3204395b0515431b621b6804395b982b182b082b0515431431081b2b182816031208093986361529052405121606320a5975497a29797539253605221505320))).map Grid.toRows)
private def box30502_13_gram63_run0 : Option (Grid 12) := box30502_13_gram63_run0Rows.map Grid.ofRows
private theorem box30502_13_gram63_run0_eq : (box30502_13_gram62_left.bind (run row30502Orientation.signs 32 0x4395b295b932b0515431b680b1604230b3204395b0515431b621b6804395b982b182b082b0515431431081b2b182816031208093986361529052405121606320a5975497a29797539253605221505320)) = box30502_13_gram63_run0 := by decide +kernel

private def box30502_13_gram63_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_13_gram63_run0.bind (run row30502Orientation.signs 8 0x4395b295b932b0515431b680b1604230))).map Grid.toRows)
private def box30502_13_gram63_run32 : Option (Grid 12) := box30502_13_gram63_run32Rows.map Grid.ofRows
private theorem box30502_13_gram63_run32_eq : (box30502_13_gram63_run0.bind (run row30502Orientation.signs 8 0x4395b295b932b0515431b680b1604230)) = box30502_13_gram63_run32 := by decide +kernel

private theorem box30502_13_gram63_run : box30502_13_gram62_left.bind (run row30502Orientation.signs 40 0x4395b295b932b0515431b680b1604230b3204395b0515431b621b6804395b982b182b082b0515431431081b2b182816031208093986361529052405121606320a5975497a29797539253605221505320) = box30502_13_gram63_run32 :=
  run_from_eq row30502Orientation.signs 32 8 0x4395b295b932b0515431b680b1604230b3204395b0515431b621b6804395b982b182b082b0515431431081b2b182816031208093986361529052405121606320a5975497a29797539253605221505320 box30502_13_gram63_run0_eq (box30502_13_gram63_run32_eq)

private def box30502_13_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_13_gram63_run32 0 0 2 3 (124573654434888) false).map Grid.toRows)
private def box30502_13_gram63_left : Option (Grid 12) := box30502_13_gram63_leftRows.map Grid.ofRows
private theorem box30502_13_gram63_left_eq : splitChild? row30502Orientation.signs box30502_13_gram63_run32 0 0 2 3 (124573654434888) false = box30502_13_gram63_left := by decide +kernel

private def box30502_13_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_13_gram63_run32 0 0 2 3 (124573654434888) true).map Grid.toRows)
private def box30502_13_gram63_right : Option (Grid 12) := box30502_13_gram63_rightRows.map Grid.ofRows
private theorem box30502_13_gram63_right_eq : splitChild? row30502Orientation.signs box30502_13_gram63_run32 0 0 2 3 (124573654434888) true = box30502_13_gram63_right := by decide +kernel

private def box30502_13_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_13_gram63_left.bind (run row30502Orientation.signs 32 0x74bab795b495b295b982b082b932b051b680b160b320b295b982b082b932b051b680b160b3204395b295b982b082b932b0515431b621b680b160b3204395b295b982b082b932b0515431b621b680b160b3204395b295b982b082b932b0515431b621b680b160b320b2958093b982b0829072b295907580939863975392539072b93275327032b320632053203120))).map Grid.toRows)
private def box30502_13_gram64_run0 : Option (Grid 12) := box30502_13_gram64_run0Rows.map Grid.ofRows
private theorem box30502_13_gram64_run0_eq : (box30502_13_gram63_left.bind (run row30502Orientation.signs 32 0x74bab795b495b295b982b082b932b051b680b160b320b295b982b082b932b051b680b160b3204395b295b982b082b932b0515431b621b680b160b3204395b295b982b082b932b0515431b621b680b160b3204395b295b982b082b932b0515431b621b680b160b320b2958093b982b0829072b295907580939863975392539072b93275327032b320632053203120)) = box30502_13_gram64_run0 := by decide +kernel

private def box30502_13_gram64_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_13_gram64_run0.bind (run row30502Orientation.signs 32 0x74bab795b495b295b982b082b932b051b680b160b320b295b982b082b932b051b680b160b3204395b295b982b082b932b0515431b621b680b160b3204395b295b982b082b932b0515431b621b680))).map Grid.toRows)
private def box30502_13_gram64_run32 : Option (Grid 12) := box30502_13_gram64_run32Rows.map Grid.ofRows
private theorem box30502_13_gram64_run32_eq : (box30502_13_gram64_run0.bind (run row30502Orientation.signs 32 0x74bab795b495b295b982b082b932b051b680b160b320b295b982b082b932b051b680b160b3204395b295b982b082b932b0515431b621b680b160b3204395b295b982b082b932b0515431b621b680)) = box30502_13_gram64_run32 := by decide +kernel

private def box30502_13_gram64_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_13_gram64_run32.bind (run row30502Orientation.signs 7 0x74bab795b495b295b982b082b932))).map Grid.toRows)
private def box30502_13_gram64_run64 : Option (Grid 12) := box30502_13_gram64_run64Rows.map Grid.ofRows
private theorem box30502_13_gram64_run64_eq : (box30502_13_gram64_run32.bind (run row30502Orientation.signs 7 0x74bab795b495b295b982b082b932)) = box30502_13_gram64_run64 := by decide +kernel

private theorem box30502_13_gram64_run : box30502_13_gram63_left.bind (run row30502Orientation.signs 71 0x74bab795b495b295b982b082b932b051b680b160b320b295b982b082b932b051b680b160b3204395b295b982b082b932b0515431b621b680b160b3204395b295b982b082b932b0515431b621b680b160b3204395b295b982b082b932b0515431b621b680b160b320b2958093b982b0829072b295907580939863975392539072b93275327032b320632053203120) = box30502_13_gram64_run64 :=
  run_from_eq row30502Orientation.signs 32 39 0x74bab795b495b295b982b082b932b051b680b160b320b295b982b082b932b051b680b160b3204395b295b982b082b932b0515431b621b680b160b3204395b295b982b082b932b0515431b621b680b160b3204395b295b982b082b932b0515431b621b680b160b320b2958093b982b0829072b295907580939863975392539072b93275327032b320632053203120 box30502_13_gram64_run0_eq (run_from_eq row30502Orientation.signs 32 7 0x74bab795b495b295b982b082b932b051b680b160b320b295b982b082b932b051b680b160b3204395b295b982b082b932b0515431b621b680b160b3204395b295b982b082b932b0515431b621b680 box30502_13_gram64_run32_eq (box30502_13_gram64_run64_eq))

private def box30502_13_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_13_gram64_run64 0 0 0 5 (180310194733137) false).map Grid.toRows)
private def box30502_13_gram64_left : Option (Grid 12) := box30502_13_gram64_leftRows.map Grid.ofRows
private theorem box30502_13_gram64_left_eq : splitChild? row30502Orientation.signs box30502_13_gram64_run64 0 0 0 5 (180310194733137) false = box30502_13_gram64_left := by decide +kernel

private def box30502_13_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_13_gram64_run64 0 0 0 5 (180310194733137) true).map Grid.toRows)
private def box30502_13_gram64_right : Option (Grid 12) := box30502_13_gram64_rightRows.map Grid.ofRows
private theorem box30502_13_gram64_right_eq : splitChild? row30502Orientation.signs box30502_13_gram64_run64 0 0 0 5 (180310194733137) true = box30502_13_gram64_right := by decide +kernel

private def box30502_13_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_13_gram64_left.bind (run row30502Orientation.signs 32 0x974174ba71b9b7a9b9a79186b795a9749174745381b2b492b982b162b932543182b0b6806150b3207120312074ba9186b79543954375b265809397539253425390526052b0514231b621215075205320))).map Grid.toRows)
private def box30502_13_gram65_run0 : Option (Grid 12) := box30502_13_gram65_run0Rows.map Grid.ofRows
private theorem box30502_13_gram65_run0_eq : (box30502_13_gram64_left.bind (run row30502Orientation.signs 32 0x974174ba71b9b7a9b9a79186b795a9749174745381b2b492b982b162b932543182b0b6806150b3207120312074ba9186b79543954375b265809397539253425390526052b0514231b621215075205320)) = box30502_13_gram65_run0 := by decide +kernel

private def box30502_13_gram65_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_13_gram65_run0.bind (run row30502Orientation.signs 8 0x974174ba71b9b7a9b9a79186b795a974))).map Grid.toRows)
private def box30502_13_gram65_run32 : Option (Grid 12) := box30502_13_gram65_run32Rows.map Grid.ofRows
private theorem box30502_13_gram65_run32_eq : (box30502_13_gram65_run0.bind (run row30502Orientation.signs 8 0x974174ba71b9b7a9b9a79186b795a974)) = box30502_13_gram65_run32 := by decide +kernel

private theorem box30502_13_gram65_run : box30502_13_gram64_left.bind (run row30502Orientation.signs 40 0x974174ba71b9b7a9b9a79186b795a9749174745381b2b492b982b162b932543182b0b6806150b3207120312074ba9186b79543954375b265809397539253425390526052b0514231b621215075205320) = box30502_13_gram65_run32 :=
  run_from_eq row30502Orientation.signs 32 8 0x974174ba71b9b7a9b9a79186b795a9749174745381b2b492b982b162b932543182b0b6806150b3207120312074ba9186b79543954375b265809397539253425390526052b0514231b621215075205320 box30502_13_gram65_run0_eq (box30502_13_gram65_run32_eq)

def box30502_13_gram65 : Tree 12 := .close 40 0x974174ba71b9b7a9b9a79186b795a9749174745381b2b492b982b162b932543182b0b6806150b3207120312074ba9186b79543954375b265809397539253425390526052b0514231b621215075205320
private theorem box30502_13_gram65_checked : box30502_13_gram65.checkToFrom row30502Orientation.signs (fun _ => false) box30502_13_gram64_left = true :=
  Tree.checkToFrom_close_eq box30502_13_gram65_run (by decide +kernel)

private def box30502_13_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_13_gram64_right.bind (run row30502Orientation.signs 32 0x63b8b398b9a7b386a95498635431b621b16031602160b72063203120a5b963b8a597b98643954375b265b065a974975374536052b932b0515431b621b680b160b650615021507520b3205320))).map Grid.toRows)
private def box30502_13_gram66_run0 : Option (Grid 12) := box30502_13_gram66_run0Rows.map Grid.ofRows
private theorem box30502_13_gram66_run0_eq : (box30502_13_gram64_right.bind (run row30502Orientation.signs 32 0x63b8b398b9a7b386a95498635431b621b16031602160b72063203120a5b963b8a597b98643954375b265b065a974975374536052b932b0515431b621b680b160b650615021507520b3205320)) = box30502_13_gram66_run0 := by decide +kernel

private def box30502_13_gram66_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_13_gram66_run0.bind (run row30502Orientation.signs 6 0x63b8b398b9a7b386a9549863))).map Grid.toRows)
private def box30502_13_gram66_run32 : Option (Grid 12) := box30502_13_gram66_run32Rows.map Grid.ofRows
private theorem box30502_13_gram66_run32_eq : (box30502_13_gram66_run0.bind (run row30502Orientation.signs 6 0x63b8b398b9a7b386a9549863)) = box30502_13_gram66_run32 := by decide +kernel

private theorem box30502_13_gram66_run : box30502_13_gram64_right.bind (run row30502Orientation.signs 38 0x63b8b398b9a7b386a95498635431b621b16031602160b72063203120a5b963b8a597b98643954375b265b065a974975374536052b932b0515431b621b680b160b650615021507520b3205320) = box30502_13_gram66_run32 :=
  run_from_eq row30502Orientation.signs 32 6 0x63b8b398b9a7b386a95498635431b621b16031602160b72063203120a5b963b8a597b98643954375b265b065a974975374536052b932b0515431b621b680b160b650615021507520b3205320 box30502_13_gram66_run0_eq (box30502_13_gram66_run32_eq)

def box30502_13_gram66 : Tree 12 := .close 38 0x63b8b398b9a7b386a95498635431b621b16031602160b72063203120a5b963b8a597b98643954375b265b065a974975374536052b932b0515431b621b680b160b650615021507520b3205320
private theorem box30502_13_gram66_checked : box30502_13_gram66.checkToFrom row30502Orientation.signs (fun _ => false) box30502_13_gram64_right = true :=
  Tree.checkToFrom_close_eq box30502_13_gram66_run (by decide +kernel)

def box30502_13_gram64 : Tree 12 := .split 71 0x74bab795b495b295b982b082b932b051b680b160b320b295b982b082b932b051b680b160b3204395b295b982b082b932b0515431b621b680b160b3204395b295b982b082b932b0515431b621b680b160b3204395b295b982b082b932b0515431b621b680b160b320b2958093b982b0829072b295907580939863975392539072b93275327032b320632053203120 0 5 (180310194733137) box30502_13_gram65 box30502_13_gram66
private theorem box30502_13_gram64_checked : box30502_13_gram64.checkToFrom row30502Orientation.signs (fun _ => false) box30502_13_gram63_left = true :=
  Tree.checkToFrom_split_eq box30502_13_gram64_run box30502_13_gram64_left_eq box30502_13_gram64_right_eq box30502_13_gram65_checked box30502_13_gram66_checked

private def box30502_13_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_13_gram63_right.bind (run row30502Orientation.signs 32 0xa194a174a9837453a153a892a3725431a8b074baa5b9a2b9a0b9a297a097908691b5b795b4954395b2954375a954a354809390b2b982b932b051a0415431b16071607620b32074baa5b9a597b795b4954395b295a954a154986397539253b982b082a0729072b932983275327032b05154314031b160b320632053203120))).map Grid.toRows)
private def box30502_13_gram67_run0 : Option (Grid 12) := box30502_13_gram67_run0Rows.map Grid.ofRows
private theorem box30502_13_gram67_run0_eq : (box30502_13_gram63_right.bind (run row30502Orientation.signs 32 0xa194a174a9837453a153a892a3725431a8b074baa5b9a2b9a0b9a297a097908691b5b795b4954395b2954375a954a354809390b2b982b932b051a0415431b16071607620b32074baa5b9a597b795b4954395b295a954a154986397539253b982b082a0729072b932983275327032b05154314031b160b320632053203120)) = box30502_13_gram67_run0 := by decide +kernel

private def box30502_13_gram67_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_13_gram67_run0.bind (run row30502Orientation.signs 31 0xa194a174a9837453a153a892a3725431a8b074baa5b9a2b9a0b9a297a097908691b5b795b4954395b2954375a954a354809390b2b982b932b051a0415431))).map Grid.toRows)
private def box30502_13_gram67_run32 : Option (Grid 12) := box30502_13_gram67_run32Rows.map Grid.ofRows
private theorem box30502_13_gram67_run32_eq : (box30502_13_gram67_run0.bind (run row30502Orientation.signs 31 0xa194a174a9837453a153a892a3725431a8b074baa5b9a2b9a0b9a297a097908691b5b795b4954395b2954375a954a354809390b2b982b932b051a0415431)) = box30502_13_gram67_run32 := by decide +kernel

private theorem box30502_13_gram67_run : box30502_13_gram63_right.bind (run row30502Orientation.signs 63 0xa194a174a9837453a153a892a3725431a8b074baa5b9a2b9a0b9a297a097908691b5b795b4954395b2954375a954a354809390b2b982b932b051a0415431b16071607620b32074baa5b9a597b795b4954395b295a954a154986397539253b982b082a0729072b932983275327032b05154314031b160b320632053203120) = box30502_13_gram67_run32 :=
  run_from_eq row30502Orientation.signs 32 31 0xa194a174a9837453a153a892a3725431a8b074baa5b9a2b9a0b9a297a097908691b5b795b4954395b2954375a954a354809390b2b982b932b051a0415431b16071607620b32074baa5b9a597b795b4954395b295a954a154986397539253b982b082a0729072b932983275327032b05154314031b160b320632053203120 box30502_13_gram67_run0_eq (box30502_13_gram67_run32_eq)

def box30502_13_gram67 : Tree 12 := .close 63 0xa194a174a9837453a153a892a3725431a8b074baa5b9a2b9a0b9a297a097908691b5b795b4954395b2954375a954a354809390b2b982b932b051a0415431b16071607620b32074baa5b9a597b795b4954395b295a954a154986397539253b982b082a0729072b932983275327032b05154314031b160b320632053203120
private theorem box30502_13_gram67_checked : box30502_13_gram67.checkToFrom row30502Orientation.signs (fun _ => false) box30502_13_gram63_right = true :=
  Tree.checkToFrom_close_eq box30502_13_gram67_run (by decide +kernel)

def box30502_13_gram63 : Tree 12 := .split 40 0x4395b295b932b0515431b680b1604230b3204395b0515431b621b6804395b982b182b082b0515431431081b2b182816031208093986361529052405121606320a5975497a29797539253605221505320 2 3 (124573654434888) box30502_13_gram64 box30502_13_gram67
private theorem box30502_13_gram63_checked : box30502_13_gram63.checkToFrom row30502Orientation.signs (fun _ => false) box30502_13_gram62_left = true :=
  Tree.checkToFrom_split_eq box30502_13_gram63_run box30502_13_gram63_left_eq box30502_13_gram63_right_eq box30502_13_gram64_checked box30502_13_gram67_checked

private def box30502_13_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_13_gram62_right.bind (run row30502Orientation.signs 9 0xb18281b2b182405181602160549760522150))).map Grid.toRows)
private def box30502_13_gram68_run0 : Option (Grid 12) := box30502_13_gram68_run0Rows.map Grid.ofRows
private theorem box30502_13_gram68_run0_eq : (box30502_13_gram62_right.bind (run row30502Orientation.signs 9 0xb18281b2b182405181602160549760522150)) = box30502_13_gram68_run0 := by decide +kernel

private theorem box30502_13_gram68_run : box30502_13_gram62_right.bind (run row30502Orientation.signs 9 0xb18281b2b182405181602160549760522150) = box30502_13_gram68_run0 :=
  box30502_13_gram68_run0_eq

private def box30502_13_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_13_gram68_run0 0 0 2 3 (124573654434888) false).map Grid.toRows)
private def box30502_13_gram68_left : Option (Grid 12) := box30502_13_gram68_leftRows.map Grid.ofRows
private theorem box30502_13_gram68_left_eq : splitChild? row30502Orientation.signs box30502_13_gram68_run0 0 0 2 3 (124573654434888) false = box30502_13_gram68_left := by decide +kernel

private def box30502_13_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_13_gram68_run0 0 0 2 3 (124573654434888) true).map Grid.toRows)
private def box30502_13_gram68_right : Option (Grid 12) := box30502_13_gram68_rightRows.map Grid.ofRows
private theorem box30502_13_gram68_right_eq : splitChild? row30502Orientation.signs box30502_13_gram68_run0 0 0 2 3 (124573654434888) true = box30502_13_gram68_right := by decide +kernel

private def box30502_13_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_13_gram68_left.bind (run row30502Orientation.signs 8 0x54974395437597537532703253203120))).map Grid.toRows)
private def box30502_13_gram69_run0 : Option (Grid 12) := box30502_13_gram69_run0Rows.map Grid.ofRows
private theorem box30502_13_gram69_run0_eq : (box30502_13_gram68_left.bind (run row30502Orientation.signs 8 0x54974395437597537532703253203120)) = box30502_13_gram69_run0 := by decide +kernel

private theorem box30502_13_gram69_run : box30502_13_gram68_left.bind (run row30502Orientation.signs 8 0x54974395437597537532703253203120) = box30502_13_gram69_run0 :=
  box30502_13_gram69_run0_eq

private def box30502_13_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_13_gram69_run0 0 0 0 5 (199410055468094) false).map Grid.toRows)
private def box30502_13_gram69_left : Option (Grid 12) := box30502_13_gram69_leftRows.map Grid.ofRows
private theorem box30502_13_gram69_left_eq : splitChild? row30502Orientation.signs box30502_13_gram69_run0 0 0 0 5 (199410055468094) false = box30502_13_gram69_left := by decide +kernel

private def box30502_13_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_13_gram69_run0 0 0 0 5 (199410055468094) true).map Grid.toRows)
private def box30502_13_gram69_right : Option (Grid 12) := box30502_13_gram69_rightRows.map Grid.ofRows
private theorem box30502_13_gram69_right_eq : splitChild? row30502Orientation.signs box30502_13_gram69_run0 0 0 0 5 (199410055468094) true = box30502_13_gram69_right := by decide +kernel

private def box30502_13_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_13_gram69_left.bind (run row30502Orientation.signs 32 0x765176216170761071b9b7a9b9a7918661757194a9749174b9839753745381b2b382826154318160b32074ba9586b3869186b795b4954395b765b265b06580939063b95381b2b982b18290728261b0515431b621b68085608160b32063b8958690864395b265b06580739753925381b2b18287618261b351b0515431b621b68085608160312095864395b26585938073986381b2b1828761b0515431b621b68085608160716021606150762063203120437581b2b18260527532b05121505320))).map Grid.toRows)
private def box30502_13_gram70_run0 : Option (Grid 12) := box30502_13_gram70_run0Rows.map Grid.ofRows
private theorem box30502_13_gram70_run0_eq : (box30502_13_gram69_left.bind (run row30502Orientation.signs 32 0x765176216170761071b9b7a9b9a7918661757194a9749174b9839753745381b2b382826154318160b32074ba9586b3869186b795b4954395b765b265b06580939063b95381b2b982b18290728261b0515431b621b68085608160b32063b8958690864395b265b06580739753925381b2b18287618261b351b0515431b621b68085608160312095864395b26585938073986381b2b1828761b0515431b621b68085608160716021606150762063203120437581b2b18260527532b05121505320)) = box30502_13_gram70_run0 := by decide +kernel

private def box30502_13_gram70_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_13_gram70_run0.bind (run row30502Orientation.signs 32 0x765176216170761071b9b7a9b9a7918661757194a9749174b9839753745381b2b382826154318160b32074ba9586b3869186b795b4954395b765b265b06580939063b95381b2b982b18290728261b0515431b621b68085608160b32063b8958690864395b265b06580739753925381b2b18287618261b351b0515431b621b680))).map Grid.toRows)
private def box30502_13_gram70_run32 : Option (Grid 12) := box30502_13_gram70_run32Rows.map Grid.ofRows
private theorem box30502_13_gram70_run32_eq : (box30502_13_gram70_run0.bind (run row30502Orientation.signs 32 0x765176216170761071b9b7a9b9a7918661757194a9749174b9839753745381b2b382826154318160b32074ba9586b3869186b795b4954395b765b265b06580939063b95381b2b982b18290728261b0515431b621b68085608160b32063b8958690864395b265b06580739753925381b2b18287618261b351b0515431b621b680)) = box30502_13_gram70_run32 := by decide +kernel

private def box30502_13_gram70_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_13_gram70_run32.bind (run row30502Orientation.signs 32 0x765176216170761071b9b7a9b9a7918661757194a9749174b9839753745381b2b382826154318160b32074ba9586b3869186b795b4954395b765b265b0658093))).map Grid.toRows)
private def box30502_13_gram70_run64 : Option (Grid 12) := box30502_13_gram70_run64Rows.map Grid.ofRows
private theorem box30502_13_gram70_run64_eq : (box30502_13_gram70_run32.bind (run row30502Orientation.signs 32 0x765176216170761071b9b7a9b9a7918661757194a9749174b9839753745381b2b382826154318160b32074ba9586b3869186b795b4954395b765b265b0658093)) = box30502_13_gram70_run64 := by decide +kernel

private theorem box30502_13_gram70_run : box30502_13_gram69_left.bind (run row30502Orientation.signs 96 0x765176216170761071b9b7a9b9a7918661757194a9749174b9839753745381b2b382826154318160b32074ba9586b3869186b795b4954395b765b265b06580939063b95381b2b982b18290728261b0515431b621b68085608160b32063b8958690864395b265b06580739753925381b2b18287618261b351b0515431b621b68085608160312095864395b26585938073986381b2b1828761b0515431b621b68085608160716021606150762063203120437581b2b18260527532b05121505320) = box30502_13_gram70_run64 :=
  run_from_eq row30502Orientation.signs 32 64 0x765176216170761071b9b7a9b9a7918661757194a9749174b9839753745381b2b382826154318160b32074ba9586b3869186b795b4954395b765b265b06580939063b95381b2b982b18290728261b0515431b621b68085608160b32063b8958690864395b265b06580739753925381b2b18287618261b351b0515431b621b68085608160312095864395b26585938073986381b2b1828761b0515431b621b68085608160716021606150762063203120437581b2b18260527532b05121505320 box30502_13_gram70_run0_eq (run_from_eq row30502Orientation.signs 32 32 0x765176216170761071b9b7a9b9a7918661757194a9749174b9839753745381b2b382826154318160b32074ba9586b3869186b795b4954395b765b265b06580939063b95381b2b982b18290728261b0515431b621b68085608160b32063b8958690864395b265b06580739753925381b2b18287618261b351b0515431b621b680 box30502_13_gram70_run32_eq (box30502_13_gram70_run64_eq))

def box30502_13_gram70 : Tree 12 := .close 96 0x765176216170761071b9b7a9b9a7918661757194a9749174b9839753745381b2b382826154318160b32074ba9586b3869186b795b4954395b765b265b06580939063b95381b2b982b18290728261b0515431b621b68085608160b32063b8958690864395b265b06580739753925381b2b18287618261b351b0515431b621b68085608160312095864395b26585938073986381b2b1828761b0515431b621b68085608160716021606150762063203120437581b2b18260527532b05121505320
private theorem box30502_13_gram70_checked : box30502_13_gram70.checkToFrom row30502Orientation.signs (fun _ => false) box30502_13_gram69_left = true :=
  Tree.checkToFrom_close_eq box30502_13_gram70_run (by decide +kernel)

private def box30502_13_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_13_gram69_right.bind (run row30502Orientation.signs 32 0x7194975374ba918661b5b495b76581b2b982b18282615431b621b680816095864395b2658073b953925381b2b18287618261b351b0515431b621b6808560816031209586439585938073986381b2b18287618261b051543185608160716021606150762063203120431081b2b182605275324051543121505320))).map Grid.toRows)
private def box30502_13_gram71_run0 : Option (Grid 12) := box30502_13_gram71_run0Rows.map Grid.ofRows
private theorem box30502_13_gram71_run0_eq : (box30502_13_gram69_right.bind (run row30502Orientation.signs 32 0x7194975374ba918661b5b495b76581b2b982b18282615431b621b680816095864395b2658073b953925381b2b18287618261b351b0515431b621b6808560816031209586439585938073986381b2b18287618261b051543185608160716021606150762063203120431081b2b182605275324051543121505320)) = box30502_13_gram71_run0 := by decide +kernel

private def box30502_13_gram71_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_13_gram71_run0.bind (run row30502Orientation.signs 29 0x7194975374ba918661b5b495b76581b2b982b18282615431b621b680816095864395b2658073b953925381b2b18287618261b351b0515431b621))).map Grid.toRows)
private def box30502_13_gram71_run32 : Option (Grid 12) := box30502_13_gram71_run32Rows.map Grid.ofRows
private theorem box30502_13_gram71_run32_eq : (box30502_13_gram71_run0.bind (run row30502Orientation.signs 29 0x7194975374ba918661b5b495b76581b2b982b18282615431b621b680816095864395b2658073b953925381b2b18287618261b351b0515431b621)) = box30502_13_gram71_run32 := by decide +kernel

private theorem box30502_13_gram71_run : box30502_13_gram69_right.bind (run row30502Orientation.signs 61 0x7194975374ba918661b5b495b76581b2b982b18282615431b621b680816095864395b2658073b953925381b2b18287618261b351b0515431b621b6808560816031209586439585938073986381b2b18287618261b051543185608160716021606150762063203120431081b2b182605275324051543121505320) = box30502_13_gram71_run32 :=
  run_from_eq row30502Orientation.signs 32 29 0x7194975374ba918661b5b495b76581b2b982b18282615431b621b680816095864395b2658073b953925381b2b18287618261b351b0515431b621b6808560816031209586439585938073986381b2b18287618261b051543185608160716021606150762063203120431081b2b182605275324051543121505320 box30502_13_gram71_run0_eq (box30502_13_gram71_run32_eq)

def box30502_13_gram71 : Tree 12 := .close 61 0x7194975374ba918661b5b495b76581b2b982b18282615431b621b680816095864395b2658073b953925381b2b18287618261b351b0515431b621b6808560816031209586439585938073986381b2b18287618261b051543185608160716021606150762063203120431081b2b182605275324051543121505320
private theorem box30502_13_gram71_checked : box30502_13_gram71.checkToFrom row30502Orientation.signs (fun _ => false) box30502_13_gram69_right = true :=
  Tree.checkToFrom_close_eq box30502_13_gram71_run (by decide +kernel)

def box30502_13_gram69 : Tree 12 := .split 8 0x54974395437597537532703253203120 0 5 (199410055468094) box30502_13_gram70 box30502_13_gram71
private theorem box30502_13_gram69_checked : box30502_13_gram69.checkToFrom row30502Orientation.signs (fun _ => false) box30502_13_gram68_left = true :=
  Tree.checkToFrom_split_eq box30502_13_gram69_run box30502_13_gram69_left_eq box30502_13_gram69_right_eq box30502_13_gram70_checked box30502_13_gram71_checked

private def box30502_13_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_13_gram68_right.bind (run row30502Orientation.signs 20 0xb6804395b0515431b182439581b2b182543181604310809390739753907298327532703253203120))).map Grid.toRows)
private def box30502_13_gram72_run0 : Option (Grid 12) := box30502_13_gram72_run0Rows.map Grid.ofRows
private theorem box30502_13_gram72_run0_eq : (box30502_13_gram68_right.bind (run row30502Orientation.signs 20 0xb6804395b0515431b182439581b2b182543181604310809390739753907298327532703253203120)) = box30502_13_gram72_run0 := by decide +kernel

private theorem box30502_13_gram72_run : box30502_13_gram68_right.bind (run row30502Orientation.signs 20 0xb6804395b0515431b182439581b2b182543181604310809390739753907298327532703253203120) = box30502_13_gram72_run0 :=
  box30502_13_gram72_run0_eq

private def box30502_13_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_13_gram72_run0 0 0 0 5 (199410055468094) false).map Grid.toRows)
private def box30502_13_gram72_left : Option (Grid 12) := box30502_13_gram72_leftRows.map Grid.ofRows
private theorem box30502_13_gram72_left_eq : splitChild? row30502Orientation.signs box30502_13_gram72_run0 0 0 0 5 (199410055468094) false = box30502_13_gram72_left := by decide +kernel

private def box30502_13_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_13_gram72_run0 0 0 0 5 (199410055468094) true).map Grid.toRows)
private def box30502_13_gram72_right : Option (Grid 12) := box30502_13_gram72_rightRows.map Grid.ofRows
private theorem box30502_13_gram72_right_eq : splitChild? row30502Orientation.signs box30502_13_gram72_run0 0 0 0 5 (199410055468094) true = box30502_13_gram72_right := by decide +kernel

private def box30502_13_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_13_gram72_left.bind (run row30502Orientation.signs 32 0x71b9b7a9b9a791869174a9549753745381b2b98282615431312074baa5b9a59795869186b795b4954395b765b265a9548593b982b9325431b621b680856081607160216061507620b3203120a5974395b265809390739753925381b2b1826052b0515431b621215075205320))).map Grid.toRows)
private def box30502_13_gram73_run0 : Option (Grid 12) := box30502_13_gram73_run0Rows.map Grid.ofRows
private theorem box30502_13_gram73_run0_eq : (box30502_13_gram72_left.bind (run row30502Orientation.signs 32 0x71b9b7a9b9a791869174a9549753745381b2b98282615431312074baa5b9a59795869186b795b4954395b765b265a9548593b982b9325431b621b680856081607160216061507620b3203120a5974395b265809390739753925381b2b1826052b0515431b621215075205320)) = box30502_13_gram73_run0 := by decide +kernel

private def box30502_13_gram73_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_13_gram73_run0.bind (run row30502Orientation.signs 22 0x71b9b7a9b9a791869174a9549753745381b2b98282615431312074baa5b9a59795869186b795b4954395b765))).map Grid.toRows)
private def box30502_13_gram73_run32 : Option (Grid 12) := box30502_13_gram73_run32Rows.map Grid.ofRows
private theorem box30502_13_gram73_run32_eq : (box30502_13_gram73_run0.bind (run row30502Orientation.signs 22 0x71b9b7a9b9a791869174a9549753745381b2b98282615431312074baa5b9a59795869186b795b4954395b765)) = box30502_13_gram73_run32 := by decide +kernel

private theorem box30502_13_gram73_run : box30502_13_gram72_left.bind (run row30502Orientation.signs 54 0x71b9b7a9b9a791869174a9549753745381b2b98282615431312074baa5b9a59795869186b795b4954395b765b265a9548593b982b9325431b621b680856081607160216061507620b3203120a5974395b265809390739753925381b2b1826052b0515431b621215075205320) = box30502_13_gram73_run32 :=
  run_from_eq row30502Orientation.signs 32 22 0x71b9b7a9b9a791869174a9549753745381b2b98282615431312074baa5b9a59795869186b795b4954395b765b265a9548593b982b9325431b621b680856081607160216061507620b3203120a5974395b265809390739753925381b2b1826052b0515431b621215075205320 box30502_13_gram73_run0_eq (box30502_13_gram73_run32_eq)

def box30502_13_gram73 : Tree 12 := .close 54 0x71b9b7a9b9a791869174a9549753745381b2b98282615431312074baa5b9a59795869186b795b4954395b765b265a9548593b982b9325431b621b680856081607160216061507620b3203120a5974395b265809390739753925381b2b1826052b0515431b621215075205320
private theorem box30502_13_gram73_checked : box30502_13_gram73.checkToFrom row30502Orientation.signs (fun _ => false) box30502_13_gram72_left = true :=
  Tree.checkToFrom_close_eq box30502_13_gram73_run (by decide +kernel)

private def box30502_13_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_13_gram72_right.bind (run row30502Orientation.signs 32 0x71b9b7a9b9a791869174a9549753745381b2b982826154318160312074baa5b9a59795869186b795b4954395b265a954b9539753925381b2b9828261b3515431b621b680856071602160615076203120a59795864395b26585938093907398639753925381b2b1826352605275325431b621856021505320))).map Grid.toRows)
private def box30502_13_gram74_run0 : Option (Grid 12) := box30502_13_gram74_run0Rows.map Grid.ofRows
private theorem box30502_13_gram74_run0_eq : (box30502_13_gram72_right.bind (run row30502Orientation.signs 32 0x71b9b7a9b9a791869174a9549753745381b2b982826154318160312074baa5b9a59795869186b795b4954395b265a954b9539753925381b2b9828261b3515431b621b680856071602160615076203120a59795864395b26585938093907398639753925381b2b1826352605275325431b621856021505320)) = box30502_13_gram74_run0 := by decide +kernel

private def box30502_13_gram74_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_13_gram74_run0.bind (run row30502Orientation.signs 28 0x71b9b7a9b9a791869174a9549753745381b2b982826154318160312074baa5b9a59795869186b795b4954395b265a954b9539753925381b2))).map Grid.toRows)
private def box30502_13_gram74_run32 : Option (Grid 12) := box30502_13_gram74_run32Rows.map Grid.ofRows
private theorem box30502_13_gram74_run32_eq : (box30502_13_gram74_run0.bind (run row30502Orientation.signs 28 0x71b9b7a9b9a791869174a9549753745381b2b982826154318160312074baa5b9a59795869186b795b4954395b265a954b9539753925381b2)) = box30502_13_gram74_run32 := by decide +kernel

private theorem box30502_13_gram74_run : box30502_13_gram72_right.bind (run row30502Orientation.signs 60 0x71b9b7a9b9a791869174a9549753745381b2b982826154318160312074baa5b9a59795869186b795b4954395b265a954b9539753925381b2b9828261b3515431b621b680856071602160615076203120a59795864395b26585938093907398639753925381b2b1826352605275325431b621856021505320) = box30502_13_gram74_run32 :=
  run_from_eq row30502Orientation.signs 32 28 0x71b9b7a9b9a791869174a9549753745381b2b982826154318160312074baa5b9a59795869186b795b4954395b265a954b9539753925381b2b9828261b3515431b621b680856071602160615076203120a59795864395b26585938093907398639753925381b2b1826352605275325431b621856021505320 box30502_13_gram74_run0_eq (box30502_13_gram74_run32_eq)

def box30502_13_gram74 : Tree 12 := .close 60 0x71b9b7a9b9a791869174a9549753745381b2b982826154318160312074baa5b9a59795869186b795b4954395b265a954b9539753925381b2b9828261b3515431b621b680856071602160615076203120a59795864395b26585938093907398639753925381b2b1826352605275325431b621856021505320
private theorem box30502_13_gram74_checked : box30502_13_gram74.checkToFrom row30502Orientation.signs (fun _ => false) box30502_13_gram72_right = true :=
  Tree.checkToFrom_close_eq box30502_13_gram74_run (by decide +kernel)

def box30502_13_gram72 : Tree 12 := .split 20 0xb6804395b0515431b182439581b2b182543181604310809390739753907298327532703253203120 0 5 (199410055468094) box30502_13_gram73 box30502_13_gram74
private theorem box30502_13_gram72_checked : box30502_13_gram72.checkToFrom row30502Orientation.signs (fun _ => false) box30502_13_gram68_right = true :=
  Tree.checkToFrom_split_eq box30502_13_gram72_run box30502_13_gram72_left_eq box30502_13_gram72_right_eq box30502_13_gram73_checked box30502_13_gram74_checked

def box30502_13_gram68 : Tree 12 := .split 9 0xb18281b2b182405181602160549760522150 2 3 (124573654434888) box30502_13_gram69 box30502_13_gram72
private theorem box30502_13_gram68_checked : box30502_13_gram68.checkToFrom row30502Orientation.signs (fun _ => false) box30502_13_gram62_right = true :=
  Tree.checkToFrom_split_eq box30502_13_gram68_run box30502_13_gram68_left_eq box30502_13_gram68_right_eq box30502_13_gram69_checked box30502_13_gram72_checked

def box30502_13_gram62 : Tree 12 := .split 0 0x0 0 5 (189860125100616) box30502_13_gram63 box30502_13_gram68
theorem box30502_13_gram62_checked : box30502_13_gram62.checkToFrom row30502Orientation.signs (fun _ => false) box30502_13_gram61_left = true :=
  Tree.checkToFrom_split_eq box30502_13_gram62_run box30502_13_gram62_left_eq box30502_13_gram62_right_eq box30502_13_gram63_checked box30502_13_gram68_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
