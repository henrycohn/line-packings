module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box05.Bounds

/-! # Gram checks for row 27970 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27970_5_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_5_gram2_right.bind (run row27970Orientation.signs 6 0xb34143b8b34184b1b781b451))).map Grid.toRows)
private def box27970_5_gram28_run0 : Option (Grid 12) := box27970_5_gram28_run0Rows.map Grid.ofRows
private theorem box27970_5_gram28_run0_eq : (box27970_5_gram2_right.bind (run row27970Orientation.signs 6 0xb34143b8b34184b1b781b451)) = box27970_5_gram28_run0 := by decide +kernel

private theorem box27970_5_gram28_run : box27970_5_gram2_right.bind (run row27970Orientation.signs 6 0xb34143b8b34184b1b781b451) = box27970_5_gram28_run0 :=
  box27970_5_gram28_run0_eq

private def box27970_5_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_5_gram28_run0 0 0 3 11 (-136239507361109) false).map Grid.toRows)
private def box27970_5_gram28_left : Option (Grid 12) := box27970_5_gram28_leftRows.map Grid.ofRows
private theorem box27970_5_gram28_left_eq : splitChild? row27970Orientation.signs box27970_5_gram28_run0 0 0 3 11 (-136239507361109) false = box27970_5_gram28_left := by decide +kernel

private def box27970_5_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_5_gram28_run0 0 0 3 11 (-136239507361109) true).map Grid.toRows)
private def box27970_5_gram28_right : Option (Grid 12) := box27970_5_gram28_rightRows.map Grid.ofRows
private theorem box27970_5_gram28_right_eq : splitChild? row27970Orientation.signs box27970_5_gram28_run0 0 0 3 11 (-136239507361109) true = box27970_5_gram28_right := by decide +kernel

private def box27970_5_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_5_gram28_left.bind (run row27970Orientation.signs 32 0xa062a28182712190925092302130321060b952b621b692a6a195a19496b365b391b361b3819396839183b08390835273a863a253a05360b250b1b3415341b031803194b063b973b843b852b6a895a39585b463b498b365b38593b193819396839183b0839083b273527375b184b143b1b781b451b3415341b031403163b943b875b463b498b391b3a893b1938193918343b180919681b451b34173b843b8619898b391b361b3b183))).map Grid.toRows)
private def box27970_5_gram29_run0 : Option (Grid 12) := box27970_5_gram29_run0Rows.map Grid.ofRows
private theorem box27970_5_gram29_run0_eq : (box27970_5_gram28_left.bind (run row27970Orientation.signs 32 0xa062a28182712190925092302130321060b952b621b692a6a195a19496b365b391b361b3819396839183b08390835273a863a253a05360b250b1b3415341b031803194b063b973b843b852b6a895a39585b463b498b365b38593b193819396839183b0839083b273527375b184b143b1b781b451b3415341b031403163b943b875b463b498b391b3a893b1938193918343b180919681b451b34173b843b8619898b391b361b3b183)) = box27970_5_gram29_run0 := by decide +kernel

private def box27970_5_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_5_gram29_run0.bind (run row27970Orientation.signs 32 0xa062a28182712190925092302130321060b952b621b692a6a195a19496b365b391b361b3819396839183b08390835273a863a253a05360b250b1b3415341b031803194b063b973b843b852b6a895a39585b463b498b365b38593b193819396839183b0839083b273))).map Grid.toRows)
private def box27970_5_gram29_run32 : Option (Grid 12) := box27970_5_gram29_run32Rows.map Grid.ofRows
private theorem box27970_5_gram29_run32_eq : (box27970_5_gram29_run0.bind (run row27970Orientation.signs 32 0xa062a28182712190925092302130321060b952b621b692a6a195a19496b365b391b361b3819396839183b08390835273a863a253a05360b250b1b3415341b031803194b063b973b843b852b6a895a39585b463b498b365b38593b193819396839183b0839083b273)) = box27970_5_gram29_run32 := by decide +kernel

private def box27970_5_gram29_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_5_gram29_run32.bind (run row27970Orientation.signs 20 0xa062a28182712190925092302130321060b952b621b692a6a195a19496b365b391b361b381939683))).map Grid.toRows)
private def box27970_5_gram29_run64 : Option (Grid 12) := box27970_5_gram29_run64Rows.map Grid.ofRows
private theorem box27970_5_gram29_run64_eq : (box27970_5_gram29_run32.bind (run row27970Orientation.signs 20 0xa062a28182712190925092302130321060b952b621b692a6a195a19496b365b391b361b381939683)) = box27970_5_gram29_run64 := by decide +kernel

private theorem box27970_5_gram29_run : box27970_5_gram28_left.bind (run row27970Orientation.signs 84 0xa062a28182712190925092302130321060b952b621b692a6a195a19496b365b391b361b3819396839183b08390835273a863a253a05360b250b1b3415341b031803194b063b973b843b852b6a895a39585b463b498b365b38593b193819396839183b0839083b273527375b184b143b1b781b451b3415341b031403163b943b875b463b498b391b3a893b1938193918343b180919681b451b34173b843b8619898b391b361b3b183) = box27970_5_gram29_run64 :=
  run_from_eq row27970Orientation.signs 32 52 0xa062a28182712190925092302130321060b952b621b692a6a195a19496b365b391b361b3819396839183b08390835273a863a253a05360b250b1b3415341b031803194b063b973b843b852b6a895a39585b463b498b365b38593b193819396839183b0839083b273527375b184b143b1b781b451b3415341b031403163b943b875b463b498b391b3a893b1938193918343b180919681b451b34173b843b8619898b391b361b3b183 box27970_5_gram29_run0_eq (run_from_eq row27970Orientation.signs 32 20 0xa062a28182712190925092302130321060b952b621b692a6a195a19496b365b391b361b3819396839183b08390835273a863a253a05360b250b1b3415341b031803194b063b973b843b852b6a895a39585b463b498b365b38593b193819396839183b0839083b273 box27970_5_gram29_run32_eq (box27970_5_gram29_run64_eq))

def box27970_5_gram29 : Tree 12 := .close 84 0xa062a28182712190925092302130321060b952b621b692a6a195a19496b365b391b361b3819396839183b08390835273a863a253a05360b250b1b3415341b031803194b063b973b843b852b6a895a39585b463b498b365b38593b193819396839183b0839083b273527375b184b143b1b781b451b3415341b031403163b943b875b463b498b391b3a893b1938193918343b180919681b451b34173b843b8619898b391b361b3b183
private theorem box27970_5_gram29_checked : box27970_5_gram29.checkToFrom row27970Orientation.signs (fun _ => false) box27970_5_gram28_left = true :=
  Tree.checkToFrom_close_eq box27970_5_gram29_run (by decide +kernel)

private def box27970_5_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_5_gram28_right.bind (run row27970Orientation.signs 1 0x98b3))).map Grid.toRows)
private def box27970_5_gram30_run0 : Option (Grid 12) := box27970_5_gram30_run0Rows.map Grid.ofRows
private theorem box27970_5_gram30_run0_eq : (box27970_5_gram28_right.bind (run row27970Orientation.signs 1 0x98b3)) = box27970_5_gram30_run0 := by decide +kernel

private theorem box27970_5_gram30_run : box27970_5_gram28_right.bind (run row27970Orientation.signs 1 0x98b3) = box27970_5_gram30_run0 :=
  box27970_5_gram30_run0_eq

private def box27970_5_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_5_gram30_run0 0 0 1 11 (89116408366095) false).map Grid.toRows)
private def box27970_5_gram30_left : Option (Grid 12) := box27970_5_gram30_leftRows.map Grid.ofRows
private theorem box27970_5_gram30_left_eq : splitChild? row27970Orientation.signs box27970_5_gram30_run0 0 0 1 11 (89116408366095) false = box27970_5_gram30_left := by decide +kernel

private def box27970_5_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_5_gram30_run0 0 0 1 11 (89116408366095) true).map Grid.toRows)
private def box27970_5_gram30_right : Option (Grid 12) := box27970_5_gram30_rightRows.map Grid.ofRows
private theorem box27970_5_gram30_right_eq : splitChild? row27970Orientation.signs box27970_5_gram30_run0 0 0 1 11 (89116408366095) true = box27970_5_gram30_right := by decide +kernel

private def box27970_5_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_5_gram30_left.bind (run row27970Orientation.signs 3 0x75b471b4b451))).map Grid.toRows)
private def box27970_5_gram31_run0 : Option (Grid 12) := box27970_5_gram31_run0Rows.map Grid.ofRows
private theorem box27970_5_gram31_run0_eq : (box27970_5_gram30_left.bind (run row27970Orientation.signs 3 0x75b471b4b451)) = box27970_5_gram31_run0 := by decide +kernel

private theorem box27970_5_gram31_run : box27970_5_gram30_left.bind (run row27970Orientation.signs 3 0x75b471b4b451) = box27970_5_gram31_run0 :=
  box27970_5_gram31_run0_eq

private def box27970_5_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_5_gram31_run0 0 0 3 11 (-124366766885004) false).map Grid.toRows)
private def box27970_5_gram31_left : Option (Grid 12) := box27970_5_gram31_leftRows.map Grid.ofRows
private theorem box27970_5_gram31_left_eq : splitChild? row27970Orientation.signs box27970_5_gram31_run0 0 0 3 11 (-124366766885004) false = box27970_5_gram31_left := by decide +kernel

private def box27970_5_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_5_gram31_run0 0 0 3 11 (-124366766885004) true).map Grid.toRows)
private def box27970_5_gram31_right : Option (Grid 12) := box27970_5_gram31_rightRows.map Grid.ofRows
private theorem box27970_5_gram31_right_eq : splitChild? row27970Orientation.signs box27970_5_gram31_run0 0 0 3 11 (-124366766885004) true = box27970_5_gram31_right := by decide +kernel

private def box27970_5_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_5_gram31_left.bind (run row27970Orientation.signs 30 0xa791a3b997a4ba74a791b781978152b697a4a19465b394b063b9819396839183b0839083a75380915341403163b973b843b863b498b391b343b1b031))).map Grid.toRows)
private def box27970_5_gram32_run0 : Option (Grid 12) := box27970_5_gram32_run0Rows.map Grid.ofRows
private theorem box27970_5_gram32_run0_eq : (box27970_5_gram31_left.bind (run row27970Orientation.signs 30 0xa791a3b997a4ba74a791b781978152b697a4a19465b394b063b9819396839183b0839083a75380915341403163b973b843b863b498b391b343b1b031)) = box27970_5_gram32_run0 := by decide +kernel

private theorem box27970_5_gram32_run : box27970_5_gram31_left.bind (run row27970Orientation.signs 30 0xa791a3b997a4ba74a791b781978152b697a4a19465b394b063b9819396839183b0839083a75380915341403163b973b843b863b498b391b343b1b031) = box27970_5_gram32_run0 :=
  box27970_5_gram32_run0_eq

private def box27970_5_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_5_gram32_run0 0 0 1 11 (77427599344693) false).map Grid.toRows)
private def box27970_5_gram32_left : Option (Grid 12) := box27970_5_gram32_leftRows.map Grid.ofRows
private theorem box27970_5_gram32_left_eq : splitChild? row27970Orientation.signs box27970_5_gram32_run0 0 0 1 11 (77427599344693) false = box27970_5_gram32_left := by decide +kernel

private def box27970_5_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_5_gram32_run0 0 0 1 11 (77427599344693) true).map Grid.toRows)
private def box27970_5_gram32_right : Option (Grid 12) := box27970_5_gram32_rightRows.map Grid.ofRows
private theorem box27970_5_gram32_right_eq : splitChild? row27970Orientation.signs box27970_5_gram32_run0 0 0 1 11 (77427599344693) true = box27970_5_gram32_right := by decide +kernel

private def box27970_5_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_5_gram32_left.bind (run row27970Orientation.signs 18 0x92818271213092a632a69683a2533250a3b963b4ba74527375b143b150b1b781b451b031))).map Grid.toRows)
private def box27970_5_gram33_run0 : Option (Grid 12) := box27970_5_gram33_run0Rows.map Grid.ofRows
private theorem box27970_5_gram33_run0_eq : (box27970_5_gram32_left.bind (run row27970Orientation.signs 18 0x92818271213092a632a69683a2533250a3b963b4ba74527375b143b150b1b781b451b031)) = box27970_5_gram33_run0 := by decide +kernel

private theorem box27970_5_gram33_run : box27970_5_gram32_left.bind (run row27970Orientation.signs 18 0x92818271213092a632a69683a2533250a3b963b4ba74527375b143b150b1b781b451b031) = box27970_5_gram33_run0 :=
  box27970_5_gram33_run0_eq

def box27970_5_gram33 : Tree 12 := .close 18 0x92818271213092a632a69683a2533250a3b963b4ba74527375b143b150b1b781b451b031
private theorem box27970_5_gram33_checked : box27970_5_gram33.checkToFrom row27970Orientation.signs (fun _ => false) box27970_5_gram32_left = true :=
  Tree.checkToFrom_close_eq box27970_5_gram33_run (by decide +kernel)

private def box27970_5_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_5_gram32_right.bind (run row27970Orientation.signs 18 0xa062a23121303210a3b960b921b661b4ba54a1b361b39083a05360b280b150b1b451b031))).map Grid.toRows)
private def box27970_5_gram34_run0 : Option (Grid 12) := box27970_5_gram34_run0Rows.map Grid.ofRows
private theorem box27970_5_gram34_run0_eq : (box27970_5_gram32_right.bind (run row27970Orientation.signs 18 0xa062a23121303210a3b960b921b661b4ba54a1b361b39083a05360b280b150b1b451b031)) = box27970_5_gram34_run0 := by decide +kernel

private theorem box27970_5_gram34_run : box27970_5_gram32_right.bind (run row27970Orientation.signs 18 0xa062a23121303210a3b960b921b661b4ba54a1b361b39083a05360b280b150b1b451b031) = box27970_5_gram34_run0 :=
  box27970_5_gram34_run0_eq

def box27970_5_gram34 : Tree 12 := .close 18 0xa062a23121303210a3b960b921b661b4ba54a1b361b39083a05360b280b150b1b451b031
private theorem box27970_5_gram34_checked : box27970_5_gram34.checkToFrom row27970Orientation.signs (fun _ => false) box27970_5_gram32_right = true :=
  Tree.checkToFrom_close_eq box27970_5_gram34_run (by decide +kernel)

def box27970_5_gram32 : Tree 12 := .split 30 0xa791a3b997a4ba74a791b781978152b697a4a19465b394b063b9819396839183b0839083a75380915341403163b973b843b863b498b391b343b1b031 1 11 (77427599344693) box27970_5_gram33 box27970_5_gram34
private theorem box27970_5_gram32_checked : box27970_5_gram32.checkToFrom row27970Orientation.signs (fun _ => false) box27970_5_gram31_left = true :=
  Tree.checkToFrom_split_eq box27970_5_gram32_run box27970_5_gram32_left_eq box27970_5_gram32_right_eq box27970_5_gram33_checked box27970_5_gram34_checked

private def box27970_5_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_5_gram31_right.bind (run row27970Orientation.signs 9 0xa89385939183b083809163b998b352b391b3))).map Grid.toRows)
private def box27970_5_gram35_run0 : Option (Grid 12) := box27970_5_gram35_run0Rows.map Grid.ofRows
private theorem box27970_5_gram35_run0_eq : (box27970_5_gram31_right.bind (run row27970Orientation.signs 9 0xa89385939183b083809163b998b352b391b3)) = box27970_5_gram35_run0 := by decide +kernel

private theorem box27970_5_gram35_run : box27970_5_gram31_right.bind (run row27970Orientation.signs 9 0xa89385939183b083809163b998b352b391b3) = box27970_5_gram35_run0 :=
  box27970_5_gram35_run0_eq

private def box27970_5_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_5_gram35_run0 0 0 1 11 (77427599344693) false).map Grid.toRows)
private def box27970_5_gram35_left : Option (Grid 12) := box27970_5_gram35_leftRows.map Grid.ofRows
private theorem box27970_5_gram35_left_eq : splitChild? row27970Orientation.signs box27970_5_gram35_run0 0 0 1 11 (77427599344693) false = box27970_5_gram35_left := by decide +kernel

private def box27970_5_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_5_gram35_run0 0 0 1 11 (77427599344693) true).map Grid.toRows)
private def box27970_5_gram35_right : Option (Grid 12) := box27970_5_gram35_rightRows.map Grid.ofRows
private theorem box27970_5_gram35_right_eq : splitChild? row27970Orientation.signs box27970_5_gram35_run0 0 0 1 11 (77427599344693) true = box27970_5_gram35_right := by decide +kernel

private def box27970_5_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_5_gram35_left.bind (run row27970Orientation.signs 32 0x97212130321032b921b7b2a692a5a295527452b142b197819281827152b042b021b0ba90ba20b2a692a6ba74ba93a253a053a06252b152b021b03270a74073b8b2a6a395a09570b497a4ba7495b3a25370b1b781534194b03270a740a3b960b973b8a09571b470b4ba7495b3968391839083527343b170b1b7815341a740431073b8a09575b463b471b480b481b3908384b143b152b180b170b150b140b1b781b451b031))).map Grid.toRows)
private def box27970_5_gram36_run0 : Option (Grid 12) := box27970_5_gram36_run0Rows.map Grid.ofRows
private theorem box27970_5_gram36_run0_eq : (box27970_5_gram35_left.bind (run row27970Orientation.signs 32 0x97212130321032b921b7b2a692a5a295527452b142b197819281827152b042b021b0ba90ba20b2a692a6ba74ba93a253a053a06252b152b021b03270a74073b8b2a6a395a09570b497a4ba7495b3a25370b1b781534194b03270a740a3b960b973b8a09571b470b4ba7495b3968391839083527343b170b1b7815341a740431073b8a09575b463b471b480b481b3908384b143b152b180b170b150b140b1b781b451b031)) = box27970_5_gram36_run0 := by decide +kernel

private def box27970_5_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_5_gram36_run0.bind (run row27970Orientation.signs 32 0x97212130321032b921b7b2a692a5a295527452b142b197819281827152b042b021b0ba90ba20b2a692a6ba74ba93a253a053a06252b152b021b03270a74073b8b2a6a395a09570b497a4ba7495b3a25370b1b781534194b03270a740a3b960b973b8a095))).map Grid.toRows)
private def box27970_5_gram36_run32 : Option (Grid 12) := box27970_5_gram36_run32Rows.map Grid.ofRows
private theorem box27970_5_gram36_run32_eq : (box27970_5_gram36_run0.bind (run row27970Orientation.signs 32 0x97212130321032b921b7b2a692a5a295527452b142b197819281827152b042b021b0ba90ba20b2a692a6ba74ba93a253a053a06252b152b021b03270a74073b8b2a6a395a09570b497a4ba7495b3a25370b1b781534194b03270a740a3b960b973b8a095)) = box27970_5_gram36_run32 := by decide +kernel

private def box27970_5_gram36_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_5_gram36_run32.bind (run row27970Orientation.signs 18 0x97212130321032b921b7b2a692a5a295527452b142b197819281827152b042b021b0ba90))).map Grid.toRows)
private def box27970_5_gram36_run64 : Option (Grid 12) := box27970_5_gram36_run64Rows.map Grid.ofRows
private theorem box27970_5_gram36_run64_eq : (box27970_5_gram36_run32.bind (run row27970Orientation.signs 18 0x97212130321032b921b7b2a692a5a295527452b142b197819281827152b042b021b0ba90)) = box27970_5_gram36_run64 := by decide +kernel

private theorem box27970_5_gram36_run : box27970_5_gram35_left.bind (run row27970Orientation.signs 82 0x97212130321032b921b7b2a692a5a295527452b142b197819281827152b042b021b0ba90ba20b2a692a6ba74ba93a253a053a06252b152b021b03270a74073b8b2a6a395a09570b497a4ba7495b3a25370b1b781534194b03270a740a3b960b973b8a09571b470b4ba7495b3968391839083527343b170b1b7815341a740431073b8a09575b463b471b480b481b3908384b143b152b180b170b150b140b1b781b451b031) = box27970_5_gram36_run64 :=
  run_from_eq row27970Orientation.signs 32 50 0x97212130321032b921b7b2a692a5a295527452b142b197819281827152b042b021b0ba90ba20b2a692a6ba74ba93a253a053a06252b152b021b03270a74073b8b2a6a395a09570b497a4ba7495b3a25370b1b781534194b03270a740a3b960b973b8a09571b470b4ba7495b3968391839083527343b170b1b7815341a740431073b8a09575b463b471b480b481b3908384b143b152b180b170b150b140b1b781b451b031 box27970_5_gram36_run0_eq (run_from_eq row27970Orientation.signs 32 18 0x97212130321032b921b7b2a692a5a295527452b142b197819281827152b042b021b0ba90ba20b2a692a6ba74ba93a253a053a06252b152b021b03270a74073b8b2a6a395a09570b497a4ba7495b3a25370b1b781534194b03270a740a3b960b973b8a095 box27970_5_gram36_run32_eq (box27970_5_gram36_run64_eq))

def box27970_5_gram36 : Tree 12 := .close 82 0x97212130321032b921b7b2a692a5a295527452b142b197819281827152b042b021b0ba90ba20b2a692a6ba74ba93a253a053a06252b152b021b03270a74073b8b2a6a395a09570b497a4ba7495b3a25370b1b781534194b03270a740a3b960b973b8a09571b470b4ba7495b3968391839083527343b170b1b7815341a740431073b8a09575b463b471b480b481b3908384b143b152b180b170b150b140b1b781b451b031
private theorem box27970_5_gram36_checked : box27970_5_gram36.checkToFrom row27970Orientation.signs (fun _ => false) box27970_5_gram35_left = true :=
  Tree.checkToFrom_close_eq box27970_5_gram36_run (by decide +kernel)

private def box27970_5_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_5_gram35_right.bind (run row27970Orientation.signs 32 0xa062a281a871827121303210a8b960a932a6a1b4ba74a253a05360b2a062a791ba9021909230a3b952b6b2a692a697a4ba7465b3ba935273a25360b2a06250b1a79163b960b973b8b2a697a4a1849683b08390835273a753a2539781b74175415341a1b0a8b9a3b997b894b873b843b8a895a09563b471b480b45274ba5491b3908385b175b184b143b150b1b781b451b031))).map Grid.toRows)
private def box27970_5_gram37_run0 : Option (Grid 12) := box27970_5_gram37_run0Rows.map Grid.ofRows
private theorem box27970_5_gram37_run0_eq : (box27970_5_gram35_right.bind (run row27970Orientation.signs 32 0xa062a281a871827121303210a8b960a932a6a1b4ba74a253a05360b2a062a791ba9021909230a3b952b6b2a692a697a4ba7465b3ba935273a25360b2a06250b1a79163b960b973b8b2a697a4a1849683b08390835273a753a2539781b74175415341a1b0a8b9a3b997b894b873b843b8a895a09563b471b480b45274ba5491b3908385b175b184b143b150b1b781b451b031)) = box27970_5_gram37_run0 := by decide +kernel

private def box27970_5_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_5_gram37_run0.bind (run row27970Orientation.signs 32 0xa062a281a871827121303210a8b960a932a6a1b4ba74a253a05360b2a062a791ba9021909230a3b952b6b2a692a697a4ba7465b3ba935273a25360b2a06250b1a79163b960b973b8b2a697a4a1849683b083))).map Grid.toRows)
private def box27970_5_gram37_run32 : Option (Grid 12) := box27970_5_gram37_run32Rows.map Grid.ofRows
private theorem box27970_5_gram37_run32_eq : (box27970_5_gram37_run0.bind (run row27970Orientation.signs 32 0xa062a281a871827121303210a8b960a932a6a1b4ba74a253a05360b2a062a791ba9021909230a3b952b6b2a692a697a4ba7465b3ba935273a25360b2a06250b1a79163b960b973b8b2a697a4a1849683b083)) = box27970_5_gram37_run32 := by decide +kernel

private def box27970_5_gram37_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_5_gram37_run32.bind (run row27970Orientation.signs 9 0xa062a281a871827121303210a8b960a932a6))).map Grid.toRows)
private def box27970_5_gram37_run64 : Option (Grid 12) := box27970_5_gram37_run64Rows.map Grid.ofRows
private theorem box27970_5_gram37_run64_eq : (box27970_5_gram37_run32.bind (run row27970Orientation.signs 9 0xa062a281a871827121303210a8b960a932a6)) = box27970_5_gram37_run64 := by decide +kernel

private theorem box27970_5_gram37_run : box27970_5_gram35_right.bind (run row27970Orientation.signs 73 0xa062a281a871827121303210a8b960a932a6a1b4ba74a253a05360b2a062a791ba9021909230a3b952b6b2a692a697a4ba7465b3ba935273a25360b2a06250b1a79163b960b973b8b2a697a4a1849683b08390835273a753a2539781b74175415341a1b0a8b9a3b997b894b873b843b8a895a09563b471b480b45274ba5491b3908385b175b184b143b150b1b781b451b031) = box27970_5_gram37_run64 :=
  run_from_eq row27970Orientation.signs 32 41 0xa062a281a871827121303210a8b960a932a6a1b4ba74a253a05360b2a062a791ba9021909230a3b952b6b2a692a697a4ba7465b3ba935273a25360b2a06250b1a79163b960b973b8b2a697a4a1849683b08390835273a753a2539781b74175415341a1b0a8b9a3b997b894b873b843b8a895a09563b471b480b45274ba5491b3908385b175b184b143b150b1b781b451b031 box27970_5_gram37_run0_eq (run_from_eq row27970Orientation.signs 32 9 0xa062a281a871827121303210a8b960a932a6a1b4ba74a253a05360b2a062a791ba9021909230a3b952b6b2a692a697a4ba7465b3ba935273a25360b2a06250b1a79163b960b973b8b2a697a4a1849683b083 box27970_5_gram37_run32_eq (box27970_5_gram37_run64_eq))

def box27970_5_gram37 : Tree 12 := .close 73 0xa062a281a871827121303210a8b960a932a6a1b4ba74a253a05360b2a062a791ba9021909230a3b952b6b2a692a697a4ba7465b3ba935273a25360b2a06250b1a79163b960b973b8b2a697a4a1849683b08390835273a753a2539781b74175415341a1b0a8b9a3b997b894b873b843b8a895a09563b471b480b45274ba5491b3908385b175b184b143b150b1b781b451b031
private theorem box27970_5_gram37_checked : box27970_5_gram37.checkToFrom row27970Orientation.signs (fun _ => false) box27970_5_gram35_right = true :=
  Tree.checkToFrom_close_eq box27970_5_gram37_run (by decide +kernel)

def box27970_5_gram35 : Tree 12 := .split 9 0xa89385939183b083809163b998b352b391b3 1 11 (77427599344693) box27970_5_gram36 box27970_5_gram37
private theorem box27970_5_gram35_checked : box27970_5_gram35.checkToFrom row27970Orientation.signs (fun _ => false) box27970_5_gram31_right = true :=
  Tree.checkToFrom_split_eq box27970_5_gram35_run box27970_5_gram35_left_eq box27970_5_gram35_right_eq box27970_5_gram36_checked box27970_5_gram37_checked

def box27970_5_gram31 : Tree 12 := .split 3 0x75b471b4b451 3 11 (-124366766885004) box27970_5_gram32 box27970_5_gram35
private theorem box27970_5_gram31_checked : box27970_5_gram31.checkToFrom row27970Orientation.signs (fun _ => false) box27970_5_gram30_left = true :=
  Tree.checkToFrom_split_eq box27970_5_gram31_run box27970_5_gram31_left_eq box27970_5_gram31_right_eq box27970_5_gram32_checked box27970_5_gram35_checked

private def box27970_5_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_5_gram30_right.bind (run row27970Orientation.signs 32 0xa062a2b0ba9060b9b2a6ba74ba9396839083a253a05360b2a0625341b0415041b031403152b03270a74060b973b843b8a395a09580b4b274b154705498b3968390835273a25360b284b143b1b7815271b451b7417541b34173415341b0415041b031403152b063b943b896b475b463b471b480b4b274b15484b143b150b1b781b451b051b031))).map Grid.toRows)
private def box27970_5_gram38_run0 : Option (Grid 12) := box27970_5_gram38_run0Rows.map Grid.ofRows
private theorem box27970_5_gram38_run0_eq : (box27970_5_gram30_right.bind (run row27970Orientation.signs 32 0xa062a2b0ba9060b9b2a6ba74ba9396839083a253a05360b2a0625341b0415041b031403152b03270a74060b973b843b8a395a09580b4b274b154705498b3968390835273a25360b284b143b1b7815271b451b7417541b34173415341b0415041b031403152b063b943b896b475b463b471b480b4b274b15484b143b150b1b781b451b051b031)) = box27970_5_gram38_run0 := by decide +kernel

private def box27970_5_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_5_gram38_run0.bind (run row27970Orientation.signs 32 0xa062a2b0ba9060b9b2a6ba74ba9396839083a253a05360b2a0625341b0415041b031403152b03270a74060b973b843b8a395a09580b4b274b154705498b3968390835273a253))).map Grid.toRows)
private def box27970_5_gram38_run32 : Option (Grid 12) := box27970_5_gram38_run32Rows.map Grid.ofRows
private theorem box27970_5_gram38_run32_eq : (box27970_5_gram38_run0.bind (run row27970Orientation.signs 32 0xa062a2b0ba9060b9b2a6ba74ba9396839083a253a05360b2a0625341b0415041b031403152b03270a74060b973b843b8a395a09580b4b274b154705498b3968390835273a253)) = box27970_5_gram38_run32 := by decide +kernel

private def box27970_5_gram38_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_5_gram38_run32.bind (run row27970Orientation.signs 3 0xa062a2b0ba90))).map Grid.toRows)
private def box27970_5_gram38_run64 : Option (Grid 12) := box27970_5_gram38_run64Rows.map Grid.ofRows
private theorem box27970_5_gram38_run64_eq : (box27970_5_gram38_run32.bind (run row27970Orientation.signs 3 0xa062a2b0ba90)) = box27970_5_gram38_run64 := by decide +kernel

private theorem box27970_5_gram38_run : box27970_5_gram30_right.bind (run row27970Orientation.signs 67 0xa062a2b0ba9060b9b2a6ba74ba9396839083a253a05360b2a0625341b0415041b031403152b03270a74060b973b843b8a395a09580b4b274b154705498b3968390835273a25360b284b143b1b7815271b451b7417541b34173415341b0415041b031403152b063b943b896b475b463b471b480b4b274b15484b143b150b1b781b451b051b031) = box27970_5_gram38_run64 :=
  run_from_eq row27970Orientation.signs 32 35 0xa062a2b0ba9060b9b2a6ba74ba9396839083a253a05360b2a0625341b0415041b031403152b03270a74060b973b843b8a395a09580b4b274b154705498b3968390835273a25360b284b143b1b7815271b451b7417541b34173415341b0415041b031403152b063b943b896b475b463b471b480b4b274b15484b143b150b1b781b451b051b031 box27970_5_gram38_run0_eq (run_from_eq row27970Orientation.signs 32 3 0xa062a2b0ba9060b9b2a6ba74ba9396839083a253a05360b2a0625341b0415041b031403152b03270a74060b973b843b8a395a09580b4b274b154705498b3968390835273a253 box27970_5_gram38_run32_eq (box27970_5_gram38_run64_eq))

def box27970_5_gram38 : Tree 12 := .close 67 0xa062a2b0ba9060b9b2a6ba74ba9396839083a253a05360b2a0625341b0415041b031403152b03270a74060b973b843b8a395a09580b4b274b154705498b3968390835273a25360b284b143b1b7815271b451b7417541b34173415341b0415041b031403152b063b943b896b475b463b471b480b4b274b15484b143b150b1b781b451b051b031
private theorem box27970_5_gram38_checked : box27970_5_gram38.checkToFrom row27970Orientation.signs (fun _ => false) box27970_5_gram30_right = true :=
  Tree.checkToFrom_close_eq box27970_5_gram38_run (by decide +kernel)

def box27970_5_gram30 : Tree 12 := .split 1 0x98b3 1 11 (89116408366095) box27970_5_gram31 box27970_5_gram38
private theorem box27970_5_gram30_checked : box27970_5_gram30.checkToFrom row27970Orientation.signs (fun _ => false) box27970_5_gram28_right = true :=
  Tree.checkToFrom_split_eq box27970_5_gram30_run box27970_5_gram30_left_eq box27970_5_gram30_right_eq box27970_5_gram31_checked box27970_5_gram38_checked

def box27970_5_gram28 : Tree 12 := .split 6 0xb34143b8b34184b1b781b451 3 11 (-136239507361109) box27970_5_gram29 box27970_5_gram30
theorem box27970_5_gram28_checked : box27970_5_gram28.checkToFrom row27970Orientation.signs (fun _ => false) box27970_5_gram2_right = true :=
  Tree.checkToFrom_split_eq box27970_5_gram28_run box27970_5_gram28_left_eq box27970_5_gram28_right_eq box27970_5_gram29_checked box27970_5_gram30_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
