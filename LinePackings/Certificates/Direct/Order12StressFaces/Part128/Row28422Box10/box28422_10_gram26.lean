module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part128.Row28422Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part128.Row28422Box10.Bounds

/-! # Gram checks for row 28422 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box28422_10_gram26_run : box28422_10_gram6_right.bind (run row28422Orientation.signs 0 0x0) = box28422_10_gram6_right :=
  run_from_zero row28422Orientation.signs 0 box28422_10_gram6_right

private def box28422_10_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_10_gram6_right 0 0 0 7 (161990188302143) false).map Grid.toRows)
private def box28422_10_gram26_left : Option (Grid 12) := box28422_10_gram26_leftRows.map Grid.ofRows
private theorem box28422_10_gram26_left_eq : splitChild? row28422Orientation.signs box28422_10_gram6_right 0 0 0 7 (161990188302143) false = box28422_10_gram26_left := by decide +kernel

private def box28422_10_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_10_gram6_right 0 0 0 7 (161990188302143) true).map Grid.toRows)
private def box28422_10_gram26_right : Option (Grid 12) := box28422_10_gram26_rightRows.map Grid.ofRows
private theorem box28422_10_gram26_right_eq : splitChild? row28422Orientation.signs box28422_10_gram6_right 0 0 0 7 (161990188302143) true = box28422_10_gram26_right := by decide +kernel

private def box28422_10_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_10_gram26_left.bind (run row28422Orientation.signs 1 0x9783))).map Grid.toRows)
private def box28422_10_gram27_run0 : Option (Grid 12) := box28422_10_gram27_run0Rows.map Grid.ofRows
private theorem box28422_10_gram27_run0_eq : (box28422_10_gram26_left.bind (run row28422Orientation.signs 1 0x9783)) = box28422_10_gram27_run0 := by decide +kernel

private theorem box28422_10_gram27_run : box28422_10_gram26_left.bind (run row28422Orientation.signs 1 0x9783) = box28422_10_gram27_run0 :=
  box28422_10_gram27_run0_eq

private def box28422_10_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_10_gram27_run0 0 0 4 7 (-70267208676881) false).map Grid.toRows)
private def box28422_10_gram27_left : Option (Grid 12) := box28422_10_gram27_leftRows.map Grid.ofRows
private theorem box28422_10_gram27_left_eq : splitChild? row28422Orientation.signs box28422_10_gram27_run0 0 0 4 7 (-70267208676881) false = box28422_10_gram27_left := by decide +kernel

private def box28422_10_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_10_gram27_run0 0 0 4 7 (-70267208676881) true).map Grid.toRows)
private def box28422_10_gram27_right : Option (Grid 12) := box28422_10_gram27_rightRows.map Grid.ofRows
private theorem box28422_10_gram27_right_eq : splitChild? row28422Orientation.signs box28422_10_gram27_run0 0 0 4 7 (-70267208676881) true = box28422_10_gram27_right := by decide +kernel

private def box28422_10_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_10_gram27_left.bind (run row28422Orientation.signs 32 0xa1b5b192ba91b98192819871b261b92197a0ba90a190719021909270a94070a982a76197a097b2969276b1a571848493819397819871b9a097a074a0ba90a29071909270a940762071a970a960a9a697a0979276a694b084a893849364938193b062978198718271b45197a0a19071906190a940a34063a970a960a9a097a6946493769254a1a0919781b4819871a19071909270a940a097b1a5a190a940a09771a46390a190a940a097a0879276a8936094a974a697649797a49740))).map Grid.toRows)
private def box28422_10_gram28_run0 : Option (Grid 12) := box28422_10_gram28_run0Rows.map Grid.ofRows
private theorem box28422_10_gram28_run0_eq : (box28422_10_gram27_left.bind (run row28422Orientation.signs 32 0xa1b5b192ba91b98192819871b261b92197a0ba90a190719021909270a94070a982a76197a097b2969276b1a571848493819397819871b9a097a074a0ba90a29071909270a940762071a970a960a9a697a0979276a694b084a893849364938193b062978198718271b45197a0a19071906190a940a34063a970a960a9a097a6946493769254a1a0919781b4819871a19071909270a940a097b1a5a190a940a09771a46390a190a940a097a0879276a8936094a974a697649797a49740)) = box28422_10_gram28_run0 := by decide +kernel

private def box28422_10_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_10_gram28_run0.bind (run row28422Orientation.signs 32 0xa1b5b192ba91b98192819871b261b92197a0ba90a190719021909270a94070a982a76197a097b2969276b1a571848493819397819871b9a097a074a0ba90a29071909270a940762071a970a960a9a697a0979276a694b084a893849364938193b062978198718271b45197a0a19071906190a940a34063a970a960a9))).map Grid.toRows)
private def box28422_10_gram28_run32 : Option (Grid 12) := box28422_10_gram28_run32Rows.map Grid.ofRows
private theorem box28422_10_gram28_run32_eq : (box28422_10_gram28_run0.bind (run row28422Orientation.signs 32 0xa1b5b192ba91b98192819871b261b92197a0ba90a190719021909270a94070a982a76197a097b2969276b1a571848493819397819871b9a097a074a0ba90a29071909270a940762071a970a960a9a697a0979276a694b084a893849364938193b062978198718271b45197a0a19071906190a940a34063a970a960a9)) = box28422_10_gram28_run32 := by decide +kernel

private def box28422_10_gram28_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_10_gram28_run32.bind (run row28422Orientation.signs 30 0xa1b5b192ba91b98192819871b261b92197a0ba90a190719021909270a94070a982a76197a097b2969276b1a571848493819397819871b9a097a074a0))).map Grid.toRows)
private def box28422_10_gram28_run64 : Option (Grid 12) := box28422_10_gram28_run64Rows.map Grid.ofRows
private theorem box28422_10_gram28_run64_eq : (box28422_10_gram28_run32.bind (run row28422Orientation.signs 30 0xa1b5b192ba91b98192819871b261b92197a0ba90a190719021909270a94070a982a76197a097b2969276b1a571848493819397819871b9a097a074a0)) = box28422_10_gram28_run64 := by decide +kernel

private theorem box28422_10_gram28_run : box28422_10_gram27_left.bind (run row28422Orientation.signs 94 0xa1b5b192ba91b98192819871b261b92197a0ba90a190719021909270a94070a982a76197a097b2969276b1a571848493819397819871b9a097a074a0ba90a29071909270a940762071a970a960a9a697a0979276a694b084a893849364938193b062978198718271b45197a0a19071906190a940a34063a970a960a9a097a6946493769254a1a0919781b4819871a19071909270a940a097b1a5a190a940a09771a46390a190a940a097a0879276a8936094a974a697649797a49740) = box28422_10_gram28_run64 :=
  run_from_eq row28422Orientation.signs 32 62 0xa1b5b192ba91b98192819871b261b92197a0ba90a190719021909270a94070a982a76197a097b2969276b1a571848493819397819871b9a097a074a0ba90a29071909270a940762071a970a960a9a697a0979276a694b084a893849364938193b062978198718271b45197a0a19071906190a940a34063a970a960a9a097a6946493769254a1a0919781b4819871a19071909270a940a097b1a5a190a940a09771a46390a190a940a097a0879276a8936094a974a697649797a49740 box28422_10_gram28_run0_eq (run_from_eq row28422Orientation.signs 32 30 0xa1b5b192ba91b98192819871b261b92197a0ba90a190719021909270a94070a982a76197a097b2969276b1a571848493819397819871b9a097a074a0ba90a29071909270a940762071a970a960a9a697a0979276a694b084a893849364938193b062978198718271b45197a0a19071906190a940a34063a970a960a9 box28422_10_gram28_run32_eq (box28422_10_gram28_run64_eq))

def box28422_10_gram28 : Tree 12 := .close 94 0xa1b5b192ba91b98192819871b261b92197a0ba90a190719021909270a94070a982a76197a097b2969276b1a571848493819397819871b9a097a074a0ba90a29071909270a940762071a970a960a9a697a0979276a694b084a893849364938193b062978198718271b45197a0a19071906190a940a34063a970a960a9a097a6946493769254a1a0919781b4819871a19071909270a940a097b1a5a190a940a09771a46390a190a940a097a0879276a8936094a974a697649797a49740
private theorem box28422_10_gram28_checked : box28422_10_gram28.checkToFrom row28422Orientation.signs (fun _ => false) box28422_10_gram27_left = true :=
  Tree.checkToFrom_close_eq box28422_10_gram28_run (by decide +kernel)

private def box28422_10_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_10_gram27_right.bind (run row28422Orientation.signs 3 0x807480438470))).map Grid.toRows)
private def box28422_10_gram29_run0 : Option (Grid 12) := box28422_10_gram29_run0Rows.map Grid.ofRows
private theorem box28422_10_gram29_run0_eq : (box28422_10_gram27_right.bind (run row28422Orientation.signs 3 0x807480438470)) = box28422_10_gram29_run0 := by decide +kernel

private theorem box28422_10_gram29_run : box28422_10_gram27_right.bind (run row28422Orientation.signs 3 0x807480438470) = box28422_10_gram29_run0 :=
  box28422_10_gram29_run0_eq

def box28422_10_gram29 : Tree 12 := .close 3 0x807480438470
private theorem box28422_10_gram29_checked : box28422_10_gram29.checkToFrom row28422Orientation.signs (fun _ => false) box28422_10_gram27_right = true :=
  Tree.checkToFrom_close_eq box28422_10_gram29_run (by decide +kernel)

def box28422_10_gram27 : Tree 12 := .split 1 0x9783 4 7 (-70267208676881) box28422_10_gram28 box28422_10_gram29
private theorem box28422_10_gram27_checked : box28422_10_gram27.checkToFrom row28422Orientation.signs (fun _ => false) box28422_10_gram26_left = true :=
  Tree.checkToFrom_split_eq box28422_10_gram27_run box28422_10_gram27_left_eq box28422_10_gram27_right_eq box28422_10_gram28_checked box28422_10_gram29_checked

private def box28422_10_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_10_gram26_right.bind (run row28422Orientation.signs 8 0x97817190978171909781719097407120))).map Grid.toRows)
private def box28422_10_gram30_run0 : Option (Grid 12) := box28422_10_gram30_run0Rows.map Grid.ofRows
private theorem box28422_10_gram30_run0_eq : (box28422_10_gram26_right.bind (run row28422Orientation.signs 8 0x97817190978171909781719097407120)) = box28422_10_gram30_run0 := by decide +kernel

private theorem box28422_10_gram30_run : box28422_10_gram26_right.bind (run row28422Orientation.signs 8 0x97817190978171909781719097407120) = box28422_10_gram30_run0 :=
  box28422_10_gram30_run0_eq

private def box28422_10_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_10_gram30_run0 0 0 4 7 (-70267208676881) false).map Grid.toRows)
private def box28422_10_gram30_left : Option (Grid 12) := box28422_10_gram30_leftRows.map Grid.ofRows
private theorem box28422_10_gram30_left_eq : splitChild? row28422Orientation.signs box28422_10_gram30_run0 0 0 4 7 (-70267208676881) false = box28422_10_gram30_left := by decide +kernel

private def box28422_10_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_10_gram30_run0 0 0 4 7 (-70267208676881) true).map Grid.toRows)
private def box28422_10_gram30_right : Option (Grid 12) := box28422_10_gram30_rightRows.map Grid.ofRows
private theorem box28422_10_gram30_right_eq : splitChild? row28422Orientation.signs box28422_10_gram30_run0 0 0 4 7 (-70267208676881) true = box28422_10_gram30_right := by decide +kernel

private theorem box28422_10_gram31_run : box28422_10_gram30_left.bind (run row28422Orientation.signs 0 0x0) = box28422_10_gram30_left :=
  run_from_zero row28422Orientation.signs 0 box28422_10_gram30_left

private def box28422_10_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_10_gram30_left 0 0 0 7 (184920933208458) false).map Grid.toRows)
private def box28422_10_gram31_left : Option (Grid 12) := box28422_10_gram31_leftRows.map Grid.ofRows
private theorem box28422_10_gram31_left_eq : splitChild? row28422Orientation.signs box28422_10_gram30_left 0 0 0 7 (184920933208458) false = box28422_10_gram31_left := by decide +kernel

private def box28422_10_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_10_gram30_left 0 0 0 7 (184920933208458) true).map Grid.toRows)
private def box28422_10_gram31_right : Option (Grid 12) := box28422_10_gram31_rightRows.map Grid.ofRows
private theorem box28422_10_gram31_right_eq : splitChild? row28422Orientation.signs box28422_10_gram30_left 0 0 0 7 (184920933208458) true = box28422_10_gram31_right := by decide +kernel

private def box28422_10_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_10_gram31_left.bind (run row28422Orientation.signs 32 0x63a960a96197b1a5a6536072ba906490a940764063a960a9a097b08450a3a6536072b4516490a9407640a34063a960a9a097b496b1a5a653607254a1ba906490a190a9407640a34063a960a9a697a097b08465a36072b451a6906490a9407640a097b496a6946072b06254a16490a190a940762060a9a69764936193607263a9a097a6946493978198717190a940762063a960a9a097a6946493a94063a9a697a097a69464936072a09197816390a1907190a940a097b1a57692607297819871a19071909270a940a097a940a0979276a974769297819871719092709740))).map Grid.toRows)
private def box28422_10_gram32_run0 : Option (Grid 12) := box28422_10_gram32_run0Rows.map Grid.ofRows
private theorem box28422_10_gram32_run0_eq : (box28422_10_gram31_left.bind (run row28422Orientation.signs 32 0x63a960a96197b1a5a6536072ba906490a940764063a960a9a097b08450a3a6536072b4516490a9407640a34063a960a9a097b496b1a5a653607254a1ba906490a190a9407640a34063a960a9a697a097b08465a36072b451a6906490a9407640a097b496a6946072b06254a16490a190a940762060a9a69764936193607263a9a097a6946493978198717190a940762063a960a9a097a6946493a94063a9a697a097a69464936072a09197816390a1907190a940a097b1a57692607297819871a19071909270a940a097a940a0979276a974769297819871719092709740)) = box28422_10_gram32_run0 := by decide +kernel

private def box28422_10_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_10_gram32_run0.bind (run row28422Orientation.signs 32 0x63a960a96197b1a5a6536072ba906490a940764063a960a9a097b08450a3a6536072b4516490a9407640a34063a960a9a097b496b1a5a653607254a1ba906490a190a9407640a34063a960a9a697a097b08465a36072b451a6906490a9407640a097b496a6946072b06254a16490a190a940762060a9a69764936193607263a9a097a6946493978198717190a940762063a960a9a097a6946493a94063a9))).map Grid.toRows)
private def box28422_10_gram32_run32 : Option (Grid 12) := box28422_10_gram32_run32Rows.map Grid.ofRows
private theorem box28422_10_gram32_run32_eq : (box28422_10_gram32_run0.bind (run row28422Orientation.signs 32 0x63a960a96197b1a5a6536072ba906490a940764063a960a9a097b08450a3a6536072b4516490a9407640a34063a960a9a097b496b1a5a653607254a1ba906490a190a9407640a34063a960a9a697a097b08465a36072b451a6906490a9407640a097b496a6946072b06254a16490a190a940762060a9a69764936193607263a9a097a6946493978198717190a940762063a960a9a097a6946493a94063a9)) = box28422_10_gram32_run32 := by decide +kernel

private def box28422_10_gram32_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_10_gram32_run32.bind (run row28422Orientation.signs 32 0x63a960a96197b1a5a6536072ba906490a940764063a960a9a097b08450a3a6536072b4516490a9407640a34063a960a9a097b496b1a5a653607254a1ba906490a190a9407640a34063a960a9a697a097b08465a36072b451a6906490a940))).map Grid.toRows)
private def box28422_10_gram32_run64 : Option (Grid 12) := box28422_10_gram32_run64Rows.map Grid.ofRows
private theorem box28422_10_gram32_run64_eq : (box28422_10_gram32_run32.bind (run row28422Orientation.signs 32 0x63a960a96197b1a5a6536072ba906490a940764063a960a9a097b08450a3a6536072b4516490a9407640a34063a960a9a097b496b1a5a653607254a1ba906490a190a9407640a34063a960a9a697a097b08465a36072b451a6906490a940)) = box28422_10_gram32_run64 := by decide +kernel

private def box28422_10_gram32_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_10_gram32_run64.bind (run row28422Orientation.signs 15 0x63a960a96197b1a5a6536072ba906490a940764063a960a9a097b08450a3))).map Grid.toRows)
private def box28422_10_gram32_run96 : Option (Grid 12) := box28422_10_gram32_run96Rows.map Grid.ofRows
private theorem box28422_10_gram32_run96_eq : (box28422_10_gram32_run64.bind (run row28422Orientation.signs 15 0x63a960a96197b1a5a6536072ba906490a940764063a960a9a097b08450a3)) = box28422_10_gram32_run96 := by decide +kernel

private theorem box28422_10_gram32_run : box28422_10_gram31_left.bind (run row28422Orientation.signs 111 0x63a960a96197b1a5a6536072ba906490a940764063a960a9a097b08450a3a6536072b4516490a9407640a34063a960a9a097b496b1a5a653607254a1ba906490a190a9407640a34063a960a9a697a097b08465a36072b451a6906490a9407640a097b496a6946072b06254a16490a190a940762060a9a69764936193607263a9a097a6946493978198717190a940762063a960a9a097a6946493a94063a9a697a097a69464936072a09197816390a1907190a940a097b1a57692607297819871a19071909270a940a097a940a0979276a974769297819871719092709740) = box28422_10_gram32_run96 :=
  run_from_eq row28422Orientation.signs 32 79 0x63a960a96197b1a5a6536072ba906490a940764063a960a9a097b08450a3a6536072b4516490a9407640a34063a960a9a097b496b1a5a653607254a1ba906490a190a9407640a34063a960a9a697a097b08465a36072b451a6906490a9407640a097b496a6946072b06254a16490a190a940762060a9a69764936193607263a9a097a6946493978198717190a940762063a960a9a097a6946493a94063a9a697a097a69464936072a09197816390a1907190a940a097b1a57692607297819871a19071909270a940a097a940a0979276a974769297819871719092709740 box28422_10_gram32_run0_eq (run_from_eq row28422Orientation.signs 32 47 0x63a960a96197b1a5a6536072ba906490a940764063a960a9a097b08450a3a6536072b4516490a9407640a34063a960a9a097b496b1a5a653607254a1ba906490a190a9407640a34063a960a9a697a097b08465a36072b451a6906490a9407640a097b496a6946072b06254a16490a190a940762060a9a69764936193607263a9a097a6946493978198717190a940762063a960a9a097a6946493a94063a9 box28422_10_gram32_run32_eq (run_from_eq row28422Orientation.signs 32 15 0x63a960a96197b1a5a6536072ba906490a940764063a960a9a097b08450a3a6536072b4516490a9407640a34063a960a9a097b496b1a5a653607254a1ba906490a190a9407640a34063a960a9a697a097b08465a36072b451a6906490a940 box28422_10_gram32_run64_eq (box28422_10_gram32_run96_eq)))

private def box28422_10_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_10_gram32_run96 0 0 4 7 (-93197953583197) false).map Grid.toRows)
private def box28422_10_gram32_left : Option (Grid 12) := box28422_10_gram32_leftRows.map Grid.ofRows
private theorem box28422_10_gram32_left_eq : splitChild? row28422Orientation.signs box28422_10_gram32_run96 0 0 4 7 (-93197953583197) false = box28422_10_gram32_left := by decide +kernel

private def box28422_10_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_10_gram32_run96 0 0 4 7 (-93197953583197) true).map Grid.toRows)
private def box28422_10_gram32_right : Option (Grid 12) := box28422_10_gram32_rightRows.map Grid.ofRows
private theorem box28422_10_gram32_right_eq : splitChild? row28422Orientation.signs box28422_10_gram32_run96 0 0 4 7 (-93197953583197) true = box28422_10_gram32_right := by decide +kernel

private def box28422_10_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_10_gram32_left.bind (run row28422Orientation.signs 32 0x50a9a09795b665a3a653a05353915091b9a0a6909760a940a3407620951063a960a950a9a09795b697a465a3a6536072b062b971b0615041a6907190619097407640a340))).map Grid.toRows)
private def box28422_10_gram33_run0 : Option (Grid 12) := box28422_10_gram33_run0Rows.map Grid.ofRows
private theorem box28422_10_gram33_run0_eq : (box28422_10_gram32_left.bind (run row28422Orientation.signs 32 0x50a9a09795b665a3a653a05353915091b9a0a6909760a940a3407620951063a960a950a9a09795b697a465a3a6536072b062b971b0615041a6907190619097407640a340)) = box28422_10_gram33_run0 := by decide +kernel

private def box28422_10_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_10_gram33_run0.bind (run row28422Orientation.signs 2 0x50a9a097))).map Grid.toRows)
private def box28422_10_gram33_run32 : Option (Grid 12) := box28422_10_gram33_run32Rows.map Grid.ofRows
private theorem box28422_10_gram33_run32_eq : (box28422_10_gram33_run0.bind (run row28422Orientation.signs 2 0x50a9a097)) = box28422_10_gram33_run32 := by decide +kernel

private theorem box28422_10_gram33_run : box28422_10_gram32_left.bind (run row28422Orientation.signs 34 0x50a9a09795b665a3a653a05353915091b9a0a6909760a940a3407620951063a960a950a9a09795b697a465a3a6536072b062b971b0615041a6907190619097407640a340) = box28422_10_gram33_run32 :=
  run_from_eq row28422Orientation.signs 32 2 0x50a9a09795b665a3a653a05353915091b9a0a6909760a940a3407620951063a960a950a9a09795b697a465a3a6536072b062b971b0615041a6907190619097407640a340 box28422_10_gram33_run0_eq (box28422_10_gram33_run32_eq)

def box28422_10_gram33 : Tree 12 := .close 34 0x50a9a09795b665a3a653a05353915091b9a0a6909760a940a3407620951063a960a950a9a09795b697a465a3a6536072b062b971b0615041a6907190619097407640a340
private theorem box28422_10_gram33_checked : box28422_10_gram33.checkToFrom row28422Orientation.signs (fun _ => false) box28422_10_gram32_left = true :=
  Tree.checkToFrom_close_eq box28422_10_gram33_run (by decide +kernel)

private def box28422_10_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_10_gram32_right.bind (run row28422Orientation.signs 8 0x62909260609792766072769097407640))).map Grid.toRows)
private def box28422_10_gram34_run0 : Option (Grid 12) := box28422_10_gram34_run0Rows.map Grid.ofRows
private theorem box28422_10_gram34_run0_eq : (box28422_10_gram32_right.bind (run row28422Orientation.signs 8 0x62909260609792766072769097407640)) = box28422_10_gram34_run0 := by decide +kernel

private theorem box28422_10_gram34_run : box28422_10_gram32_right.bind (run row28422Orientation.signs 8 0x62909260609792766072769097407640) = box28422_10_gram34_run0 :=
  box28422_10_gram34_run0_eq

def box28422_10_gram34 : Tree 12 := .close 8 0x62909260609792766072769097407640
private theorem box28422_10_gram34_checked : box28422_10_gram34.checkToFrom row28422Orientation.signs (fun _ => false) box28422_10_gram32_right = true :=
  Tree.checkToFrom_close_eq box28422_10_gram34_run (by decide +kernel)

def box28422_10_gram32 : Tree 12 := .split 111 0x63a960a96197b1a5a6536072ba906490a940764063a960a9a097b08450a3a6536072b4516490a9407640a34063a960a9a097b496b1a5a653607254a1ba906490a190a9407640a34063a960a9a697a097b08465a36072b451a6906490a9407640a097b496a6946072b06254a16490a190a940762060a9a69764936193607263a9a097a6946493978198717190a940762063a960a9a097a6946493a94063a9a697a097a69464936072a09197816390a1907190a940a097b1a57692607297819871a19071909270a940a097a940a0979276a974769297819871719092709740 4 7 (-93197953583197) box28422_10_gram33 box28422_10_gram34
private theorem box28422_10_gram32_checked : box28422_10_gram32.checkToFrom row28422Orientation.signs (fun _ => false) box28422_10_gram31_left = true :=
  Tree.checkToFrom_split_eq box28422_10_gram32_run box28422_10_gram32_left_eq box28422_10_gram32_right_eq box28422_10_gram33_checked box28422_10_gram34_checked

private def box28422_10_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_10_gram31_right.bind (run row28422Orientation.signs 23 0xa097a940a097a940a097a940a097a940a097a940a0976390a940a097a940a097a940a097a9744290927097407320))).map Grid.toRows)
private def box28422_10_gram35_run0 : Option (Grid 12) := box28422_10_gram35_run0Rows.map Grid.ofRows
private theorem box28422_10_gram35_run0_eq : (box28422_10_gram31_right.bind (run row28422Orientation.signs 23 0xa097a940a097a940a097a940a097a940a097a940a0976390a940a097a940a097a940a097a9744290927097407320)) = box28422_10_gram35_run0 := by decide +kernel

private theorem box28422_10_gram35_run : box28422_10_gram31_right.bind (run row28422Orientation.signs 23 0xa097a940a097a940a097a940a097a940a097a940a0976390a940a097a940a097a940a097a9744290927097407320) = box28422_10_gram35_run0 :=
  box28422_10_gram35_run0_eq

private def box28422_10_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_10_gram35_run0 0 0 4 7 (-93197953583197) false).map Grid.toRows)
private def box28422_10_gram35_left : Option (Grid 12) := box28422_10_gram35_leftRows.map Grid.ofRows
private theorem box28422_10_gram35_left_eq : splitChild? row28422Orientation.signs box28422_10_gram35_run0 0 0 4 7 (-93197953583197) false = box28422_10_gram35_left := by decide +kernel

private def box28422_10_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_10_gram35_run0 0 0 4 7 (-93197953583197) true).map Grid.toRows)
private def box28422_10_gram35_right : Option (Grid 12) := box28422_10_gram35_rightRows.map Grid.ofRows
private theorem box28422_10_gram35_right_eq : splitChild? row28422Orientation.signs box28422_10_gram35_run0 0 0 4 7 (-93197953583197) true = box28422_10_gram35_right := by decide +kernel

private def box28422_10_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_10_gram35_left.bind (run row28422Orientation.signs 8 0xa940a07442312130a097327097407340))).map Grid.toRows)
private def box28422_10_gram36_run0 : Option (Grid 12) := box28422_10_gram36_run0Rows.map Grid.ofRows
private theorem box28422_10_gram36_run0_eq : (box28422_10_gram35_left.bind (run row28422Orientation.signs 8 0xa940a07442312130a097327097407340)) = box28422_10_gram36_run0 := by decide +kernel

private theorem box28422_10_gram36_run : box28422_10_gram35_left.bind (run row28422Orientation.signs 8 0xa940a07442312130a097327097407340) = box28422_10_gram36_run0 :=
  box28422_10_gram36_run0_eq

private def box28422_10_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_10_gram36_run0 0 0 0 7 (196386305661616) false).map Grid.toRows)
private def box28422_10_gram36_left : Option (Grid 12) := box28422_10_gram36_leftRows.map Grid.ofRows
private theorem box28422_10_gram36_left_eq : splitChild? row28422Orientation.signs box28422_10_gram36_run0 0 0 0 7 (196386305661616) false = box28422_10_gram36_left := by decide +kernel

private def box28422_10_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_10_gram36_run0 0 0 0 7 (196386305661616) true).map Grid.toRows)
private def box28422_10_gram36_right : Option (Grid 12) := box28422_10_gram36_rightRows.map Grid.ofRows
private theorem box28422_10_gram36_right_eq : splitChild? row28422Orientation.signs box28422_10_gram36_run0 0 0 0 7 (196386305661616) true = box28422_10_gram36_right := by decide +kernel

private def box28422_10_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_10_gram36_left.bind (run row28422Orientation.signs 32 0xa1b5ba65a16565a3a653a341ba90a690a94063a9a16565a3a6536072b062b061a690769063a96197a0976097b1a565a360727632ba90a690a1906190a940a34063a9a697a0976072b0627642a9406497a0976097b0847692b432b471719092704270327097407340))).map Grid.toRows)
private def box28422_10_gram37_run0 : Option (Grid 12) := box28422_10_gram37_run0Rows.map Grid.ofRows
private theorem box28422_10_gram37_run0_eq : (box28422_10_gram36_left.bind (run row28422Orientation.signs 32 0xa1b5ba65a16565a3a653a341ba90a690a94063a9a16565a3a6536072b062b061a690769063a96197a0976097b1a565a360727632ba90a690a1906190a940a34063a9a697a0976072b0627642a9406497a0976097b0847692b432b471719092704270327097407340)) = box28422_10_gram37_run0 := by decide +kernel

private def box28422_10_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_10_gram37_run0.bind (run row28422Orientation.signs 20 0xa1b5ba65a16565a3a653a341ba90a690a94063a9a16565a3a6536072b062b061a690769063a96197))).map Grid.toRows)
private def box28422_10_gram37_run32 : Option (Grid 12) := box28422_10_gram37_run32Rows.map Grid.ofRows
private theorem box28422_10_gram37_run32_eq : (box28422_10_gram37_run0.bind (run row28422Orientation.signs 20 0xa1b5ba65a16565a3a653a341ba90a690a94063a9a16565a3a6536072b062b061a690769063a96197)) = box28422_10_gram37_run32 := by decide +kernel

private theorem box28422_10_gram37_run : box28422_10_gram36_left.bind (run row28422Orientation.signs 52 0xa1b5ba65a16565a3a653a341ba90a690a94063a9a16565a3a6536072b062b061a690769063a96197a0976097b1a565a360727632ba90a690a1906190a940a34063a9a697a0976072b0627642a9406497a0976097b0847692b432b471719092704270327097407340) = box28422_10_gram37_run32 :=
  run_from_eq row28422Orientation.signs 32 20 0xa1b5ba65a16565a3a653a341ba90a690a94063a9a16565a3a6536072b062b061a690769063a96197a0976097b1a565a360727632ba90a690a1906190a940a34063a9a697a0976072b0627642a9406497a0976097b0847692b432b471719092704270327097407340 box28422_10_gram37_run0_eq (box28422_10_gram37_run32_eq)

def box28422_10_gram37 : Tree 12 := .close 52 0xa1b5ba65a16565a3a653a341ba90a690a94063a9a16565a3a6536072b062b061a690769063a96197a0976097b1a565a360727632ba90a690a1906190a940a34063a9a697a0976072b0627642a9406497a0976097b0847692b432b471719092704270327097407340
private theorem box28422_10_gram37_checked : box28422_10_gram37.checkToFrom row28422Orientation.signs (fun _ => false) box28422_10_gram36_left = true :=
  Tree.checkToFrom_close_eq box28422_10_gram37_run (by decide +kernel)

private def box28422_10_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_10_gram36_right.bind (run row28422Orientation.signs 12 0xb051619064977692509195a3928392708270974071307320))).map Grid.toRows)
private def box28422_10_gram38_run0 : Option (Grid 12) := box28422_10_gram38_run0Rows.map Grid.ofRows
private theorem box28422_10_gram38_run0_eq : (box28422_10_gram36_right.bind (run row28422Orientation.signs 12 0xb051619064977692509195a3928392708270974071307320)) = box28422_10_gram38_run0 := by decide +kernel

private theorem box28422_10_gram38_run : box28422_10_gram36_right.bind (run row28422Orientation.signs 12 0xb051619064977692509195a3928392708270974071307320) = box28422_10_gram38_run0 :=
  box28422_10_gram38_run0_eq

private def box28422_10_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_10_gram38_run0 0 0 4 7 (-104663326036355) false).map Grid.toRows)
private def box28422_10_gram38_left : Option (Grid 12) := box28422_10_gram38_leftRows.map Grid.ofRows
private theorem box28422_10_gram38_left_eq : splitChild? row28422Orientation.signs box28422_10_gram38_run0 0 0 4 7 (-104663326036355) false = box28422_10_gram38_left := by decide +kernel

private def box28422_10_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_10_gram38_run0 0 0 4 7 (-104663326036355) true).map Grid.toRows)
private def box28422_10_gram38_right : Option (Grid 12) := box28422_10_gram38_rightRows.map Grid.ofRows
private theorem box28422_10_gram38_right_eq : splitChild? row28422Orientation.signs box28422_10_gram38_run0 0 0 4 7 (-104663326036355) true = box28422_10_gram38_right := by decide +kernel

private def box28422_10_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_10_gram38_left.bind (run row28422Orientation.signs 32 0x972171909720921021b821b6b2969276b1a5b9a0ba906197b06276326371b06161976097b1a5607276428271ba906490a190a940213064976097b084a0748493807360727642b4329871b471927042703270974073407140))).map Grid.toRows)
private def box28422_10_gram39_run0 : Option (Grid 12) := box28422_10_gram39_run0Rows.map Grid.ofRows
private theorem box28422_10_gram39_run0_eq : (box28422_10_gram38_left.bind (run row28422Orientation.signs 32 0x972171909720921021b821b6b2969276b1a5b9a0ba906197b06276326371b06161976097b1a5607276428271ba906490a190a940213064976097b084a0748493807360727642b4329871b471927042703270974073407140)) = box28422_10_gram39_run0 := by decide +kernel

private def box28422_10_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_10_gram39_run0.bind (run row28422Orientation.signs 12 0x972171909720921021b821b6b2969276b1a5b9a0ba906197))).map Grid.toRows)
private def box28422_10_gram39_run32 : Option (Grid 12) := box28422_10_gram39_run32Rows.map Grid.ofRows
private theorem box28422_10_gram39_run32_eq : (box28422_10_gram39_run0.bind (run row28422Orientation.signs 12 0x972171909720921021b821b6b2969276b1a5b9a0ba906197)) = box28422_10_gram39_run32 := by decide +kernel

private theorem box28422_10_gram39_run : box28422_10_gram38_left.bind (run row28422Orientation.signs 44 0x972171909720921021b821b6b2969276b1a5b9a0ba906197b06276326371b06161976097b1a5607276428271ba906490a190a940213064976097b084a0748493807360727642b4329871b471927042703270974073407140) = box28422_10_gram39_run32 :=
  run_from_eq row28422Orientation.signs 32 12 0x972171909720921021b821b6b2969276b1a5b9a0ba906197b06276326371b06161976097b1a5607276428271ba906490a190a940213064976097b084a0748493807360727642b4329871b471927042703270974073407140 box28422_10_gram39_run0_eq (box28422_10_gram39_run32_eq)

def box28422_10_gram39 : Tree 12 := .close 44 0x972171909720921021b821b6b2969276b1a5b9a0ba906197b06276326371b06161976097b1a5607276428271ba906490a190a940213064976097b084a0748493807360727642b4329871b471927042703270974073407140
private theorem box28422_10_gram39_checked : box28422_10_gram39.checkToFrom row28422Orientation.signs (fun _ => false) box28422_10_gram38_left = true :=
  Tree.checkToFrom_close_eq box28422_10_gram39_run (by decide +kernel)

private def box28422_10_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_10_gram38_right.bind (run row28422Orientation.signs 28 0x109661a565a3a651a690a19063976197a09765a36072a6907690a940a6976397a097607276426490a940a074607276427190427097407340))).map Grid.toRows)
private def box28422_10_gram40_run0 : Option (Grid 12) := box28422_10_gram40_run0Rows.map Grid.ofRows
private theorem box28422_10_gram40_run0_eq : (box28422_10_gram38_right.bind (run row28422Orientation.signs 28 0x109661a565a3a651a690a19063976197a09765a36072a6907690a940a6976397a097607276426490a940a074607276427190427097407340)) = box28422_10_gram40_run0 := by decide +kernel

private theorem box28422_10_gram40_run : box28422_10_gram38_right.bind (run row28422Orientation.signs 28 0x109661a565a3a651a690a19063976197a09765a36072a6907690a940a6976397a097607276426490a940a074607276427190427097407340) = box28422_10_gram40_run0 :=
  box28422_10_gram40_run0_eq

def box28422_10_gram40 : Tree 12 := .close 28 0x109661a565a3a651a690a19063976197a09765a36072a6907690a940a6976397a097607276426490a940a074607276427190427097407340
private theorem box28422_10_gram40_checked : box28422_10_gram40.checkToFrom row28422Orientation.signs (fun _ => false) box28422_10_gram38_right = true :=
  Tree.checkToFrom_close_eq box28422_10_gram40_run (by decide +kernel)

def box28422_10_gram38 : Tree 12 := .split 12 0xb051619064977692509195a3928392708270974071307320 4 7 (-104663326036355) box28422_10_gram39 box28422_10_gram40
private theorem box28422_10_gram38_checked : box28422_10_gram38.checkToFrom row28422Orientation.signs (fun _ => false) box28422_10_gram36_right = true :=
  Tree.checkToFrom_split_eq box28422_10_gram38_run box28422_10_gram38_left_eq box28422_10_gram38_right_eq box28422_10_gram39_checked box28422_10_gram40_checked

def box28422_10_gram36 : Tree 12 := .split 8 0xa940a07442312130a097327097407340 0 7 (196386305661616) box28422_10_gram37 box28422_10_gram38
private theorem box28422_10_gram36_checked : box28422_10_gram36.checkToFrom row28422Orientation.signs (fun _ => false) box28422_10_gram35_left = true :=
  Tree.checkToFrom_split_eq box28422_10_gram36_run box28422_10_gram36_left_eq box28422_10_gram36_right_eq box28422_10_gram37_checked box28422_10_gram38_checked

private def box28422_10_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_10_gram35_right.bind (run row28422Orientation.signs 32 0xb162b2818271b2612190926021606197b1a5719481936092b162716298719271b261ba9071902190976092602160a9406197a0976097927681936072b0617690719061909760619760746072b0629871769064907640607481936072649076406072987164907640607481936072764264906493607276424281987182714231219063a960a9a697649764936193769263a9a6979276a940b1a5a174a0747692a190719092709740))).map Grid.toRows)
private def box28422_10_gram41_run0 : Option (Grid 12) := box28422_10_gram41_run0Rows.map Grid.ofRows
private theorem box28422_10_gram41_run0_eq : (box28422_10_gram35_right.bind (run row28422Orientation.signs 32 0xb162b2818271b2612190926021606197b1a5719481936092b162716298719271b261ba9071902190976092602160a9406197a0976097927681936072b0617690719061909760619760746072b0629871769064907640607481936072649076406072987164907640607481936072764264906493607276424281987182714231219063a960a9a697649764936193769263a9a6979276a940b1a5a174a0747692a190719092709740)) = box28422_10_gram41_run0 := by decide +kernel

private def box28422_10_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_10_gram41_run0.bind (run row28422Orientation.signs 32 0xb162b2818271b2612190926021606197b1a5719481936092b162716298719271b261ba9071902190976092602160a9406197a0976097927681936072b0617690719061909760619760746072b0629871769064907640607481936072649076406072987164907640))).map Grid.toRows)
private def box28422_10_gram41_run32 : Option (Grid 12) := box28422_10_gram41_run32Rows.map Grid.ofRows
private theorem box28422_10_gram41_run32_eq : (box28422_10_gram41_run0.bind (run row28422Orientation.signs 32 0xb162b2818271b2612190926021606197b1a5719481936092b162716298719271b261ba9071902190976092602160a9406197a0976097927681936072b0617690719061909760619760746072b0629871769064907640607481936072649076406072987164907640)) = box28422_10_gram41_run32 := by decide +kernel

private def box28422_10_gram41_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_10_gram41_run32.bind (run row28422Orientation.signs 20 0xb162b2818271b2612190926021606197b1a5719481936092b162716298719271b261ba9071902190))).map Grid.toRows)
private def box28422_10_gram41_run64 : Option (Grid 12) := box28422_10_gram41_run64Rows.map Grid.ofRows
private theorem box28422_10_gram41_run64_eq : (box28422_10_gram41_run32.bind (run row28422Orientation.signs 20 0xb162b2818271b2612190926021606197b1a5719481936092b162716298719271b261ba9071902190)) = box28422_10_gram41_run64 := by decide +kernel

private theorem box28422_10_gram41_run : box28422_10_gram35_right.bind (run row28422Orientation.signs 84 0xb162b2818271b2612190926021606197b1a5719481936092b162716298719271b261ba9071902190976092602160a9406197a0976097927681936072b0617690719061909760619760746072b0629871769064907640607481936072649076406072987164907640607481936072764264906493607276424281987182714231219063a960a9a697649764936193769263a9a6979276a940b1a5a174a0747692a190719092709740) = box28422_10_gram41_run64 :=
  run_from_eq row28422Orientation.signs 32 52 0xb162b2818271b2612190926021606197b1a5719481936092b162716298719271b261ba9071902190976092602160a9406197a0976097927681936072b0617690719061909760619760746072b0629871769064907640607481936072649076406072987164907640607481936072764264906493607276424281987182714231219063a960a9a697649764936193769263a9a6979276a940b1a5a174a0747692a190719092709740 box28422_10_gram41_run0_eq (run_from_eq row28422Orientation.signs 32 20 0xb162b2818271b2612190926021606197b1a5719481936092b162716298719271b261ba9071902190976092602160a9406197a0976097927681936072b0617690719061909760619760746072b0629871769064907640607481936072649076406072987164907640 box28422_10_gram41_run32_eq (box28422_10_gram41_run64_eq))

def box28422_10_gram41 : Tree 12 := .close 84 0xb162b2818271b2612190926021606197b1a5719481936092b162716298719271b261ba9071902190976092602160a9406197a0976097927681936072b0617690719061909760619760746072b0629871769064907640607481936072649076406072987164907640607481936072764264906493607276424281987182714231219063a960a9a697649764936193769263a9a6979276a940b1a5a174a0747692a190719092709740
private theorem box28422_10_gram41_checked : box28422_10_gram41.checkToFrom row28422Orientation.signs (fun _ => false) box28422_10_gram35_right = true :=
  Tree.checkToFrom_close_eq box28422_10_gram41_run (by decide +kernel)

def box28422_10_gram35 : Tree 12 := .split 23 0xa097a940a097a940a097a940a097a940a097a940a0976390a940a097a940a097a940a097a9744290927097407320 4 7 (-93197953583197) box28422_10_gram36 box28422_10_gram41
private theorem box28422_10_gram35_checked : box28422_10_gram35.checkToFrom row28422Orientation.signs (fun _ => false) box28422_10_gram31_right = true :=
  Tree.checkToFrom_split_eq box28422_10_gram35_run box28422_10_gram35_left_eq box28422_10_gram35_right_eq box28422_10_gram36_checked box28422_10_gram41_checked

def box28422_10_gram31 : Tree 12 := .split 0 0x0 0 7 (184920933208458) box28422_10_gram32 box28422_10_gram35
private theorem box28422_10_gram31_checked : box28422_10_gram31.checkToFrom row28422Orientation.signs (fun _ => false) box28422_10_gram30_left = true :=
  Tree.checkToFrom_split_eq box28422_10_gram31_run box28422_10_gram31_left_eq box28422_10_gram31_right_eq box28422_10_gram32_checked box28422_10_gram35_checked

private def box28422_10_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_10_gram30_right.bind (run row28422Orientation.signs 23 0x80747092976292818271719021909780928082709840843081309276718470848074849380937692987171909740))).map Grid.toRows)
private def box28422_10_gram42_run0 : Option (Grid 12) := box28422_10_gram42_run0Rows.map Grid.ofRows
private theorem box28422_10_gram42_run0_eq : (box28422_10_gram30_right.bind (run row28422Orientation.signs 23 0x80747092976292818271719021909780928082709840843081309276718470848074849380937692987171909740)) = box28422_10_gram42_run0 := by decide +kernel

private theorem box28422_10_gram42_run : box28422_10_gram30_right.bind (run row28422Orientation.signs 23 0x80747092976292818271719021909780928082709840843081309276718470848074849380937692987171909740) = box28422_10_gram42_run0 :=
  box28422_10_gram42_run0_eq

def box28422_10_gram42 : Tree 12 := .close 23 0x80747092976292818271719021909780928082709840843081309276718470848074849380937692987171909740
private theorem box28422_10_gram42_checked : box28422_10_gram42.checkToFrom row28422Orientation.signs (fun _ => false) box28422_10_gram30_right = true :=
  Tree.checkToFrom_close_eq box28422_10_gram42_run (by decide +kernel)

def box28422_10_gram30 : Tree 12 := .split 8 0x97817190978171909781719097407120 4 7 (-70267208676881) box28422_10_gram31 box28422_10_gram42
private theorem box28422_10_gram30_checked : box28422_10_gram30.checkToFrom row28422Orientation.signs (fun _ => false) box28422_10_gram26_right = true :=
  Tree.checkToFrom_split_eq box28422_10_gram30_run box28422_10_gram30_left_eq box28422_10_gram30_right_eq box28422_10_gram31_checked box28422_10_gram42_checked

def box28422_10_gram26 : Tree 12 := .split 0 0x0 0 7 (161990188302143) box28422_10_gram27 box28422_10_gram30
theorem box28422_10_gram26_checked : box28422_10_gram26.checkToFrom row28422Orientation.signs (fun _ => false) box28422_10_gram6_right = true :=
  Tree.checkToFrom_split_eq box28422_10_gram26_run box28422_10_gram26_left_eq box28422_10_gram26_right_eq box28422_10_gram27_checked box28422_10_gram30_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
