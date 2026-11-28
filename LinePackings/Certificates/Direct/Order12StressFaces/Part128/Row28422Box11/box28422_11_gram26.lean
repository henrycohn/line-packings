module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part128.Row28422Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part128.Row28422Box11.Bounds

/-! # Gram checks for row 28422 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box28422_11_gram26_run : box28422_11_gram6_right.bind (run row28422Orientation.signs 0 0x0) = box28422_11_gram6_right :=
  run_from_zero row28422Orientation.signs 0 box28422_11_gram6_right

private def box28422_11_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_11_gram6_right 0 0 0 7 (162539828117554) false).map Grid.toRows)
private def box28422_11_gram26_left : Option (Grid 12) := box28422_11_gram26_leftRows.map Grid.ofRows
private theorem box28422_11_gram26_left_eq : splitChild? row28422Orientation.signs box28422_11_gram6_right 0 0 0 7 (162539828117554) false = box28422_11_gram26_left := by decide +kernel

private def box28422_11_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_11_gram6_right 0 0 0 7 (162539828117554) true).map Grid.toRows)
private def box28422_11_gram26_right : Option (Grid 12) := box28422_11_gram26_rightRows.map Grid.ofRows
private theorem box28422_11_gram26_right_eq : splitChild? row28422Orientation.signs box28422_11_gram6_right 0 0 0 7 (162539828117554) true = box28422_11_gram26_right := by decide +kernel

private def box28422_11_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_11_gram26_left.bind (run row28422Orientation.signs 1 0x9783))).map Grid.toRows)
private def box28422_11_gram27_run0 : Option (Grid 12) := box28422_11_gram27_run0Rows.map Grid.ofRows
private theorem box28422_11_gram27_run0_eq : (box28422_11_gram26_left.bind (run row28422Orientation.signs 1 0x9783)) = box28422_11_gram27_run0 := by decide +kernel

private theorem box28422_11_gram27_run : box28422_11_gram26_left.bind (run row28422Orientation.signs 1 0x9783) = box28422_11_gram27_run0 :=
  box28422_11_gram27_run0_eq

private def box28422_11_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_11_gram27_run0 0 0 4 7 (-71177256309251) false).map Grid.toRows)
private def box28422_11_gram27_left : Option (Grid 12) := box28422_11_gram27_leftRows.map Grid.ofRows
private theorem box28422_11_gram27_left_eq : splitChild? row28422Orientation.signs box28422_11_gram27_run0 0 0 4 7 (-71177256309251) false = box28422_11_gram27_left := by decide +kernel

private def box28422_11_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_11_gram27_run0 0 0 4 7 (-71177256309251) true).map Grid.toRows)
private def box28422_11_gram27_right : Option (Grid 12) := box28422_11_gram27_rightRows.map Grid.ofRows
private theorem box28422_11_gram27_right_eq : splitChild? row28422Orientation.signs box28422_11_gram27_run0 0 0 4 7 (-71177256309251) true = box28422_11_gram27_right := by decide +kernel

private def box28422_11_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_11_gram27_left.bind (run row28422Orientation.signs 32 0x90b550a3b06250b1b091b981b28160a982a7a097b1a5a694b084a8936493a653ba91ba51b451a290a1902190a940a340951063a9a097b4969276b1a5a69450a36493a65354a197819281b97198718271ba51504197a0ba90a190719021909270a940a340762063a971a970a960a982a7a697a0979276b1a5a694b08465a354a3a8936493b06297819871b45197a0ba90a290a19071909270a940a340762063a971a970a960a9a697a097b4969276a694b0846493b06254a197819871b451b9a097a0a1907190a940762063a970a960a9a6976497a097a694b084649354a1b451b05197a0a190a94063a9a097a69450a3649354a1a0919781b4816390a190a940a097b1a571a46094a174a041a190a940a09771a4a940a6976497a097a087a893a194a974719097a49740))).map Grid.toRows)
private def box28422_11_gram28_run0 : Option (Grid 12) := box28422_11_gram28_run0Rows.map Grid.ofRows
private theorem box28422_11_gram28_run0_eq : (box28422_11_gram27_left.bind (run row28422Orientation.signs 32 0x90b550a3b06250b1b091b981b28160a982a7a097b1a5a694b084a8936493a653ba91ba51b451a290a1902190a940a340951063a9a097b4969276b1a5a69450a36493a65354a197819281b97198718271ba51504197a0ba90a190719021909270a940a340762063a971a970a960a982a7a697a0979276b1a5a694b08465a354a3a8936493b06297819871b45197a0ba90a290a19071909270a940a340762063a971a970a960a9a697a097b4969276a694b0846493b06254a197819871b451b9a097a0a1907190a940762063a970a960a9a6976497a097a694b084649354a1b451b05197a0a190a94063a9a097a69450a3649354a1a0919781b4816390a190a940a097b1a571a46094a174a041a190a940a09771a4a940a6976497a097a087a893a194a974719097a49740)) = box28422_11_gram28_run0 := by decide +kernel

private def box28422_11_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_11_gram28_run0.bind (run row28422Orientation.signs 32 0x90b550a3b06250b1b091b981b28160a982a7a097b1a5a694b084a8936493a653ba91ba51b451a290a1902190a940a340951063a9a097b4969276b1a5a69450a36493a65354a197819281b97198718271ba51504197a0ba90a190719021909270a940a340762063a971a970a960a982a7a697a0979276b1a5a694b08465a354a3a8936493b06297819871b45197a0ba90a290a19071909270a940a340762063a971a970a960a9a697a097b4969276a694b0846493b06254a197819871b451b9a097a0a1907190a940762063a970a960a9a6976497a097a694b084649354a1b451b05197a0a190a94063a9))).map Grid.toRows)
private def box28422_11_gram28_run32 : Option (Grid 12) := box28422_11_gram28_run32Rows.map Grid.ofRows
private theorem box28422_11_gram28_run32_eq : (box28422_11_gram28_run0.bind (run row28422Orientation.signs 32 0x90b550a3b06250b1b091b981b28160a982a7a097b1a5a694b084a8936493a653ba91ba51b451a290a1902190a940a340951063a9a097b4969276b1a5a69450a36493a65354a197819281b97198718271ba51504197a0ba90a190719021909270a940a340762063a971a970a960a982a7a697a0979276b1a5a694b08465a354a3a8936493b06297819871b45197a0ba90a290a19071909270a940a340762063a971a970a960a9a697a097b4969276a694b0846493b06254a197819871b451b9a097a0a1907190a940762063a970a960a9a6976497a097a694b084649354a1b451b05197a0a190a94063a9)) = box28422_11_gram28_run32 := by decide +kernel

private def box28422_11_gram28_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_11_gram28_run32.bind (run row28422Orientation.signs 32 0x90b550a3b06250b1b091b981b28160a982a7a097b1a5a694b084a8936493a653ba91ba51b451a290a1902190a940a340951063a9a097b4969276b1a5a69450a36493a65354a197819281b97198718271ba51504197a0ba90a190719021909270a940a340762063a971a970a960a982a7a697a0979276b1a5a694b08465a354a3a8936493b06297819871b45197a0ba90a290a19071909270a940a340762063a971a970a960a9a697a097))).map Grid.toRows)
private def box28422_11_gram28_run64 : Option (Grid 12) := box28422_11_gram28_run64Rows.map Grid.ofRows
private theorem box28422_11_gram28_run64_eq : (box28422_11_gram28_run32.bind (run row28422Orientation.signs 32 0x90b550a3b06250b1b091b981b28160a982a7a097b1a5a694b084a8936493a653ba91ba51b451a290a1902190a940a340951063a9a097b4969276b1a5a69450a36493a65354a197819281b97198718271ba51504197a0ba90a190719021909270a940a340762063a971a970a960a982a7a697a0979276b1a5a694b08465a354a3a8936493b06297819871b45197a0ba90a290a19071909270a940a340762063a971a970a960a9a697a097)) = box28422_11_gram28_run64 := by decide +kernel

private def box28422_11_gram28_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_11_gram28_run64.bind (run row28422Orientation.signs 32 0x90b550a3b06250b1b091b981b28160a982a7a097b1a5a694b084a8936493a653ba91ba51b451a290a1902190a940a340951063a9a097b4969276b1a5a69450a36493a65354a197819281b97198718271ba51504197a0ba90a190719021909270a940a340762063a971a9))).map Grid.toRows)
private def box28422_11_gram28_run96 : Option (Grid 12) := box28422_11_gram28_run96Rows.map Grid.ofRows
private theorem box28422_11_gram28_run96_eq : (box28422_11_gram28_run64.bind (run row28422Orientation.signs 32 0x90b550a3b06250b1b091b981b28160a982a7a097b1a5a694b084a8936493a653ba91ba51b451a290a1902190a940a340951063a9a097b4969276b1a5a69450a36493a65354a197819281b97198718271ba51504197a0ba90a190719021909270a940a340762063a971a9)) = box28422_11_gram28_run96 := by decide +kernel

private def box28422_11_gram28_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_11_gram28_run96.bind (run row28422Orientation.signs 21 0x90b550a3b06250b1b091b981b28160a982a7a097b1a5a694b084a8936493a653ba91ba51b451a290a190))).map Grid.toRows)
private def box28422_11_gram28_run128 : Option (Grid 12) := box28422_11_gram28_run128Rows.map Grid.ofRows
private theorem box28422_11_gram28_run128_eq : (box28422_11_gram28_run96.bind (run row28422Orientation.signs 21 0x90b550a3b06250b1b091b981b28160a982a7a097b1a5a694b084a8936493a653ba91ba51b451a290a190)) = box28422_11_gram28_run128 := by decide +kernel

private theorem box28422_11_gram28_run : box28422_11_gram27_left.bind (run row28422Orientation.signs 149 0x90b550a3b06250b1b091b981b28160a982a7a097b1a5a694b084a8936493a653ba91ba51b451a290a1902190a940a340951063a9a097b4969276b1a5a69450a36493a65354a197819281b97198718271ba51504197a0ba90a190719021909270a940a340762063a971a970a960a982a7a697a0979276b1a5a694b08465a354a3a8936493b06297819871b45197a0ba90a290a19071909270a940a340762063a971a970a960a9a697a097b4969276a694b0846493b06254a197819871b451b9a097a0a1907190a940762063a970a960a9a6976497a097a694b084649354a1b451b05197a0a190a94063a9a097a69450a3649354a1a0919781b4816390a190a940a097b1a571a46094a174a041a190a940a09771a4a940a6976497a097a087a893a194a974719097a49740) = box28422_11_gram28_run128 :=
  run_from_eq row28422Orientation.signs 32 117 0x90b550a3b06250b1b091b981b28160a982a7a097b1a5a694b084a8936493a653ba91ba51b451a290a1902190a940a340951063a9a097b4969276b1a5a69450a36493a65354a197819281b97198718271ba51504197a0ba90a190719021909270a940a340762063a971a970a960a982a7a697a0979276b1a5a694b08465a354a3a8936493b06297819871b45197a0ba90a290a19071909270a940a340762063a971a970a960a9a697a097b4969276a694b0846493b06254a197819871b451b9a097a0a1907190a940762063a970a960a9a6976497a097a694b084649354a1b451b05197a0a190a94063a9a097a69450a3649354a1a0919781b4816390a190a940a097b1a571a46094a174a041a190a940a09771a4a940a6976497a097a087a893a194a974719097a49740 box28422_11_gram28_run0_eq (run_from_eq row28422Orientation.signs 32 85 0x90b550a3b06250b1b091b981b28160a982a7a097b1a5a694b084a8936493a653ba91ba51b451a290a1902190a940a340951063a9a097b4969276b1a5a69450a36493a65354a197819281b97198718271ba51504197a0ba90a190719021909270a940a340762063a971a970a960a982a7a697a0979276b1a5a694b08465a354a3a8936493b06297819871b45197a0ba90a290a19071909270a940a340762063a971a970a960a9a697a097b4969276a694b0846493b06254a197819871b451b9a097a0a1907190a940762063a970a960a9a6976497a097a694b084649354a1b451b05197a0a190a94063a9 box28422_11_gram28_run32_eq (run_from_eq row28422Orientation.signs 32 53 0x90b550a3b06250b1b091b981b28160a982a7a097b1a5a694b084a8936493a653ba91ba51b451a290a1902190a940a340951063a9a097b4969276b1a5a69450a36493a65354a197819281b97198718271ba51504197a0ba90a190719021909270a940a340762063a971a970a960a982a7a697a0979276b1a5a694b08465a354a3a8936493b06297819871b45197a0ba90a290a19071909270a940a340762063a971a970a960a9a697a097 box28422_11_gram28_run64_eq (run_from_eq row28422Orientation.signs 32 21 0x90b550a3b06250b1b091b981b28160a982a7a097b1a5a694b084a8936493a653ba91ba51b451a290a1902190a940a340951063a9a097b4969276b1a5a69450a36493a65354a197819281b97198718271ba51504197a0ba90a190719021909270a940a340762063a971a9 box28422_11_gram28_run96_eq (box28422_11_gram28_run128_eq))))

def box28422_11_gram28 : Tree 12 := .close 149 0x90b550a3b06250b1b091b981b28160a982a7a097b1a5a694b084a8936493a653ba91ba51b451a290a1902190a940a340951063a9a097b4969276b1a5a69450a36493a65354a197819281b97198718271ba51504197a0ba90a190719021909270a940a340762063a971a970a960a982a7a697a0979276b1a5a694b08465a354a3a8936493b06297819871b45197a0ba90a290a19071909270a940a340762063a971a970a960a9a697a097b4969276a694b0846493b06254a197819871b451b9a097a0a1907190a940762063a970a960a9a6976497a097a694b084649354a1b451b05197a0a190a94063a9a097a69450a3649354a1a0919781b4816390a190a940a097b1a571a46094a174a041a190a940a09771a4a940a6976497a097a087a893a194a974719097a49740
private theorem box28422_11_gram28_checked : box28422_11_gram28.checkToFrom row28422Orientation.signs (fun _ => false) box28422_11_gram27_left = true :=
  Tree.checkToFrom_close_eq box28422_11_gram28_run (by decide +kernel)

private def box28422_11_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_11_gram27_right.bind (run row28422Orientation.signs 3 0x807480438470))).map Grid.toRows)
private def box28422_11_gram29_run0 : Option (Grid 12) := box28422_11_gram29_run0Rows.map Grid.ofRows
private theorem box28422_11_gram29_run0_eq : (box28422_11_gram27_right.bind (run row28422Orientation.signs 3 0x807480438470)) = box28422_11_gram29_run0 := by decide +kernel

private theorem box28422_11_gram29_run : box28422_11_gram27_right.bind (run row28422Orientation.signs 3 0x807480438470) = box28422_11_gram29_run0 :=
  box28422_11_gram29_run0_eq

def box28422_11_gram29 : Tree 12 := .close 3 0x807480438470
private theorem box28422_11_gram29_checked : box28422_11_gram29.checkToFrom row28422Orientation.signs (fun _ => false) box28422_11_gram27_right = true :=
  Tree.checkToFrom_close_eq box28422_11_gram29_run (by decide +kernel)

def box28422_11_gram27 : Tree 12 := .split 1 0x9783 4 7 (-71177256309251) box28422_11_gram28 box28422_11_gram29
private theorem box28422_11_gram27_checked : box28422_11_gram27.checkToFrom row28422Orientation.signs (fun _ => false) box28422_11_gram26_left = true :=
  Tree.checkToFrom_split_eq box28422_11_gram27_run box28422_11_gram27_left_eq box28422_11_gram27_right_eq box28422_11_gram28_checked box28422_11_gram29_checked

private def box28422_11_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_11_gram26_right.bind (run row28422Orientation.signs 6 0x978171909781719097407120))).map Grid.toRows)
private def box28422_11_gram30_run0 : Option (Grid 12) := box28422_11_gram30_run0Rows.map Grid.ofRows
private theorem box28422_11_gram30_run0_eq : (box28422_11_gram26_right.bind (run row28422Orientation.signs 6 0x978171909781719097407120)) = box28422_11_gram30_run0 := by decide +kernel

private theorem box28422_11_gram30_run : box28422_11_gram26_right.bind (run row28422Orientation.signs 6 0x978171909781719097407120) = box28422_11_gram30_run0 :=
  box28422_11_gram30_run0_eq

private def box28422_11_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_11_gram30_run0 0 0 4 7 (-71177256309251) false).map Grid.toRows)
private def box28422_11_gram30_left : Option (Grid 12) := box28422_11_gram30_leftRows.map Grid.ofRows
private theorem box28422_11_gram30_left_eq : splitChild? row28422Orientation.signs box28422_11_gram30_run0 0 0 4 7 (-71177256309251) false = box28422_11_gram30_left := by decide +kernel

private def box28422_11_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_11_gram30_run0 0 0 4 7 (-71177256309251) true).map Grid.toRows)
private def box28422_11_gram30_right : Option (Grid 12) := box28422_11_gram30_rightRows.map Grid.ofRows
private theorem box28422_11_gram30_right_eq : splitChild? row28422Orientation.signs box28422_11_gram30_run0 0 0 4 7 (-71177256309251) true = box28422_11_gram30_right := by decide +kernel

private def box28422_11_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_11_gram30_left.bind (run row28422Orientation.signs 1 0x42a7))).map Grid.toRows)
private def box28422_11_gram31_run0 : Option (Grid 12) := box28422_11_gram31_run0Rows.map Grid.ofRows
private theorem box28422_11_gram31_run0_eq : (box28422_11_gram30_left.bind (run row28422Orientation.signs 1 0x42a7)) = box28422_11_gram31_run0 := by decide +kernel

private theorem box28422_11_gram31_run : box28422_11_gram30_left.bind (run row28422Orientation.signs 1 0x42a7) = box28422_11_gram31_run0 :=
  box28422_11_gram31_run0_eq

private def box28422_11_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_11_gram31_run0 0 0 0 7 (185380471069630) false).map Grid.toRows)
private def box28422_11_gram31_left : Option (Grid 12) := box28422_11_gram31_leftRows.map Grid.ofRows
private theorem box28422_11_gram31_left_eq : splitChild? row28422Orientation.signs box28422_11_gram31_run0 0 0 0 7 (185380471069630) false = box28422_11_gram31_left := by decide +kernel

private def box28422_11_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_11_gram31_run0 0 0 0 7 (185380471069630) true).map Grid.toRows)
private def box28422_11_gram31_right : Option (Grid 12) := box28422_11_gram31_rightRows.map Grid.ofRows
private theorem box28422_11_gram31_right_eq : splitChild? row28422Orientation.signs box28422_11_gram31_run0 0 0 0 7 (185380471069630) true = box28422_11_gram31_right := by decide +kernel

private def box28422_11_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_11_gram31_left.bind (run row28422Orientation.signs 32 0xa097649363a99276a6946493a94063a960a9a697a097a6946493a94063a9a097a6946493a94063a9a097a69464936193a94063a9a097a694a09197819871a1907190a940a09764937692423163909270a940a0979781b4819871a940a0977190a940a697a097a9402130a0979276a97476926072978171909270327097407340))).map Grid.toRows)
private def box28422_11_gram32_run0 : Option (Grid 12) := box28422_11_gram32_run0Rows.map Grid.ofRows
private theorem box28422_11_gram32_run0_eq : (box28422_11_gram31_left.bind (run row28422Orientation.signs 32 0xa097649363a99276a6946493a94063a960a9a697a097a6946493a94063a9a097a6946493a94063a9a097a69464936193a94063a9a097a694a09197819871a1907190a940a09764937692423163909270a940a0979781b4819871a940a0977190a940a697a097a9402130a0979276a97476926072978171909270327097407340)) = box28422_11_gram32_run0 := by decide +kernel

private def box28422_11_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_11_gram32_run0.bind (run row28422Orientation.signs 32 0xa097649363a99276a6946493a94063a960a9a697a097a6946493a94063a9a097a6946493a94063a9a097a69464936193a94063a9a097a694a09197819871a190))).map Grid.toRows)
private def box28422_11_gram32_run32 : Option (Grid 12) := box28422_11_gram32_run32Rows.map Grid.ofRows
private theorem box28422_11_gram32_run32_eq : (box28422_11_gram32_run0.bind (run row28422Orientation.signs 32 0xa097649363a99276a6946493a94063a960a9a697a097a6946493a94063a9a097a6946493a94063a9a097a69464936193a94063a9a097a694a09197819871a190)) = box28422_11_gram32_run32 := by decide +kernel

private theorem box28422_11_gram32_run : box28422_11_gram31_left.bind (run row28422Orientation.signs 64 0xa097649363a99276a6946493a94063a960a9a697a097a6946493a94063a9a097a6946493a94063a9a097a69464936193a94063a9a097a694a09197819871a1907190a940a09764937692423163909270a940a0979781b4819871a940a0977190a940a697a097a9402130a0979276a97476926072978171909270327097407340) = box28422_11_gram32_run32 :=
  run_from_eq row28422Orientation.signs 32 32 0xa097649363a99276a6946493a94063a960a9a697a097a6946493a94063a9a097a6946493a94063a9a097a69464936193a94063a9a097a694a09197819871a1907190a940a09764937692423163909270a940a0979781b4819871a940a0977190a940a697a097a9402130a0979276a97476926072978171909270327097407340 box28422_11_gram32_run0_eq (box28422_11_gram32_run32_eq)

private def box28422_11_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_11_gram32_run32 0 0 4 7 (-94017899261327) false).map Grid.toRows)
private def box28422_11_gram32_left : Option (Grid 12) := box28422_11_gram32_leftRows.map Grid.ofRows
private theorem box28422_11_gram32_left_eq : splitChild? row28422Orientation.signs box28422_11_gram32_run32 0 0 4 7 (-94017899261327) false = box28422_11_gram32_left := by decide +kernel

private def box28422_11_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_11_gram32_run32 0 0 4 7 (-94017899261327) true).map Grid.toRows)
private def box28422_11_gram32_right : Option (Grid 12) := box28422_11_gram32_rightRows.map Grid.ofRows
private theorem box28422_11_gram32_right_eq : splitChild? row28422Orientation.signs box28422_11_gram32_run32 0 0 4 7 (-94017899261327) true = box28422_11_gram32_right := by decide +kernel

private def box28422_11_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_11_gram32_left.bind (run row28422Orientation.signs 32 0x951050a9a09795b665a35041b9a0b061619063a960a9b16565a354a3a65365436072b062a69064906190a940a340762063a960a9a6976197a09764936072763254a1a940a14063a9a697a097764242312190927042703270a94097407340))).map Grid.toRows)
private def box28422_11_gram33_run0 : Option (Grid 12) := box28422_11_gram33_run0Rows.map Grid.ofRows
private theorem box28422_11_gram33_run0_eq : (box28422_11_gram32_left.bind (run row28422Orientation.signs 32 0x951050a9a09795b665a35041b9a0b061619063a960a9b16565a354a3a65365436072b062a69064906190a940a340762063a960a9a6976197a09764936072763254a1a940a14063a9a697a097764242312190927042703270a94097407340)) = box28422_11_gram33_run0 := by decide +kernel

private def box28422_11_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_11_gram33_run0.bind (run row28422Orientation.signs 15 0x951050a9a09795b665a35041b9a0b061619063a960a9b16565a354a3a653))).map Grid.toRows)
private def box28422_11_gram33_run32 : Option (Grid 12) := box28422_11_gram33_run32Rows.map Grid.ofRows
private theorem box28422_11_gram33_run32_eq : (box28422_11_gram33_run0.bind (run row28422Orientation.signs 15 0x951050a9a09795b665a35041b9a0b061619063a960a9b16565a354a3a653)) = box28422_11_gram33_run32 := by decide +kernel

private theorem box28422_11_gram33_run : box28422_11_gram32_left.bind (run row28422Orientation.signs 47 0x951050a9a09795b665a35041b9a0b061619063a960a9b16565a354a3a65365436072b062a69064906190a940a340762063a960a9a6976197a09764936072763254a1a940a14063a9a697a097764242312190927042703270a94097407340) = box28422_11_gram33_run32 :=
  run_from_eq row28422Orientation.signs 32 15 0x951050a9a09795b665a35041b9a0b061619063a960a9b16565a354a3a65365436072b062a69064906190a940a340762063a960a9a6976197a09764936072763254a1a940a14063a9a697a097764242312190927042703270a94097407340 box28422_11_gram33_run0_eq (box28422_11_gram33_run32_eq)

def box28422_11_gram33 : Tree 12 := .close 47 0x951050a9a09795b665a35041b9a0b061619063a960a9b16565a354a3a65365436072b062a69064906190a940a340762063a960a9a6976197a09764936072763254a1a940a14063a9a697a097764242312190927042703270a94097407340
private theorem box28422_11_gram33_checked : box28422_11_gram33.checkToFrom row28422Orientation.signs (fun _ => false) box28422_11_gram32_left = true :=
  Tree.checkToFrom_close_eq box28422_11_gram33_run (by decide +kernel)

private def box28422_11_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_11_gram32_right.bind (run row28422Orientation.signs 32 0xa1b5ba63b162b261a690a1906190219063a960a9b398a6976197a0979276b1a5607270919781928198718271b9a0ba90719021909270a9408130762060a9a697a0879276a6947184b084a8748074a893849381936072b0627642b4329781987142317190219042703270a94097407340))).map Grid.toRows)
private def box28422_11_gram34_run0 : Option (Grid 12) := box28422_11_gram34_run0Rows.map Grid.ofRows
private theorem box28422_11_gram34_run0_eq : (box28422_11_gram32_right.bind (run row28422Orientation.signs 32 0xa1b5ba63b162b261a690a1906190219063a960a9b398a6976197a0979276b1a5607270919781928198718271b9a0ba90719021909270a9408130762060a9a697a0879276a6947184b084a8748074a893849381936072b0627642b4329781987142317190219042703270a94097407340)) = box28422_11_gram34_run0 := by decide +kernel

private def box28422_11_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_11_gram34_run0.bind (run row28422Orientation.signs 24 0xa1b5ba63b162b261a690a1906190219063a960a9b398a6976197a0979276b1a5607270919781928198718271b9a0ba90))).map Grid.toRows)
private def box28422_11_gram34_run32 : Option (Grid 12) := box28422_11_gram34_run32Rows.map Grid.ofRows
private theorem box28422_11_gram34_run32_eq : (box28422_11_gram34_run0.bind (run row28422Orientation.signs 24 0xa1b5ba63b162b261a690a1906190219063a960a9b398a6976197a0979276b1a5607270919781928198718271b9a0ba90)) = box28422_11_gram34_run32 := by decide +kernel

private theorem box28422_11_gram34_run : box28422_11_gram32_right.bind (run row28422Orientation.signs 56 0xa1b5ba63b162b261a690a1906190219063a960a9b398a6976197a0979276b1a5607270919781928198718271b9a0ba90719021909270a9408130762060a9a697a0879276a6947184b084a8748074a893849381936072b0627642b4329781987142317190219042703270a94097407340) = box28422_11_gram34_run32 :=
  run_from_eq row28422Orientation.signs 32 24 0xa1b5ba63b162b261a690a1906190219063a960a9b398a6976197a0979276b1a5607270919781928198718271b9a0ba90719021909270a9408130762060a9a697a0879276a6947184b084a8748074a893849381936072b0627642b4329781987142317190219042703270a94097407340 box28422_11_gram34_run0_eq (box28422_11_gram34_run32_eq)

def box28422_11_gram34 : Tree 12 := .close 56 0xa1b5ba63b162b261a690a1906190219063a960a9b398a6976197a0979276b1a5607270919781928198718271b9a0ba90719021909270a9408130762060a9a697a0879276a6947184b084a8748074a893849381936072b0627642b4329781987142317190219042703270a94097407340
private theorem box28422_11_gram34_checked : box28422_11_gram34.checkToFrom row28422Orientation.signs (fun _ => false) box28422_11_gram32_right = true :=
  Tree.checkToFrom_close_eq box28422_11_gram34_run (by decide +kernel)

def box28422_11_gram32 : Tree 12 := .split 64 0xa097649363a99276a6946493a94063a960a9a697a097a6946493a94063a9a097a6946493a94063a9a097a69464936193a94063a9a097a694a09197819871a1907190a940a09764937692423163909270a940a0979781b4819871a940a0977190a940a697a097a9402130a0979276a97476926072978171909270327097407340 4 7 (-94017899261327) box28422_11_gram33 box28422_11_gram34
private theorem box28422_11_gram32_checked : box28422_11_gram32.checkToFrom row28422Orientation.signs (fun _ => false) box28422_11_gram31_left = true :=
  Tree.checkToFrom_split_eq box28422_11_gram32_run box28422_11_gram32_left_eq box28422_11_gram32_right_eq box28422_11_gram33_checked box28422_11_gram34_checked

private def box28422_11_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_11_gram31_right.bind (run row28422Orientation.signs 2 0x63907320))).map Grid.toRows)
private def box28422_11_gram35_run0 : Option (Grid 12) := box28422_11_gram35_run0Rows.map Grid.ofRows
private theorem box28422_11_gram35_run0_eq : (box28422_11_gram31_right.bind (run row28422Orientation.signs 2 0x63907320)) = box28422_11_gram35_run0 := by decide +kernel

private theorem box28422_11_gram35_run : box28422_11_gram31_right.bind (run row28422Orientation.signs 2 0x63907320) = box28422_11_gram35_run0 :=
  box28422_11_gram35_run0_eq

private def box28422_11_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_11_gram35_run0 0 0 4 7 (-94017899261327) false).map Grid.toRows)
private def box28422_11_gram35_left : Option (Grid 12) := box28422_11_gram35_leftRows.map Grid.ofRows
private theorem box28422_11_gram35_left_eq : splitChild? row28422Orientation.signs box28422_11_gram35_run0 0 0 4 7 (-94017899261327) false = box28422_11_gram35_left := by decide +kernel

private def box28422_11_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_11_gram35_run0 0 0 4 7 (-94017899261327) true).map Grid.toRows)
private def box28422_11_gram35_right : Option (Grid 12) := box28422_11_gram35_rightRows.map Grid.ofRows
private theorem box28422_11_gram35_right_eq : splitChild? row28422Orientation.signs box28422_11_gram35_run0 0 0 4 7 (-94017899261327) true = box28422_11_gram35_right := by decide +kernel

private def box28422_11_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_11_gram35_left.bind (run row28422Orientation.signs 9 0xa940a07442312130a097a974327097407340))).map Grid.toRows)
private def box28422_11_gram36_run0 : Option (Grid 12) := box28422_11_gram36_run0Rows.map Grid.ofRows
private theorem box28422_11_gram36_run0_eq : (box28422_11_gram35_left.bind (run row28422Orientation.signs 9 0xa940a07442312130a097a974327097407340)) = box28422_11_gram36_run0 := by decide +kernel

private theorem box28422_11_gram36_run : box28422_11_gram35_left.bind (run row28422Orientation.signs 9 0xa940a07442312130a097a974327097407340) = box28422_11_gram36_run0 :=
  box28422_11_gram36_run0_eq

private def box28422_11_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_11_gram36_run0 0 0 0 7 (196800792545668) false).map Grid.toRows)
private def box28422_11_gram36_left : Option (Grid 12) := box28422_11_gram36_leftRows.map Grid.ofRows
private theorem box28422_11_gram36_left_eq : splitChild? row28422Orientation.signs box28422_11_gram36_run0 0 0 0 7 (196800792545668) false = box28422_11_gram36_left := by decide +kernel

private def box28422_11_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_11_gram36_run0 0 0 0 7 (196800792545668) true).map Grid.toRows)
private def box28422_11_gram36_right : Option (Grid 12) := box28422_11_gram36_rightRows.map Grid.ofRows
private theorem box28422_11_gram36_right_eq : splitChild? row28422Orientation.signs box28422_11_gram36_run0 0 0 0 7 (196800792545668) true = box28422_11_gram36_right := by decide +kernel

private def box28422_11_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_11_gram36_left.bind (run row28422Orientation.signs 32 0xb281827121b821b6b296b1a5b9a0ba90b062b0616197a0976097b16565a3a6907690a190a94063a9a6976197a09760727632a940a34063a960a9a697a097619376928271a9402130a0979276769271909270327097407340))).map Grid.toRows)
private def box28422_11_gram37_run0 : Option (Grid 12) := box28422_11_gram37_run0Rows.map Grid.ofRows
private theorem box28422_11_gram37_run0_eq : (box28422_11_gram36_left.bind (run row28422Orientation.signs 32 0xb281827121b821b6b296b1a5b9a0ba90b062b0616197a0976097b16565a3a6907690a190a94063a9a6976197a09760727632a940a34063a960a9a697a097619376928271a9402130a0979276769271909270327097407340)) = box28422_11_gram37_run0 := by decide +kernel

private def box28422_11_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_11_gram37_run0.bind (run row28422Orientation.signs 12 0xb281827121b821b6b296b1a5b9a0ba90b062b0616197a097))).map Grid.toRows)
private def box28422_11_gram37_run32 : Option (Grid 12) := box28422_11_gram37_run32Rows.map Grid.ofRows
private theorem box28422_11_gram37_run32_eq : (box28422_11_gram37_run0.bind (run row28422Orientation.signs 12 0xb281827121b821b6b296b1a5b9a0ba90b062b0616197a097)) = box28422_11_gram37_run32 := by decide +kernel

private theorem box28422_11_gram37_run : box28422_11_gram36_left.bind (run row28422Orientation.signs 44 0xb281827121b821b6b296b1a5b9a0ba90b062b0616197a0976097b16565a3a6907690a190a94063a9a6976197a09760727632a940a34063a960a9a697a097619376928271a9402130a0979276769271909270327097407340) = box28422_11_gram37_run32 :=
  run_from_eq row28422Orientation.signs 32 12 0xb281827121b821b6b296b1a5b9a0ba90b062b0616197a0976097b16565a3a6907690a190a94063a9a6976197a09760727632a940a34063a960a9a697a097619376928271a9402130a0979276769271909270327097407340 box28422_11_gram37_run0_eq (box28422_11_gram37_run32_eq)

def box28422_11_gram37 : Tree 12 := .close 44 0xb281827121b821b6b296b1a5b9a0ba90b062b0616197a0976097b16565a3a6907690a190a94063a9a6976197a09760727632a940a34063a960a9a697a097619376928271a9402130a0979276769271909270327097407340
private theorem box28422_11_gram37_checked : box28422_11_gram37.checkToFrom row28422Orientation.signs (fun _ => false) box28422_11_gram36_left = true :=
  Tree.checkToFrom_close_eq box28422_11_gram37_run (by decide +kernel)

private def box28422_11_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_11_gram36_right.bind (run row28422Orientation.signs 10 0x6190b0515091649795a376929270974071307320))).map Grid.toRows)
private def box28422_11_gram38_run0 : Option (Grid 12) := box28422_11_gram38_run0Rows.map Grid.ofRows
private theorem box28422_11_gram38_run0_eq : (box28422_11_gram36_right.bind (run row28422Orientation.signs 10 0x6190b0515091649795a376929270974071307320)) = box28422_11_gram38_run0 := by decide +kernel

private theorem box28422_11_gram38_run : box28422_11_gram36_right.bind (run row28422Orientation.signs 10 0x6190b0515091649795a376929270974071307320) = box28422_11_gram38_run0 :=
  box28422_11_gram38_run0_eq

private def box28422_11_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_11_gram38_run0 0 0 4 7 (-105438220737365) false).map Grid.toRows)
private def box28422_11_gram38_left : Option (Grid 12) := box28422_11_gram38_leftRows.map Grid.ofRows
private theorem box28422_11_gram38_left_eq : splitChild? row28422Orientation.signs box28422_11_gram38_run0 0 0 4 7 (-105438220737365) false = box28422_11_gram38_left := by decide +kernel

private def box28422_11_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_11_gram38_run0 0 0 4 7 (-105438220737365) true).map Grid.toRows)
private def box28422_11_gram38_right : Option (Grid 12) := box28422_11_gram38_rightRows.map Grid.ofRows
private theorem box28422_11_gram38_right_eq : splitChild? row28422Orientation.signs box28422_11_gram38_run0 0 0 4 7 (-105438220737365) true = box28422_11_gram38_right := by decide +kernel

private def box28422_11_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_11_gram38_left.bind (run row28422Orientation.signs 32 0x32b7b387b796b296b9837632b7816371b3216197b796b296b1a5b9a0ba90b06276326371b06161976097b1a59283607276428271ba906490a190a94021306497a074b0832173807360727642927042703270974073407140))).map Grid.toRows)
private def box28422_11_gram39_run0 : Option (Grid 12) := box28422_11_gram39_run0Rows.map Grid.ofRows
private theorem box28422_11_gram39_run0_eq : (box28422_11_gram38_left.bind (run row28422Orientation.signs 32 0x32b7b387b796b296b9837632b7816371b3216197b796b296b1a5b9a0ba90b06276326371b06161976097b1a59283607276428271ba906490a190a94021306497a074b0832173807360727642927042703270974073407140)) = box28422_11_gram39_run0 := by decide +kernel

private def box28422_11_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_11_gram39_run0.bind (run row28422Orientation.signs 12 0x32b7b387b796b296b9837632b7816371b3216197b796b296))).map Grid.toRows)
private def box28422_11_gram39_run32 : Option (Grid 12) := box28422_11_gram39_run32Rows.map Grid.ofRows
private theorem box28422_11_gram39_run32_eq : (box28422_11_gram39_run0.bind (run row28422Orientation.signs 12 0x32b7b387b796b296b9837632b7816371b3216197b796b296)) = box28422_11_gram39_run32 := by decide +kernel

private theorem box28422_11_gram39_run : box28422_11_gram38_left.bind (run row28422Orientation.signs 44 0x32b7b387b796b296b9837632b7816371b3216197b796b296b1a5b9a0ba90b06276326371b06161976097b1a59283607276428271ba906490a190a94021306497a074b0832173807360727642927042703270974073407140) = box28422_11_gram39_run32 :=
  run_from_eq row28422Orientation.signs 32 12 0x32b7b387b796b296b9837632b7816371b3216197b796b296b1a5b9a0ba90b06276326371b06161976097b1a59283607276428271ba906490a190a94021306497a074b0832173807360727642927042703270974073407140 box28422_11_gram39_run0_eq (box28422_11_gram39_run32_eq)

def box28422_11_gram39 : Tree 12 := .close 44 0x32b7b387b796b296b9837632b7816371b3216197b796b296b1a5b9a0ba90b06276326371b06161976097b1a59283607276428271ba906490a190a94021306497a074b0832173807360727642927042703270974073407140
private theorem box28422_11_gram39_checked : box28422_11_gram39.checkToFrom row28422Orientation.signs (fun _ => false) box28422_11_gram38_left = true :=
  Tree.checkToFrom_close_eq box28422_11_gram39_run (by decide +kernel)

private def box28422_11_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_11_gram38_right.bind (run row28422Orientation.signs 31 0xb162b28182712130321021b6b296b1a5b9a0ba906197b06176906197b1a56072b06276426490a190a940213064976097a074607276427190427032709740))).map Grid.toRows)
private def box28422_11_gram40_run0 : Option (Grid 12) := box28422_11_gram40_run0Rows.map Grid.ofRows
private theorem box28422_11_gram40_run0_eq : (box28422_11_gram38_right.bind (run row28422Orientation.signs 31 0xb162b28182712130321021b6b296b1a5b9a0ba906197b06176906197b1a56072b06276426490a190a940213064976097a074607276427190427032709740)) = box28422_11_gram40_run0 := by decide +kernel

private theorem box28422_11_gram40_run : box28422_11_gram38_right.bind (run row28422Orientation.signs 31 0xb162b28182712130321021b6b296b1a5b9a0ba906197b06176906197b1a56072b06276426490a190a940213064976097a074607276427190427032709740) = box28422_11_gram40_run0 :=
  box28422_11_gram40_run0_eq

def box28422_11_gram40 : Tree 12 := .close 31 0xb162b28182712130321021b6b296b1a5b9a0ba906197b06176906197b1a56072b06276426490a190a940213064976097a074607276427190427032709740
private theorem box28422_11_gram40_checked : box28422_11_gram40.checkToFrom row28422Orientation.signs (fun _ => false) box28422_11_gram38_right = true :=
  Tree.checkToFrom_close_eq box28422_11_gram40_run (by decide +kernel)

def box28422_11_gram38 : Tree 12 := .split 10 0x6190b0515091649795a376929270974071307320 4 7 (-105438220737365) box28422_11_gram39 box28422_11_gram40
private theorem box28422_11_gram38_checked : box28422_11_gram38.checkToFrom row28422Orientation.signs (fun _ => false) box28422_11_gram36_right = true :=
  Tree.checkToFrom_split_eq box28422_11_gram38_run box28422_11_gram38_left_eq box28422_11_gram38_right_eq box28422_11_gram39_checked box28422_11_gram40_checked

def box28422_11_gram36 : Tree 12 := .split 9 0xa940a07442312130a097a974327097407340 0 7 (196800792545668) box28422_11_gram37 box28422_11_gram38
private theorem box28422_11_gram36_checked : box28422_11_gram36.checkToFrom row28422Orientation.signs (fun _ => false) box28422_11_gram35_left = true :=
  Tree.checkToFrom_split_eq box28422_11_gram36_run box28422_11_gram36_left_eq box28422_11_gram36_right_eq box28422_11_gram37_checked box28422_11_gram38_checked

private def box28422_11_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_11_gram35_right.bind (run row28422Orientation.signs 21 0x61977642428164936193827163a9a697a940a0747692423121902130a0979276a9747190927032709740))).map Grid.toRows)
private def box28422_11_gram41_run0 : Option (Grid 12) := box28422_11_gram41_run0Rows.map Grid.ofRows
private theorem box28422_11_gram41_run0_eq : (box28422_11_gram35_right.bind (run row28422Orientation.signs 21 0x61977642428164936193827163a9a697a940a0747692423121902130a0979276a9747190927032709740)) = box28422_11_gram41_run0 := by decide +kernel

private theorem box28422_11_gram41_run : box28422_11_gram35_right.bind (run row28422Orientation.signs 21 0x61977642428164936193827163a9a697a940a0747692423121902130a0979276a9747190927032709740) = box28422_11_gram41_run0 :=
  box28422_11_gram41_run0_eq

private def box28422_11_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_11_gram41_run0 0 0 0 7 (196800792545668) false).map Grid.toRows)
private def box28422_11_gram41_left : Option (Grid 12) := box28422_11_gram41_leftRows.map Grid.ofRows
private theorem box28422_11_gram41_left_eq : splitChild? row28422Orientation.signs box28422_11_gram41_run0 0 0 0 7 (196800792545668) false = box28422_11_gram41_left := by decide +kernel

private def box28422_11_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_11_gram41_run0 0 0 0 7 (196800792545668) true).map Grid.toRows)
private def box28422_11_gram41_right : Option (Grid 12) := box28422_11_gram41_rightRows.map Grid.ofRows
private theorem box28422_11_gram41_right_eq : splitChild? row28422Orientation.signs box28422_11_gram41_run0 0 0 0 7 (196800792545668) true = box28422_11_gram41_right := by decide +kernel

private def box28422_11_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_11_gram41_left.bind (run row28422Orientation.signs 17 0x97609720609792766072769097207620609792766072763276217190327097407340))).map Grid.toRows)
private def box28422_11_gram42_run0 : Option (Grid 12) := box28422_11_gram42_run0Rows.map Grid.ofRows
private theorem box28422_11_gram42_run0_eq : (box28422_11_gram41_left.bind (run row28422Orientation.signs 17 0x97609720609792766072769097207620609792766072763276217190327097407340)) = box28422_11_gram42_run0 := by decide +kernel

private theorem box28422_11_gram42_run : box28422_11_gram41_left.bind (run row28422Orientation.signs 17 0x97609720609792766072769097207620609792766072763276217190327097407340) = box28422_11_gram42_run0 :=
  box28422_11_gram42_run0_eq

def box28422_11_gram42 : Tree 12 := .close 17 0x97609720609792766072769097207620609792766072763276217190327097407340
private theorem box28422_11_gram42_checked : box28422_11_gram42.checkToFrom row28422Orientation.signs (fun _ => false) box28422_11_gram41_left = true :=
  Tree.checkToFrom_close_eq box28422_11_gram42_run (by decide +kernel)

private def box28422_11_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_11_gram41_right.bind (run row28422Orientation.signs 17 0x97609720927660727690972076206097927660727632762171903270974073409720))).map Grid.toRows)
private def box28422_11_gram43_run0 : Option (Grid 12) := box28422_11_gram43_run0Rows.map Grid.ofRows
private theorem box28422_11_gram43_run0_eq : (box28422_11_gram41_right.bind (run row28422Orientation.signs 17 0x97609720927660727690972076206097927660727632762171903270974073409720)) = box28422_11_gram43_run0 := by decide +kernel

private theorem box28422_11_gram43_run : box28422_11_gram41_right.bind (run row28422Orientation.signs 17 0x97609720927660727690972076206097927660727632762171903270974073409720) = box28422_11_gram43_run0 :=
  box28422_11_gram43_run0_eq

def box28422_11_gram43 : Tree 12 := .close 17 0x97609720927660727690972076206097927660727632762171903270974073409720
private theorem box28422_11_gram43_checked : box28422_11_gram43.checkToFrom row28422Orientation.signs (fun _ => false) box28422_11_gram41_right = true :=
  Tree.checkToFrom_close_eq box28422_11_gram43_run (by decide +kernel)

def box28422_11_gram41 : Tree 12 := .split 21 0x61977642428164936193827163a9a697a940a0747692423121902130a0979276a9747190927032709740 0 7 (196800792545668) box28422_11_gram42 box28422_11_gram43
private theorem box28422_11_gram41_checked : box28422_11_gram41.checkToFrom row28422Orientation.signs (fun _ => false) box28422_11_gram35_right = true :=
  Tree.checkToFrom_split_eq box28422_11_gram41_run box28422_11_gram41_left_eq box28422_11_gram41_right_eq box28422_11_gram42_checked box28422_11_gram43_checked

def box28422_11_gram35 : Tree 12 := .split 2 0x63907320 4 7 (-94017899261327) box28422_11_gram36 box28422_11_gram41
private theorem box28422_11_gram35_checked : box28422_11_gram35.checkToFrom row28422Orientation.signs (fun _ => false) box28422_11_gram31_right = true :=
  Tree.checkToFrom_split_eq box28422_11_gram35_run box28422_11_gram35_left_eq box28422_11_gram35_right_eq box28422_11_gram36_checked box28422_11_gram41_checked

def box28422_11_gram31 : Tree 12 := .split 1 0x42a7 0 7 (185380471069630) box28422_11_gram32 box28422_11_gram35
private theorem box28422_11_gram31_checked : box28422_11_gram31.checkToFrom row28422Orientation.signs (fun _ => false) box28422_11_gram30_left = true :=
  Tree.checkToFrom_split_eq box28422_11_gram31_run box28422_11_gram31_left_eq box28422_11_gram31_right_eq box28422_11_gram32_checked box28422_11_gram35_checked

private def box28422_11_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_11_gram30_right.bind (run row28422Orientation.signs 32 0x90646472607276427091978174814281827164907190219042802180813064976097927680747692647260727091978192814281987182714271719021909270927671847692978171909740))).map Grid.toRows)
private def box28422_11_gram44_run0 : Option (Grid 12) := box28422_11_gram44_run0Rows.map Grid.ofRows
private theorem box28422_11_gram44_run0_eq : (box28422_11_gram30_right.bind (run row28422Orientation.signs 32 0x90646472607276427091978174814281827164907190219042802180813064976097927680747692647260727091978192814281987182714271719021909270927671847692978171909740)) = box28422_11_gram44_run0 := by decide +kernel

private def box28422_11_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_11_gram44_run0.bind (run row28422Orientation.signs 6 0x906464726072764270919781))).map Grid.toRows)
private def box28422_11_gram44_run32 : Option (Grid 12) := box28422_11_gram44_run32Rows.map Grid.ofRows
private theorem box28422_11_gram44_run32_eq : (box28422_11_gram44_run0.bind (run row28422Orientation.signs 6 0x906464726072764270919781)) = box28422_11_gram44_run32 := by decide +kernel

private theorem box28422_11_gram44_run : box28422_11_gram30_right.bind (run row28422Orientation.signs 38 0x90646472607276427091978174814281827164907190219042802180813064976097927680747692647260727091978192814281987182714271719021909270927671847692978171909740) = box28422_11_gram44_run32 :=
  run_from_eq row28422Orientation.signs 32 6 0x90646472607276427091978174814281827164907190219042802180813064976097927680747692647260727091978192814281987182714271719021909270927671847692978171909740 box28422_11_gram44_run0_eq (box28422_11_gram44_run32_eq)

def box28422_11_gram44 : Tree 12 := .close 38 0x90646472607276427091978174814281827164907190219042802180813064976097927680747692647260727091978192814281987182714271719021909270927671847692978171909740
private theorem box28422_11_gram44_checked : box28422_11_gram44.checkToFrom row28422Orientation.signs (fun _ => false) box28422_11_gram30_right = true :=
  Tree.checkToFrom_close_eq box28422_11_gram44_run (by decide +kernel)

def box28422_11_gram30 : Tree 12 := .split 6 0x978171909781719097407120 4 7 (-71177256309251) box28422_11_gram31 box28422_11_gram44
private theorem box28422_11_gram30_checked : box28422_11_gram30.checkToFrom row28422Orientation.signs (fun _ => false) box28422_11_gram26_right = true :=
  Tree.checkToFrom_split_eq box28422_11_gram30_run box28422_11_gram30_left_eq box28422_11_gram30_right_eq box28422_11_gram31_checked box28422_11_gram44_checked

def box28422_11_gram26 : Tree 12 := .split 0 0x0 0 7 (162539828117554) box28422_11_gram27 box28422_11_gram30
theorem box28422_11_gram26_checked : box28422_11_gram26.checkToFrom row28422Orientation.signs (fun _ => false) box28422_11_gram6_right = true :=
  Tree.checkToFrom_split_eq box28422_11_gram26_run box28422_11_gram26_left_eq box28422_11_gram26_right_eq box28422_11_gram27_checked box28422_11_gram30_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
