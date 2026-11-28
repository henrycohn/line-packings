module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box13.Bounds

/-! # Gram checks for row 21995 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box21995_13_gram444_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram432_right.bind (run row21995Orientation.signs 5 0x73858053325021505310))).map Grid.toRows)
private def box21995_13_gram444_run0 : Option (Grid 12) := box21995_13_gram444_run0Rows.map Grid.ofRows
private theorem box21995_13_gram444_run0_eq : (box21995_13_gram432_right.bind (run row21995Orientation.signs 5 0x73858053325021505310)) = box21995_13_gram444_run0 := by decide +kernel

private theorem box21995_13_gram444_run : box21995_13_gram432_right.bind (run row21995Orientation.signs 5 0x73858053325021505310) = box21995_13_gram444_run0 :=
  box21995_13_gram444_run0_eq

private def box21995_13_gram444_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram444_run0 0 0 1 11 (131621663323915) false).map Grid.toRows)
private def box21995_13_gram444_left : Option (Grid 12) := box21995_13_gram444_leftRows.map Grid.ofRows
private theorem box21995_13_gram444_left_eq : splitChild? row21995Orientation.signs box21995_13_gram444_run0 0 0 1 11 (131621663323915) false = box21995_13_gram444_left := by decide +kernel

private def box21995_13_gram444_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram444_run0 0 0 1 11 (131621663323915) true).map Grid.toRows)
private def box21995_13_gram444_right : Option (Grid 12) := box21995_13_gram444_rightRows.map Grid.ofRows
private theorem box21995_13_gram444_right_eq : splitChild? row21995Orientation.signs box21995_13_gram444_run0 0 0 1 11 (131621663323915) true = box21995_13_gram444_right := by decide +kernel

private def box21995_13_gram445_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram444_left.bind (run row21995Orientation.signs 15 0xb69060b2b69060b2b69060b2b690a1b9908391b080b3b253b351b251b051))).map Grid.toRows)
private def box21995_13_gram445_run0 : Option (Grid 12) := box21995_13_gram445_run0Rows.map Grid.ofRows
private theorem box21995_13_gram445_run0_eq : (box21995_13_gram444_left.bind (run row21995Orientation.signs 15 0xb69060b2b69060b2b69060b2b690a1b9908391b080b3b253b351b251b051)) = box21995_13_gram445_run0 := by decide +kernel

private theorem box21995_13_gram445_run : box21995_13_gram444_left.bind (run row21995Orientation.signs 15 0xb69060b2b69060b2b69060b2b690a1b9908391b080b3b253b351b251b051) = box21995_13_gram445_run0 :=
  box21995_13_gram445_run0_eq

private def box21995_13_gram445_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram445_run0 0 0 0 5 (203589593897830) false).map Grid.toRows)
private def box21995_13_gram445_left : Option (Grid 12) := box21995_13_gram445_leftRows.map Grid.ofRows
private theorem box21995_13_gram445_left_eq : splitChild? row21995Orientation.signs box21995_13_gram445_run0 0 0 0 5 (203589593897830) false = box21995_13_gram445_left := by decide +kernel

private def box21995_13_gram445_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram445_run0 0 0 0 5 (203589593897830) true).map Grid.toRows)
private def box21995_13_gram445_right : Option (Grid 12) := box21995_13_gram445_rightRows.map Grid.ofRows
private theorem box21995_13_gram445_right_eq : splitChild? row21995Orientation.signs box21995_13_gram445_run0 0 0 0 5 (203589593897830) true = box21995_13_gram445_right := by decide +kernel

private def box21995_13_gram446_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram445_left.bind (run row21995Orientation.signs 32 0xa1b4b4a0b460a097a0914091978171949781946074baa097719440919781b460946074ba719440919781b690b460946074ba719460b240919781b690b460946074ba719460b24091b690b460946074ba40919781b460946060b271324091b690946040919460a1b960b24091b78191b0b69094607120321097b8738598b39083b2538153805360b275327032b351b251b051325021505310))).map Grid.toRows)
private def box21995_13_gram446_run0 : Option (Grid 12) := box21995_13_gram446_run0Rows.map Grid.ofRows
private theorem box21995_13_gram446_run0_eq : (box21995_13_gram445_left.bind (run row21995Orientation.signs 32 0xa1b4b4a0b460a097a0914091978171949781946074baa097719440919781b460946074ba719440919781b690b460946074ba719460b240919781b690b460946074ba719460b24091b690b460946074ba40919781b460946060b271324091b690946040919460a1b960b24091b78191b0b69094607120321097b8738598b39083b2538153805360b275327032b351b251b051325021505310)) = box21995_13_gram446_run0 := by decide +kernel

private def box21995_13_gram446_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram446_run0.bind (run row21995Orientation.signs 32 0xa1b4b4a0b460a097a0914091978171949781946074baa097719440919781b460946074ba719440919781b690b460946074ba719460b240919781b690b460946074ba719460b24091b690b460946074ba40919781b4609460))).map Grid.toRows)
private def box21995_13_gram446_run32 : Option (Grid 12) := box21995_13_gram446_run32Rows.map Grid.ofRows
private theorem box21995_13_gram446_run32_eq : (box21995_13_gram446_run0.bind (run row21995Orientation.signs 32 0xa1b4b4a0b460a097a0914091978171949781946074baa097719440919781b460946074ba719440919781b690b460946074ba719460b240919781b690b460946074ba719460b24091b690b460946074ba40919781b4609460)) = box21995_13_gram446_run32 := by decide +kernel

private def box21995_13_gram446_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram446_run32.bind (run row21995Orientation.signs 12 0xa1b4b4a0b460a097a0914091978171949781946074baa097))).map Grid.toRows)
private def box21995_13_gram446_run64 : Option (Grid 12) := box21995_13_gram446_run64Rows.map Grid.ofRows
private theorem box21995_13_gram446_run64_eq : (box21995_13_gram446_run32.bind (run row21995Orientation.signs 12 0xa1b4b4a0b460a097a0914091978171949781946074baa097)) = box21995_13_gram446_run64 := by decide +kernel

private theorem box21995_13_gram446_run : box21995_13_gram445_left.bind (run row21995Orientation.signs 76 0xa1b4b4a0b460a097a0914091978171949781946074baa097719440919781b460946074ba719440919781b690b460946074ba719460b240919781b690b460946074ba719460b24091b690b460946074ba40919781b460946060b271324091b690946040919460a1b960b24091b78191b0b69094607120321097b8738598b39083b2538153805360b275327032b351b251b051325021505310) = box21995_13_gram446_run64 :=
  run_from_eq row21995Orientation.signs 32 44 0xa1b4b4a0b460a097a0914091978171949781946074baa097719440919781b460946074ba719440919781b690b460946074ba719460b240919781b690b460946074ba719460b24091b690b460946074ba40919781b460946060b271324091b690946040919460a1b960b24091b78191b0b69094607120321097b8738598b39083b2538153805360b275327032b351b251b051325021505310 box21995_13_gram446_run0_eq (run_from_eq row21995Orientation.signs 32 12 0xa1b4b4a0b460a097a0914091978171949781946074baa097719440919781b460946074ba719440919781b690b460946074ba719460b240919781b690b460946074ba719460b24091b690b460946074ba40919781b4609460 box21995_13_gram446_run32_eq (box21995_13_gram446_run64_eq))

private def box21995_13_gram446_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram446_run64 0 0 1 11 (128886416712820) false).map Grid.toRows)
private def box21995_13_gram446_left : Option (Grid 12) := box21995_13_gram446_leftRows.map Grid.ofRows
private theorem box21995_13_gram446_left_eq : splitChild? row21995Orientation.signs box21995_13_gram446_run64 0 0 1 11 (128886416712820) false = box21995_13_gram446_left := by decide +kernel

private def box21995_13_gram446_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram446_run64 0 0 1 11 (128886416712820) true).map Grid.toRows)
private def box21995_13_gram446_right : Option (Grid 12) := box21995_13_gram446_rightRows.map Grid.ofRows
private theorem box21995_13_gram446_right_eq : splitChild? row21995Orientation.signs box21995_13_gram446_run64 0 0 1 11 (128886416712820) true = box21995_13_gram446_right := by decide +kernel

private def box21995_13_gram447_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram446_left.bind (run row21995Orientation.signs 32 0xa352a5b1a2b1a27171baa3b8a187b7a471a4a194815374919781a8b0b4a0a390a190b4609460b72074baa1b970a9a0977194a09485b3a2b380b3b253815360b2a0b1a0914091978191b0b690b4609460b31074baa3b9a16498b385b3b25360b2b781b351b251b05161b0a690))).map Grid.toRows)
private def box21995_13_gram447_run0 : Option (Grid 12) := box21995_13_gram447_run0Rows.map Grid.ofRows
private theorem box21995_13_gram447_run0_eq : (box21995_13_gram446_left.bind (run row21995Orientation.signs 32 0xa352a5b1a2b1a27171baa3b8a187b7a471a4a194815374919781a8b0b4a0a390a190b4609460b72074baa1b970a9a0977194a09485b3a2b380b3b253815360b2a0b1a0914091978191b0b690b4609460b31074baa3b9a16498b385b3b25360b2b781b351b251b05161b0a690)) = box21995_13_gram447_run0 := by decide +kernel

private def box21995_13_gram447_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram447_run0.bind (run row21995Orientation.signs 22 0xa352a5b1a2b1a27171baa3b8a187b7a471a4a194815374919781a8b0b4a0a390a190b4609460b72074baa1b9))).map Grid.toRows)
private def box21995_13_gram447_run32 : Option (Grid 12) := box21995_13_gram447_run32Rows.map Grid.ofRows
private theorem box21995_13_gram447_run32_eq : (box21995_13_gram447_run0.bind (run row21995Orientation.signs 22 0xa352a5b1a2b1a27171baa3b8a187b7a471a4a194815374919781a8b0b4a0a390a190b4609460b72074baa1b9)) = box21995_13_gram447_run32 := by decide +kernel

private theorem box21995_13_gram447_run : box21995_13_gram446_left.bind (run row21995Orientation.signs 54 0xa352a5b1a2b1a27171baa3b8a187b7a471a4a194815374919781a8b0b4a0a390a190b4609460b72074baa1b970a9a0977194a09485b3a2b380b3b253815360b2a0b1a0914091978191b0b690b4609460b31074baa3b9a16498b385b3b25360b2b781b351b251b05161b0a690) = box21995_13_gram447_run32 :=
  run_from_eq row21995Orientation.signs 32 22 0xa352a5b1a2b1a27171baa3b8a187b7a471a4a194815374919781a8b0b4a0a390a190b4609460b72074baa1b970a9a0977194a09485b3a2b380b3b253815360b2a0b1a0914091978191b0b690b4609460b31074baa3b9a16498b385b3b25360b2b781b351b251b05161b0a690 box21995_13_gram447_run0_eq (box21995_13_gram447_run32_eq)

def box21995_13_gram447 : Tree 12 := .close 54 0xa352a5b1a2b1a27171baa3b8a187b7a471a4a194815374919781a8b0b4a0a390a190b4609460b72074baa1b970a9a0977194a09485b3a2b380b3b253815360b2a0b1a0914091978191b0b690b4609460b31074baa3b9a16498b385b3b25360b2b781b351b251b05161b0a690
private theorem box21995_13_gram447_checked : box21995_13_gram447.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram446_left = true :=
  Tree.checkToFrom_close_eq box21995_13_gram447_run (by decide +kernel)

private def box21995_13_gram448_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram446_right.bind (run row21995Orientation.signs 32 0xa532a5b1a2b1a271a35171baa3b9a187b7a471a4a194a5b3a2b3a893b2538153a5b174919781a9b0a3b0a1b091b0b4a0b4609460b720b31074baa3b9a1b970a9a09498b385b3b25360b2a0b1a0914091b7819781b351b251b05191b0))).map Grid.toRows)
private def box21995_13_gram448_run0 : Option (Grid 12) := box21995_13_gram448_run0Rows.map Grid.ofRows
private theorem box21995_13_gram448_run0_eq : (box21995_13_gram446_right.bind (run row21995Orientation.signs 32 0xa532a5b1a2b1a271a35171baa3b9a187b7a471a4a194a5b3a2b3a893b2538153a5b174919781a9b0a3b0a1b091b0b4a0b4609460b720b31074baa3b9a1b970a9a09498b385b3b25360b2a0b1a0914091b7819781b351b251b05191b0)) = box21995_13_gram448_run0 := by decide +kernel

private def box21995_13_gram448_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram448_run0.bind (run row21995Orientation.signs 14 0xa532a5b1a2b1a271a35171baa3b9a187b7a471a4a194a5b3a2b3a893))).map Grid.toRows)
private def box21995_13_gram448_run32 : Option (Grid 12) := box21995_13_gram448_run32Rows.map Grid.ofRows
private theorem box21995_13_gram448_run32_eq : (box21995_13_gram448_run0.bind (run row21995Orientation.signs 14 0xa532a5b1a2b1a271a35171baa3b9a187b7a471a4a194a5b3a2b3a893)) = box21995_13_gram448_run32 := by decide +kernel

private theorem box21995_13_gram448_run : box21995_13_gram446_right.bind (run row21995Orientation.signs 46 0xa532a5b1a2b1a271a35171baa3b9a187b7a471a4a194a5b3a2b3a893b2538153a5b174919781a9b0a3b0a1b091b0b4a0b4609460b720b31074baa3b9a1b970a9a09498b385b3b25360b2a0b1a0914091b7819781b351b251b05191b0) = box21995_13_gram448_run32 :=
  run_from_eq row21995Orientation.signs 32 14 0xa532a5b1a2b1a271a35171baa3b9a187b7a471a4a194a5b3a2b3a893b2538153a5b174919781a9b0a3b0a1b091b0b4a0b4609460b720b31074baa3b9a1b970a9a09498b385b3b25360b2a0b1a0914091b7819781b351b251b05191b0 box21995_13_gram448_run0_eq (box21995_13_gram448_run32_eq)

def box21995_13_gram448 : Tree 12 := .close 46 0xa532a5b1a2b1a271a35171baa3b9a187b7a471a4a194a5b3a2b3a893b2538153a5b174919781a9b0a3b0a1b091b0b4a0b4609460b720b31074baa3b9a1b970a9a09498b385b3b25360b2a0b1a0914091b7819781b351b251b05191b0
private theorem box21995_13_gram448_checked : box21995_13_gram448.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram446_right = true :=
  Tree.checkToFrom_close_eq box21995_13_gram448_run (by decide +kernel)

def box21995_13_gram446 : Tree 12 := .split 76 0xa1b4b4a0b460a097a0914091978171949781946074baa097719440919781b460946074ba719440919781b690b460946074ba719460b240919781b690b460946074ba719460b24091b690b460946074ba40919781b460946060b271324091b690946040919460a1b960b24091b78191b0b69094607120321097b8738598b39083b2538153805360b275327032b351b251b051325021505310 1 11 (128886416712820) box21995_13_gram447 box21995_13_gram448
private theorem box21995_13_gram446_checked : box21995_13_gram446.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram445_left = true :=
  Tree.checkToFrom_split_eq box21995_13_gram446_run box21995_13_gram446_left_eq box21995_13_gram446_right_eq box21995_13_gram447_checked box21995_13_gram448_checked

private def box21995_13_gram449_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram445_right.bind (run row21995Orientation.signs 32 0xa187a875a1947532a5b1a891946071baa194a164409191b061b0b690a6909460a097908360b2a0914091b781978191b0b6909460b72071203210a0b997b8718598b385b380b39083b25381538053a0b260b275327032b351b251b051325021505310))).map Grid.toRows)
private def box21995_13_gram449_run0 : Option (Grid 12) := box21995_13_gram449_run0Rows.map Grid.ofRows
private theorem box21995_13_gram449_run0_eq : (box21995_13_gram445_right.bind (run row21995Orientation.signs 32 0xa187a875a1947532a5b1a891946071baa194a164409191b061b0b690a6909460a097908360b2a0914091b781978191b0b6909460b72071203210a0b997b8718598b385b380b39083b25381538053a0b260b275327032b351b251b051325021505310)) = box21995_13_gram449_run0 := by decide +kernel

private def box21995_13_gram449_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram449_run0.bind (run row21995Orientation.signs 17 0xa187a875a1947532a5b1a891946071baa194a164409191b061b0b690a6909460a097))).map Grid.toRows)
private def box21995_13_gram449_run32 : Option (Grid 12) := box21995_13_gram449_run32Rows.map Grid.ofRows
private theorem box21995_13_gram449_run32_eq : (box21995_13_gram449_run0.bind (run row21995Orientation.signs 17 0xa187a875a1947532a5b1a891946071baa194a164409191b061b0b690a6909460a097)) = box21995_13_gram449_run32 := by decide +kernel

private theorem box21995_13_gram449_run : box21995_13_gram445_right.bind (run row21995Orientation.signs 49 0xa187a875a1947532a5b1a891946071baa194a164409191b061b0b690a6909460a097908360b2a0914091b781978191b0b6909460b72071203210a0b997b8718598b385b380b39083b25381538053a0b260b275327032b351b251b051325021505310) = box21995_13_gram449_run32 :=
  run_from_eq row21995Orientation.signs 32 17 0xa187a875a1947532a5b1a891946071baa194a164409191b061b0b690a6909460a097908360b2a0914091b781978191b0b6909460b72071203210a0b997b8718598b385b380b39083b25381538053a0b260b275327032b351b251b051325021505310 box21995_13_gram449_run0_eq (box21995_13_gram449_run32_eq)

def box21995_13_gram449 : Tree 12 := .close 49 0xa187a875a1947532a5b1a891946071baa194a164409191b061b0b690a6909460a097908360b2a0914091b781978191b0b6909460b72071203210a0b997b8718598b385b380b39083b25381538053a0b260b275327032b351b251b051325021505310
private theorem box21995_13_gram449_checked : box21995_13_gram449.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram445_right = true :=
  Tree.checkToFrom_close_eq box21995_13_gram449_run (by decide +kernel)

def box21995_13_gram445 : Tree 12 := .split 15 0xb69060b2b69060b2b69060b2b690a1b9908391b080b3b253b351b251b051 0 5 (203589593897830) box21995_13_gram446 box21995_13_gram449
private theorem box21995_13_gram445_checked : box21995_13_gram445.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram444_left = true :=
  Tree.checkToFrom_split_eq box21995_13_gram445_run box21995_13_gram445_left_eq box21995_13_gram445_right_eq box21995_13_gram446_checked box21995_13_gram449_checked

private def box21995_13_gram450_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram444_right.bind (run row21995Orientation.signs 15 0xa1b9908360b2b69080b960b2b690908398b380b3b253b351b251b05191b0))).map Grid.toRows)
private def box21995_13_gram450_run0 : Option (Grid 12) := box21995_13_gram450_run0Rows.map Grid.ofRows
private theorem box21995_13_gram450_run0_eq : (box21995_13_gram444_right.bind (run row21995Orientation.signs 15 0xa1b9908360b2b69080b960b2b690908398b380b3b253b351b251b05191b0)) = box21995_13_gram450_run0 := by decide +kernel

private theorem box21995_13_gram450_run : box21995_13_gram444_right.bind (run row21995Orientation.signs 15 0xa1b9908360b2b69080b960b2b690908398b380b3b253b351b251b05191b0) = box21995_13_gram450_run0 :=
  box21995_13_gram450_run0_eq

private def box21995_13_gram450_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram450_run0 0 0 0 5 (203589593897830) false).map Grid.toRows)
private def box21995_13_gram450_left : Option (Grid 12) := box21995_13_gram450_leftRows.map Grid.ofRows
private theorem box21995_13_gram450_left_eq : splitChild? row21995Orientation.signs box21995_13_gram450_run0 0 0 0 5 (203589593897830) false = box21995_13_gram450_left := by decide +kernel

private def box21995_13_gram450_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram450_run0 0 0 0 5 (203589593897830) true).map Grid.toRows)
private def box21995_13_gram450_right : Option (Grid 12) := box21995_13_gram450_rightRows.map Grid.ofRows
private theorem box21995_13_gram450_right_eq : splitChild? row21995Orientation.signs box21995_13_gram450_run0 0 0 0 5 (203589593897830) true = box21995_13_gram450_right := by decide +kernel

private def box21995_13_gram451_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram450_left.bind (run row21995Orientation.signs 32 0xa9719741946074ba71ba97b8a187b7a471a4a19460b2a89174914091a9b0b4a094a0b690a190b4609460b72074ba70a997b8a097a094a06460b240919781a6b0b690a690b4609460b72060b2705275327132a091409191b0b690946071203210a0b997b8738598b39083b25381538053a0b260b275327032b351b251b051b690325021505310))).map Grid.toRows)
private def box21995_13_gram451_run0 : Option (Grid 12) := box21995_13_gram451_run0Rows.map Grid.ofRows
private theorem box21995_13_gram451_run0_eq : (box21995_13_gram450_left.bind (run row21995Orientation.signs 32 0xa9719741946074ba71ba97b8a187b7a471a4a19460b2a89174914091a9b0b4a094a0b690a190b4609460b72074ba70a997b8a097a094a06460b240919781a6b0b690a690b4609460b72060b2705275327132a091409191b0b690946071203210a0b997b8738598b39083b25381538053a0b260b275327032b351b251b051b690325021505310)) = box21995_13_gram451_run0 := by decide +kernel

private def box21995_13_gram451_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram451_run0.bind (run row21995Orientation.signs 32 0xa9719741946074ba71ba97b8a187b7a471a4a19460b2a89174914091a9b0b4a094a0b690a190b4609460b72074ba70a997b8a097a094a06460b240919781a6b0b690a690b460))).map Grid.toRows)
private def box21995_13_gram451_run32 : Option (Grid 12) := box21995_13_gram451_run32Rows.map Grid.ofRows
private theorem box21995_13_gram451_run32_eq : (box21995_13_gram451_run0.bind (run row21995Orientation.signs 32 0xa9719741946074ba71ba97b8a187b7a471a4a19460b2a89174914091a9b0b4a094a0b690a190b4609460b72074ba70a997b8a097a094a06460b240919781a6b0b690a690b460)) = box21995_13_gram451_run32 := by decide +kernel

private def box21995_13_gram451_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram451_run32.bind (run row21995Orientation.signs 3 0xa97197419460))).map Grid.toRows)
private def box21995_13_gram451_run64 : Option (Grid 12) := box21995_13_gram451_run64Rows.map Grid.ofRows
private theorem box21995_13_gram451_run64_eq : (box21995_13_gram451_run32.bind (run row21995Orientation.signs 3 0xa97197419460)) = box21995_13_gram451_run64 := by decide +kernel

private theorem box21995_13_gram451_run : box21995_13_gram450_left.bind (run row21995Orientation.signs 67 0xa9719741946074ba71ba97b8a187b7a471a4a19460b2a89174914091a9b0b4a094a0b690a190b4609460b72074ba70a997b8a097a094a06460b240919781a6b0b690a690b4609460b72060b2705275327132a091409191b0b690946071203210a0b997b8738598b39083b25381538053a0b260b275327032b351b251b051b690325021505310) = box21995_13_gram451_run64 :=
  run_from_eq row21995Orientation.signs 32 35 0xa9719741946074ba71ba97b8a187b7a471a4a19460b2a89174914091a9b0b4a094a0b690a190b4609460b72074ba70a997b8a097a094a06460b240919781a6b0b690a690b4609460b72060b2705275327132a091409191b0b690946071203210a0b997b8738598b39083b25381538053a0b260b275327032b351b251b051b690325021505310 box21995_13_gram451_run0_eq (run_from_eq row21995Orientation.signs 32 3 0xa9719741946074ba71ba97b8a187b7a471a4a19460b2a89174914091a9b0b4a094a0b690a190b4609460b72074ba70a997b8a097a094a06460b240919781a6b0b690a690b460 box21995_13_gram451_run32_eq (box21995_13_gram451_run64_eq))

def box21995_13_gram451 : Tree 12 := .close 67 0xa9719741946074ba71ba97b8a187b7a471a4a19460b2a89174914091a9b0b4a094a0b690a190b4609460b72074ba70a997b8a097a094a06460b240919781a6b0b690a690b4609460b72060b2705275327132a091409191b0b690946071203210a0b997b8738598b39083b25381538053a0b260b275327032b351b251b051b690325021505310
private theorem box21995_13_gram451_checked : box21995_13_gram451.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram450_left = true :=
  Tree.checkToFrom_close_eq box21995_13_gram451_run (by decide +kernel)

private def box21995_13_gram452_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram450_right.bind (run row21995Orientation.signs 32 0xb7a1b7919781b751a1b971a997b8a194a164978191b061b0b690a69094609083b753815360b27132a091409191b0b69094607120321080b39083b2538053a0b260b27032b351b251b051b690325021505310))).map Grid.toRows)
private def box21995_13_gram452_run0 : Option (Grid 12) := box21995_13_gram452_run0Rows.map Grid.ofRows
private theorem box21995_13_gram452_run0_eq : (box21995_13_gram450_right.bind (run row21995Orientation.signs 32 0xb7a1b7919781b751a1b971a997b8a194a164978191b061b0b690a69094609083b753815360b27132a091409191b0b69094607120321080b39083b2538053a0b260b27032b351b251b051b690325021505310)) = box21995_13_gram452_run0 := by decide +kernel

private def box21995_13_gram452_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram452_run0.bind (run row21995Orientation.signs 9 0xb7a1b7919781b751a1b971a997b8a194a164))).map Grid.toRows)
private def box21995_13_gram452_run32 : Option (Grid 12) := box21995_13_gram452_run32Rows.map Grid.ofRows
private theorem box21995_13_gram452_run32_eq : (box21995_13_gram452_run0.bind (run row21995Orientation.signs 9 0xb7a1b7919781b751a1b971a997b8a194a164)) = box21995_13_gram452_run32 := by decide +kernel

private theorem box21995_13_gram452_run : box21995_13_gram450_right.bind (run row21995Orientation.signs 41 0xb7a1b7919781b751a1b971a997b8a194a164978191b061b0b690a69094609083b753815360b27132a091409191b0b69094607120321080b39083b2538053a0b260b27032b351b251b051b690325021505310) = box21995_13_gram452_run32 :=
  run_from_eq row21995Orientation.signs 32 9 0xb7a1b7919781b751a1b971a997b8a194a164978191b061b0b690a69094609083b753815360b27132a091409191b0b69094607120321080b39083b2538053a0b260b27032b351b251b051b690325021505310 box21995_13_gram452_run0_eq (box21995_13_gram452_run32_eq)

def box21995_13_gram452 : Tree 12 := .close 41 0xb7a1b7919781b751a1b971a997b8a194a164978191b061b0b690a69094609083b753815360b27132a091409191b0b69094607120321080b39083b2538053a0b260b27032b351b251b051b690325021505310
private theorem box21995_13_gram452_checked : box21995_13_gram452.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram450_right = true :=
  Tree.checkToFrom_close_eq box21995_13_gram452_run (by decide +kernel)

def box21995_13_gram450 : Tree 12 := .split 15 0xa1b9908360b2b69080b960b2b690908398b380b3b253b351b251b05191b0 0 5 (203589593897830) box21995_13_gram451 box21995_13_gram452
private theorem box21995_13_gram450_checked : box21995_13_gram450.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram444_right = true :=
  Tree.checkToFrom_split_eq box21995_13_gram450_run box21995_13_gram450_left_eq box21995_13_gram450_right_eq box21995_13_gram451_checked box21995_13_gram452_checked

def box21995_13_gram444 : Tree 12 := .split 5 0x73858053325021505310 1 11 (131621663323915) box21995_13_gram445 box21995_13_gram450
theorem box21995_13_gram444_checked : box21995_13_gram444.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram432_right = true :=
  Tree.checkToFrom_split_eq box21995_13_gram444_run box21995_13_gram444_left_eq box21995_13_gram444_right_eq box21995_13_gram445_checked box21995_13_gram450_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
