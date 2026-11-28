module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box05.Bounds

/-! # Gram checks for row 21995 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box21995_5_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_5_gram93_right.bind (run row21995Orientation.signs 1 0x98b1))).map Grid.toRows)
private def box21995_5_gram115_run0 : Option (Grid 12) := box21995_5_gram115_run0Rows.map Grid.ofRows
private theorem box21995_5_gram115_run0_eq : (box21995_5_gram93_right.bind (run row21995Orientation.signs 1 0x98b1)) = box21995_5_gram115_run0 := by decide +kernel

private theorem box21995_5_gram115_run : box21995_5_gram93_right.bind (run row21995Orientation.signs 1 0x98b1) = box21995_5_gram115_run0 :=
  box21995_5_gram115_run0_eq

private def box21995_5_gram115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_5_gram115_run0 0 0 0 5 (184471777903999) false).map Grid.toRows)
private def box21995_5_gram115_left : Option (Grid 12) := box21995_5_gram115_leftRows.map Grid.ofRows
private theorem box21995_5_gram115_left_eq : splitChild? row21995Orientation.signs box21995_5_gram115_run0 0 0 0 5 (184471777903999) false = box21995_5_gram115_left := by decide +kernel

private def box21995_5_gram115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_5_gram115_run0 0 0 0 5 (184471777903999) true).map Grid.toRows)
private def box21995_5_gram115_right : Option (Grid 12) := box21995_5_gram115_rightRows.map Grid.ofRows
private theorem box21995_5_gram115_right_eq : splitChild? row21995Orientation.signs box21995_5_gram115_run0 0 0 0 5 (184471777903999) true = box21995_5_gram115_right := by decide +kernel

private def box21995_5_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_5_gram115_left.bind (run row21995Orientation.signs 32 0xb0949074b064906460b2409197819871b04194b0b6a0b4a0b690b46094609740a64074ba40baa0977194a0914091978194719741b4609460712074ba71947053a0b260b2b7327491b690b46094602130321074baa1b997b87385b25360b2b732753291b0b690b490b390213032107385b2537032b351b251b051325021505310))).map Grid.toRows)
private def box21995_5_gram116_run0 : Option (Grid 12) := box21995_5_gram116_run0Rows.map Grid.ofRows
private theorem box21995_5_gram116_run0_eq : (box21995_5_gram115_left.bind (run row21995Orientation.signs 32 0xb0949074b064906460b2409197819871b04194b0b6a0b4a0b690b46094609740a64074ba40baa0977194a0914091978194719741b4609460712074ba71947053a0b260b2b7327491b690b46094602130321074baa1b997b87385b25360b2b732753291b0b690b490b390213032107385b2537032b351b251b051325021505310)) = box21995_5_gram116_run0 := by decide +kernel

private def box21995_5_gram116_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_5_gram116_run0.bind (run row21995Orientation.signs 32 0xb0949074b064906460b2409197819871b04194b0b6a0b4a0b690b46094609740a64074ba40baa0977194a0914091978194719741b4609460712074ba71947053))).map Grid.toRows)
private def box21995_5_gram116_run32 : Option (Grid 12) := box21995_5_gram116_run32Rows.map Grid.ofRows
private theorem box21995_5_gram116_run32_eq : (box21995_5_gram116_run0.bind (run row21995Orientation.signs 32 0xb0949074b064906460b2409197819871b04194b0b6a0b4a0b690b46094609740a64074ba40baa0977194a0914091978194719741b4609460712074ba71947053)) = box21995_5_gram116_run32 := by decide +kernel

private theorem box21995_5_gram116_run : box21995_5_gram115_left.bind (run row21995Orientation.signs 64 0xb0949074b064906460b2409197819871b04194b0b6a0b4a0b690b46094609740a64074ba40baa0977194a0914091978194719741b4609460712074ba71947053a0b260b2b7327491b690b46094602130321074baa1b997b87385b25360b2b732753291b0b690b490b390213032107385b2537032b351b251b051325021505310) = box21995_5_gram116_run32 :=
  run_from_eq row21995Orientation.signs 32 32 0xb0949074b064906460b2409197819871b04194b0b6a0b4a0b690b46094609740a64074ba40baa0977194a0914091978194719741b4609460712074ba71947053a0b260b2b7327491b690b46094602130321074baa1b997b87385b25360b2b732753291b0b690b490b390213032107385b2537032b351b251b051325021505310 box21995_5_gram116_run0_eq (box21995_5_gram116_run32_eq)

def box21995_5_gram116 : Tree 12 := .close 64 0xb0949074b064906460b2409197819871b04194b0b6a0b4a0b690b46094609740a64074ba40baa0977194a0914091978194719741b4609460712074ba71947053a0b260b2b7327491b690b46094602130321074baa1b997b87385b25360b2b732753291b0b690b490b390213032107385b2537032b351b251b051325021505310
private theorem box21995_5_gram116_checked : box21995_5_gram116.checkToFrom row21995Orientation.signs (fun _ => false) box21995_5_gram115_left = true :=
  Tree.checkToFrom_close_eq box21995_5_gram116_run (by decide +kernel)

private def box21995_5_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_5_gram115_right.bind (run row21995Orientation.signs 14 0x3210215360b2b69060b2b253b690321073852153b351b05121505310))).map Grid.toRows)
private def box21995_5_gram117_run0 : Option (Grid 12) := box21995_5_gram117_run0Rows.map Grid.ofRows
private theorem box21995_5_gram117_run0_eq : (box21995_5_gram115_right.bind (run row21995Orientation.signs 14 0x3210215360b2b69060b2b253b690321073852153b351b05121505310)) = box21995_5_gram117_run0 := by decide +kernel

private theorem box21995_5_gram117_run : box21995_5_gram115_right.bind (run row21995Orientation.signs 14 0x3210215360b2b69060b2b253b690321073852153b351b05121505310) = box21995_5_gram117_run0 :=
  box21995_5_gram117_run0_eq

private def box21995_5_gram117_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_5_gram117_run0 0 0 1 11 (147560453473102) false).map Grid.toRows)
private def box21995_5_gram117_left : Option (Grid 12) := box21995_5_gram117_leftRows.map Grid.ofRows
private theorem box21995_5_gram117_left_eq : splitChild? row21995Orientation.signs box21995_5_gram117_run0 0 0 1 11 (147560453473102) false = box21995_5_gram117_left := by decide +kernel

private def box21995_5_gram117_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_5_gram117_run0 0 0 1 11 (147560453473102) true).map Grid.toRows)
private def box21995_5_gram117_right : Option (Grid 12) := box21995_5_gram117_rightRows.map Grid.ofRows
private theorem box21995_5_gram117_right_eq : splitChild? row21995Orientation.signs box21995_5_gram117_run0 0 0 1 11 (147560453473102) true = box21995_5_gram117_right := by decide +kernel

private def box21995_5_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_5_gram117_left.bind (run row21995Orientation.signs 28 0x74bab690b460946097b8709460b2b690b72074ba709460b2b690b460946074ba60b2b69097b860b2b73291b0b690b49098b3b253b351b051))).map Grid.toRows)
private def box21995_5_gram118_run0 : Option (Grid 12) := box21995_5_gram118_run0Rows.map Grid.ofRows
private theorem box21995_5_gram118_run0_eq : (box21995_5_gram117_left.bind (run row21995Orientation.signs 28 0x74bab690b460946097b8709460b2b690b72074ba709460b2b690b460946074ba60b2b69097b860b2b73291b0b690b49098b3b253b351b051)) = box21995_5_gram118_run0 := by decide +kernel

private theorem box21995_5_gram118_run : box21995_5_gram117_left.bind (run row21995Orientation.signs 28 0x74bab690b460946097b8709460b2b690b72074ba709460b2b690b460946074ba60b2b69097b860b2b73291b0b690b49098b3b253b351b051) = box21995_5_gram118_run0 :=
  box21995_5_gram118_run0_eq

private def box21995_5_gram118_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_5_gram118_run0 0 0 0 5 (195238138242054) false).map Grid.toRows)
private def box21995_5_gram118_left : Option (Grid 12) := box21995_5_gram118_leftRows.map Grid.ofRows
private theorem box21995_5_gram118_left_eq : splitChild? row21995Orientation.signs box21995_5_gram118_run0 0 0 0 5 (195238138242054) false = box21995_5_gram118_left := by decide +kernel

private def box21995_5_gram118_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_5_gram118_run0 0 0 0 5 (195238138242054) true).map Grid.toRows)
private def box21995_5_gram118_right : Option (Grid 12) := box21995_5_gram118_rightRows.map Grid.ofRows
private theorem box21995_5_gram118_right_eq : splitChild? row21995Orientation.signs box21995_5_gram118_run0 0 0 0 5 (195238138242054) true = box21995_5_gram118_right := by decide +kernel

private def box21995_5_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_5_gram118_left.bind (run row21995Orientation.signs 32 0x9460941040baa09797a47094917460b27491409197819471974191b0b690b460712074ba97b8719498b3b753b253715370537491b351b051b4602150b7205310))).map Grid.toRows)
private def box21995_5_gram119_run0 : Option (Grid 12) := box21995_5_gram119_run0Rows.map Grid.ofRows
private theorem box21995_5_gram119_run0_eq : (box21995_5_gram118_left.bind (run row21995Orientation.signs 32 0x9460941040baa09797a47094917460b27491409197819471974191b0b690b460712074ba97b8719498b3b753b253715370537491b351b051b4602150b7205310)) = box21995_5_gram119_run0 := by decide +kernel

private theorem box21995_5_gram119_run : box21995_5_gram118_left.bind (run row21995Orientation.signs 32 0x9460941040baa09797a47094917460b27491409197819471974191b0b690b460712074ba97b8719498b3b753b253715370537491b351b051b4602150b7205310) = box21995_5_gram119_run0 :=
  box21995_5_gram119_run0_eq

def box21995_5_gram119 : Tree 12 := .close 32 0x9460941040baa09797a47094917460b27491409197819471974191b0b690b460712074ba97b8719498b3b753b253715370537491b351b051b4602150b7205310
private theorem box21995_5_gram119_checked : box21995_5_gram119.checkToFrom row21995Orientation.signs (fun _ => false) box21995_5_gram118_left = true :=
  Tree.checkToFrom_close_eq box21995_5_gram119_run (by decide +kernel)

private def box21995_5_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_5_gram118_right.bind (run row21995Orientation.signs 27 0xa197a19491747132749197819471974191b09460321074ba97b8719498b39083b7537153805360b271327491b351b051215071205310))).map Grid.toRows)
private def box21995_5_gram120_run0 : Option (Grid 12) := box21995_5_gram120_run0Rows.map Grid.ofRows
private theorem box21995_5_gram120_run0_eq : (box21995_5_gram118_right.bind (run row21995Orientation.signs 27 0xa197a19491747132749197819471974191b09460321074ba97b8719498b39083b7537153805360b271327491b351b051215071205310)) = box21995_5_gram120_run0 := by decide +kernel

private theorem box21995_5_gram120_run : box21995_5_gram118_right.bind (run row21995Orientation.signs 27 0xa197a19491747132749197819471974191b09460321074ba97b8719498b39083b7537153805360b271327491b351b051215071205310) = box21995_5_gram120_run0 :=
  box21995_5_gram120_run0_eq

def box21995_5_gram120 : Tree 12 := .close 27 0xa197a19491747132749197819471974191b09460321074ba97b8719498b39083b7537153805360b271327491b351b051215071205310
private theorem box21995_5_gram120_checked : box21995_5_gram120.checkToFrom row21995Orientation.signs (fun _ => false) box21995_5_gram118_right = true :=
  Tree.checkToFrom_close_eq box21995_5_gram120_run (by decide +kernel)

def box21995_5_gram118 : Tree 12 := .split 28 0x74bab690b460946097b8709460b2b690b72074ba709460b2b690b460946074ba60b2b69097b860b2b73291b0b690b49098b3b253b351b051 0 5 (195238138242054) box21995_5_gram119 box21995_5_gram120
private theorem box21995_5_gram118_checked : box21995_5_gram118.checkToFrom row21995Orientation.signs (fun _ => false) box21995_5_gram117_left = true :=
  Tree.checkToFrom_split_eq box21995_5_gram118_run box21995_5_gram118_left_eq box21995_5_gram118_right_eq box21995_5_gram119_checked box21995_5_gram120_checked

private def box21995_5_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_5_gram117_right.bind (run row21995Orientation.signs 32 0x40a994a790a7a09797a4a0947491a091409197819471a94197417190946074ba97b8a0977194709460b2b732409132b0b6907490b460946074baa1b997b891b59583b753b25360b298b1b351b051b690b460))).map Grid.toRows)
private def box21995_5_gram121_run0 : Option (Grid 12) := box21995_5_gram121_run0Rows.map Grid.ofRows
private theorem box21995_5_gram121_run0_eq : (box21995_5_gram117_right.bind (run row21995Orientation.signs 32 0x40a994a790a7a09797a4a0947491a091409197819471a94197417190946074ba97b8a0977194709460b2b732409132b0b6907490b460946074baa1b997b891b59583b753b25360b298b1b351b051b690b460)) = box21995_5_gram121_run0 := by decide +kernel

private def box21995_5_gram121_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_5_gram121_run0.bind (run row21995Orientation.signs 9 0x40a994a790a7a09797a4a0947491a0914091))).map Grid.toRows)
private def box21995_5_gram121_run32 : Option (Grid 12) := box21995_5_gram121_run32Rows.map Grid.ofRows
private theorem box21995_5_gram121_run32_eq : (box21995_5_gram121_run0.bind (run row21995Orientation.signs 9 0x40a994a790a7a09797a4a0947491a0914091)) = box21995_5_gram121_run32 := by decide +kernel

private theorem box21995_5_gram121_run : box21995_5_gram117_right.bind (run row21995Orientation.signs 41 0x40a994a790a7a09797a4a0947491a091409197819471a94197417190946074ba97b8a0977194709460b2b732409132b0b6907490b460946074baa1b997b891b59583b753b25360b298b1b351b051b690b460) = box21995_5_gram121_run32 :=
  run_from_eq row21995Orientation.signs 32 9 0x40a994a790a7a09797a4a0947491a091409197819471a94197417190946074ba97b8a0977194709460b2b732409132b0b6907490b460946074baa1b997b891b59583b753b25360b298b1b351b051b690b460 box21995_5_gram121_run0_eq (box21995_5_gram121_run32_eq)

def box21995_5_gram121 : Tree 12 := .close 41 0x40a994a790a7a09797a4a0947491a091409197819471a94197417190946074ba97b8a0977194709460b2b732409132b0b6907490b460946074baa1b997b891b59583b753b25360b298b1b351b051b690b460
private theorem box21995_5_gram121_checked : box21995_5_gram121.checkToFrom row21995Orientation.signs (fun _ => false) box21995_5_gram117_right = true :=
  Tree.checkToFrom_close_eq box21995_5_gram121_run (by decide +kernel)

def box21995_5_gram117 : Tree 12 := .split 14 0x3210215360b2b69060b2b253b690321073852153b351b05121505310 1 11 (147560453473102) box21995_5_gram118 box21995_5_gram121
private theorem box21995_5_gram117_checked : box21995_5_gram117.checkToFrom row21995Orientation.signs (fun _ => false) box21995_5_gram115_right = true :=
  Tree.checkToFrom_split_eq box21995_5_gram117_run box21995_5_gram117_left_eq box21995_5_gram117_right_eq box21995_5_gram118_checked box21995_5_gram121_checked

def box21995_5_gram115 : Tree 12 := .split 1 0x98b1 0 5 (184471777903999) box21995_5_gram116 box21995_5_gram117
theorem box21995_5_gram115_checked : box21995_5_gram115.checkToFrom row21995Orientation.signs (fun _ => false) box21995_5_gram93_right = true :=
  Tree.checkToFrom_split_eq box21995_5_gram115_run box21995_5_gram115_left_eq box21995_5_gram115_right_eq box21995_5_gram116_checked box21995_5_gram117_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
