module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box10.Bounds

/-! # Gram checks for row 21995 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box21995_10_gram191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram190_left.bind (run row21995Orientation.signs 9 0x213032102130321073857032325021505310))).map Grid.toRows)
private def box21995_10_gram191_run0 : Option (Grid 12) := box21995_10_gram191_run0Rows.map Grid.ofRows
private theorem box21995_10_gram191_run0_eq : (box21995_10_gram190_left.bind (run row21995Orientation.signs 9 0x213032102130321073857032325021505310)) = box21995_10_gram191_run0 := by decide +kernel

private theorem box21995_10_gram191_run : box21995_10_gram190_left.bind (run row21995Orientation.signs 9 0x213032102130321073857032325021505310) = box21995_10_gram191_run0 :=
  box21995_10_gram191_run0_eq

private def box21995_10_gram191_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_10_gram191_run0 0 0 1 11 (126285115951732) false).map Grid.toRows)
private def box21995_10_gram191_left : Option (Grid 12) := box21995_10_gram191_leftRows.map Grid.ofRows
private theorem box21995_10_gram191_left_eq : splitChild? row21995Orientation.signs box21995_10_gram191_run0 0 0 1 11 (126285115951732) false = box21995_10_gram191_left := by decide +kernel

private def box21995_10_gram191_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_10_gram191_run0 0 0 1 11 (126285115951732) true).map Grid.toRows)
private def box21995_10_gram191_right : Option (Grid 12) := box21995_10_gram191_rightRows.map Grid.ofRows
private theorem box21995_10_gram191_right_eq : splitChild? row21995Orientation.signs box21995_10_gram191_run0 0 0 1 11 (126285115951732) true = box21995_10_gram191_right := by decide +kernel

private theorem box21995_10_gram192_run : box21995_10_gram191_left.bind (run row21995Orientation.signs 0 0x0) = box21995_10_gram191_left :=
  run_from_zero row21995Orientation.signs 0 box21995_10_gram191_left

private def box21995_10_gram192_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_10_gram191_left 0 0 0 5 (175620698837816) false).map Grid.toRows)
private def box21995_10_gram192_left : Option (Grid 12) := box21995_10_gram192_leftRows.map Grid.ofRows
private theorem box21995_10_gram192_left_eq : splitChild? row21995Orientation.signs box21995_10_gram191_left 0 0 0 5 (175620698837816) false = box21995_10_gram192_left := by decide +kernel

private def box21995_10_gram192_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_10_gram191_left 0 0 0 5 (175620698837816) true).map Grid.toRows)
private def box21995_10_gram192_right : Option (Grid 12) := box21995_10_gram192_rightRows.map Grid.ofRows
private theorem box21995_10_gram192_right_eq : splitChild? row21995Orientation.signs box21995_10_gram191_left 0 0 0 5 (175620698837816) true = box21995_10_gram192_right := by decide +kernel

private def box21995_10_gram193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram192_left.bind (run row21995Orientation.signs 32 0x7132b690213071203210738560b27532b251b69021303210738560b27532b251b6902130321073857532213032107385a0b27532738580537053b251b05121505310))).map Grid.toRows)
private def box21995_10_gram193_run0 : Option (Grid 12) := box21995_10_gram193_run0Rows.map Grid.ofRows
private theorem box21995_10_gram193_run0_eq : (box21995_10_gram192_left.bind (run row21995Orientation.signs 32 0x7132b690213071203210738560b27532b251b69021303210738560b27532b251b6902130321073857532213032107385a0b27532738580537053b251b05121505310)) = box21995_10_gram193_run0 := by decide +kernel

private def box21995_10_gram193_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram193_run0.bind (run row21995Orientation.signs 1 0x7132))).map Grid.toRows)
private def box21995_10_gram193_run32 : Option (Grid 12) := box21995_10_gram193_run32Rows.map Grid.ofRows
private theorem box21995_10_gram193_run32_eq : (box21995_10_gram193_run0.bind (run row21995Orientation.signs 1 0x7132)) = box21995_10_gram193_run32 := by decide +kernel

private theorem box21995_10_gram193_run : box21995_10_gram192_left.bind (run row21995Orientation.signs 33 0x7132b690213071203210738560b27532b251b69021303210738560b27532b251b6902130321073857532213032107385a0b27532738580537053b251b05121505310) = box21995_10_gram193_run32 :=
  run_from_eq row21995Orientation.signs 32 1 0x7132b690213071203210738560b27532b251b69021303210738560b27532b251b6902130321073857532213032107385a0b27532738580537053b251b05121505310 box21995_10_gram193_run0_eq (box21995_10_gram193_run32_eq)

private def box21995_10_gram193_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_10_gram193_run32 0 0 1 11 (120625149446872) false).map Grid.toRows)
private def box21995_10_gram193_left : Option (Grid 12) := box21995_10_gram193_leftRows.map Grid.ofRows
private theorem box21995_10_gram193_left_eq : splitChild? row21995Orientation.signs box21995_10_gram193_run32 0 0 1 11 (120625149446872) false = box21995_10_gram193_left := by decide +kernel

private def box21995_10_gram193_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_10_gram193_run32 0 0 1 11 (120625149446872) true).map Grid.toRows)
private def box21995_10_gram193_right : Option (Grid 12) := box21995_10_gram193_rightRows.map Grid.ofRows
private theorem box21995_10_gram193_right_eq : splitChild? row21995Orientation.signs box21995_10_gram193_run32 0 0 1 11 (120625149446872) true = box21995_10_gram193_right := by decide +kernel

private def box21995_10_gram194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram193_left.bind (run row21995Orientation.signs 30 0xa197a0979741946074baa0877053b732a891b460738560b275329781b69097b8738598b360b2b7327532b32191b0b690b720b31060b290b1b251b051))).map Grid.toRows)
private def box21995_10_gram194_run0 : Option (Grid 12) := box21995_10_gram194_run0Rows.map Grid.ofRows
private theorem box21995_10_gram194_run0_eq : (box21995_10_gram193_left.bind (run row21995Orientation.signs 30 0xa197a0979741946074baa0877053b732a891b460738560b275329781b69097b8738598b360b2b7327532b32191b0b690b720b31060b290b1b251b051)) = box21995_10_gram194_run0 := by decide +kernel

private theorem box21995_10_gram194_run : box21995_10_gram193_left.bind (run row21995Orientation.signs 30 0xa197a0979741946074baa0877053b732a891b460738560b275329781b69097b8738598b360b2b7327532b32191b0b690b720b31060b290b1b251b051) = box21995_10_gram194_run0 :=
  box21995_10_gram194_run0_eq

private def box21995_10_gram194_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_10_gram194_run0 0 0 0 5 (170248868958323) false).map Grid.toRows)
private def box21995_10_gram194_left : Option (Grid 12) := box21995_10_gram194_leftRows.map Grid.ofRows
private theorem box21995_10_gram194_left_eq : splitChild? row21995Orientation.signs box21995_10_gram194_run0 0 0 0 5 (170248868958323) false = box21995_10_gram194_left := by decide +kernel

private def box21995_10_gram194_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_10_gram194_run0 0 0 0 5 (170248868958323) true).map Grid.toRows)
private def box21995_10_gram194_right : Option (Grid 12) := box21995_10_gram194_rightRows.map Grid.ofRows
private theorem box21995_10_gram194_right_eq : splitChild? row21995Orientation.signs box21995_10_gram194_run0 0 0 0 5 (170248868958323) true = box21995_10_gram194_right := by decide +kernel

private def box21995_10_gram195_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram194_left.bind (run row21995Orientation.signs 30 0xb1a7a197b7a4a194a164716461b2764242b1b49174919471b25197417621a6b0b690b460946021307120321074ba61b260b2b732b351b25121505310))).map Grid.toRows)
private def box21995_10_gram195_run0 : Option (Grid 12) := box21995_10_gram195_run0Rows.map Grid.ofRows
private theorem box21995_10_gram195_run0_eq : (box21995_10_gram194_left.bind (run row21995Orientation.signs 30 0xb1a7a197b7a4a194a164716461b2764242b1b49174919471b25197417621a6b0b690b460946021307120321074ba61b260b2b732b351b25121505310)) = box21995_10_gram195_run0 := by decide +kernel

private theorem box21995_10_gram195_run : box21995_10_gram194_left.bind (run row21995Orientation.signs 30 0xb1a7a197b7a4a194a164716461b2764242b1b49174919471b25197417621a6b0b690b460946021307120321074ba61b260b2b732b351b25121505310) = box21995_10_gram195_run0 :=
  box21995_10_gram195_run0_eq

def box21995_10_gram195 : Tree 12 := .close 30 0xb1a7a197b7a4a194a164716461b2764242b1b49174919471b25197417621a6b0b690b460946021307120321074ba61b260b2b732b351b25121505310
private theorem box21995_10_gram195_checked : box21995_10_gram195.checkToFrom row21995Orientation.signs (fun _ => false) box21995_10_gram194_left = true :=
  Tree.checkToFrom_close_eq box21995_10_gram195_run (by decide +kernel)

private def box21995_10_gram196_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram194_right.bind (run row21995Orientation.signs 32 0x97819741946074ba71baa194a16461b260b2b7329471b251a6b091b0b690b46094602130b7207120321074ba97b8738598b360b2b7327132a091b351b251b05121505310))).map Grid.toRows)
private def box21995_10_gram196_run0 : Option (Grid 12) := box21995_10_gram196_run0Rows.map Grid.ofRows
private theorem box21995_10_gram196_run0_eq : (box21995_10_gram194_right.bind (run row21995Orientation.signs 32 0x97819741946074ba71baa194a16461b260b2b7329471b251a6b091b0b690b46094602130b7207120321074ba97b8738598b360b2b7327132a091b351b251b05121505310)) = box21995_10_gram196_run0 := by decide +kernel

private def box21995_10_gram196_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram196_run0.bind (run row21995Orientation.signs 2 0x97819741))).map Grid.toRows)
private def box21995_10_gram196_run32 : Option (Grid 12) := box21995_10_gram196_run32Rows.map Grid.ofRows
private theorem box21995_10_gram196_run32_eq : (box21995_10_gram196_run0.bind (run row21995Orientation.signs 2 0x97819741)) = box21995_10_gram196_run32 := by decide +kernel

private theorem box21995_10_gram196_run : box21995_10_gram194_right.bind (run row21995Orientation.signs 34 0x97819741946074ba71baa194a16461b260b2b7329471b251a6b091b0b690b46094602130b7207120321074ba97b8738598b360b2b7327132a091b351b251b05121505310) = box21995_10_gram196_run32 :=
  run_from_eq row21995Orientation.signs 32 2 0x97819741946074ba71baa194a16461b260b2b7329471b251a6b091b0b690b46094602130b7207120321074ba97b8738598b360b2b7327132a091b351b251b05121505310 box21995_10_gram196_run0_eq (box21995_10_gram196_run32_eq)

def box21995_10_gram196 : Tree 12 := .close 34 0x97819741946074ba71baa194a16461b260b2b7329471b251a6b091b0b690b46094602130b7207120321074ba97b8738598b360b2b7327132a091b351b251b05121505310
private theorem box21995_10_gram196_checked : box21995_10_gram196.checkToFrom row21995Orientation.signs (fun _ => false) box21995_10_gram194_right = true :=
  Tree.checkToFrom_close_eq box21995_10_gram196_run (by decide +kernel)

def box21995_10_gram194 : Tree 12 := .split 30 0xa197a0979741946074baa0877053b732a891b460738560b275329781b69097b8738598b360b2b7327532b32191b0b690b720b31060b290b1b251b051 0 5 (170248868958323) box21995_10_gram195 box21995_10_gram196
private theorem box21995_10_gram194_checked : box21995_10_gram194.checkToFrom row21995Orientation.signs (fun _ => false) box21995_10_gram193_left = true :=
  Tree.checkToFrom_split_eq box21995_10_gram194_run box21995_10_gram194_left_eq box21995_10_gram194_right_eq box21995_10_gram195_checked box21995_10_gram196_checked

private def box21995_10_gram197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram193_right.bind (run row21995Orientation.signs 32 0x746242b17691978198719741b4a0b46074ba71ba97b8a197a097b7a471946174a16461b260b27642b73242b17691749197819741a6b0b4a0b690b460946074baa09773857194a06461b260b2b732753294719741a6b0b690b460946074baa097a087738560b2b7327532a0919781b32191b061b0b690b460b310a1b997b8738598b3705360b2b732753290b1a891b351b251b051b32191b0))).map Grid.toRows)
private def box21995_10_gram197_run0 : Option (Grid 12) := box21995_10_gram197_run0Rows.map Grid.ofRows
private theorem box21995_10_gram197_run0_eq : (box21995_10_gram193_right.bind (run row21995Orientation.signs 32 0x746242b17691978198719741b4a0b46074ba71ba97b8a197a097b7a471946174a16461b260b27642b73242b17691749197819741a6b0b4a0b690b460946074baa09773857194a06461b260b2b732753294719741a6b0b690b460946074baa097a087738560b2b7327532a0919781b32191b061b0b690b460b310a1b997b8738598b3705360b2b732753290b1a891b351b251b051b32191b0)) = box21995_10_gram197_run0 := by decide +kernel

private def box21995_10_gram197_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram197_run0.bind (run row21995Orientation.signs 32 0x746242b17691978198719741b4a0b46074ba71ba97b8a197a097b7a471946174a16461b260b27642b73242b17691749197819741a6b0b4a0b690b460946074baa09773857194a06461b260b2b732753294719741a6b0b690))).map Grid.toRows)
private def box21995_10_gram197_run32 : Option (Grid 12) := box21995_10_gram197_run32Rows.map Grid.ofRows
private theorem box21995_10_gram197_run32_eq : (box21995_10_gram197_run0.bind (run row21995Orientation.signs 32 0x746242b17691978198719741b4a0b46074ba71ba97b8a197a097b7a471946174a16461b260b27642b73242b17691749197819741a6b0b4a0b690b460946074baa09773857194a06461b260b2b732753294719741a6b0b690)) = box21995_10_gram197_run32 := by decide +kernel

private def box21995_10_gram197_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram197_run32.bind (run row21995Orientation.signs 12 0x746242b17691978198719741b4a0b46074ba71ba97b8a197))).map Grid.toRows)
private def box21995_10_gram197_run64 : Option (Grid 12) := box21995_10_gram197_run64Rows.map Grid.ofRows
private theorem box21995_10_gram197_run64_eq : (box21995_10_gram197_run32.bind (run row21995Orientation.signs 12 0x746242b17691978198719741b4a0b46074ba71ba97b8a197)) = box21995_10_gram197_run64 := by decide +kernel

private theorem box21995_10_gram197_run : box21995_10_gram193_right.bind (run row21995Orientation.signs 76 0x746242b17691978198719741b4a0b46074ba71ba97b8a197a097b7a471946174a16461b260b27642b73242b17691749197819741a6b0b4a0b690b460946074baa09773857194a06461b260b2b732753294719741a6b0b690b460946074baa097a087738560b2b7327532a0919781b32191b061b0b690b460b310a1b997b8738598b3705360b2b732753290b1a891b351b251b051b32191b0) = box21995_10_gram197_run64 :=
  run_from_eq row21995Orientation.signs 32 44 0x746242b17691978198719741b4a0b46074ba71ba97b8a197a097b7a471946174a16461b260b27642b73242b17691749197819741a6b0b4a0b690b460946074baa09773857194a06461b260b2b732753294719741a6b0b690b460946074baa097a087738560b2b7327532a0919781b32191b061b0b690b460b310a1b997b8738598b3705360b2b732753290b1a891b351b251b051b32191b0 box21995_10_gram197_run0_eq (run_from_eq row21995Orientation.signs 32 12 0x746242b17691978198719741b4a0b46074ba71ba97b8a197a097b7a471946174a16461b260b27642b73242b17691749197819741a6b0b4a0b690b460946074baa09773857194a06461b260b2b732753294719741a6b0b690 box21995_10_gram197_run32_eq (box21995_10_gram197_run64_eq))

def box21995_10_gram197 : Tree 12 := .close 76 0x746242b17691978198719741b4a0b46074ba71ba97b8a197a097b7a471946174a16461b260b27642b73242b17691749197819741a6b0b4a0b690b460946074baa09773857194a06461b260b2b732753294719741a6b0b690b460946074baa097a087738560b2b7327532a0919781b32191b061b0b690b460b310a1b997b8738598b3705360b2b732753290b1a891b351b251b051b32191b0
private theorem box21995_10_gram197_checked : box21995_10_gram197.checkToFrom row21995Orientation.signs (fun _ => false) box21995_10_gram193_right = true :=
  Tree.checkToFrom_close_eq box21995_10_gram197_run (by decide +kernel)

def box21995_10_gram193 : Tree 12 := .split 33 0x7132b690213071203210738560b27532b251b69021303210738560b27532b251b6902130321073857532213032107385a0b27532738580537053b251b05121505310 1 11 (120625149446872) box21995_10_gram194 box21995_10_gram197
private theorem box21995_10_gram193_checked : box21995_10_gram193.checkToFrom row21995Orientation.signs (fun _ => false) box21995_10_gram192_left = true :=
  Tree.checkToFrom_split_eq box21995_10_gram193_run box21995_10_gram193_left_eq box21995_10_gram193_right_eq box21995_10_gram194_checked box21995_10_gram197_checked

private def box21995_10_gram198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram192_right.bind (run row21995Orientation.signs 2 0x73855310))).map Grid.toRows)
private def box21995_10_gram198_run0 : Option (Grid 12) := box21995_10_gram198_run0Rows.map Grid.ofRows
private theorem box21995_10_gram198_run0_eq : (box21995_10_gram192_right.bind (run row21995Orientation.signs 2 0x73855310)) = box21995_10_gram198_run0 := by decide +kernel

private theorem box21995_10_gram198_run : box21995_10_gram192_right.bind (run row21995Orientation.signs 2 0x73855310) = box21995_10_gram198_run0 :=
  box21995_10_gram198_run0_eq

private def box21995_10_gram198_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_10_gram198_run0 0 0 1 11 (120625149446872) false).map Grid.toRows)
private def box21995_10_gram198_left : Option (Grid 12) := box21995_10_gram198_leftRows.map Grid.ofRows
private theorem box21995_10_gram198_left_eq : splitChild? row21995Orientation.signs box21995_10_gram198_run0 0 0 1 11 (120625149446872) false = box21995_10_gram198_left := by decide +kernel

private def box21995_10_gram198_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_10_gram198_run0 0 0 1 11 (120625149446872) true).map Grid.toRows)
private def box21995_10_gram198_right : Option (Grid 12) := box21995_10_gram198_rightRows.map Grid.ofRows
private theorem box21995_10_gram198_right_eq : splitChild? row21995Orientation.signs box21995_10_gram198_run0 0 0 1 11 (120625149446872) true = box21995_10_gram198_right := by decide +kernel

private def box21995_10_gram199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram198_left.bind (run row21995Orientation.signs 4 0xa1b991b0b690b051))).map Grid.toRows)
private def box21995_10_gram199_run0 : Option (Grid 12) := box21995_10_gram199_run0Rows.map Grid.ofRows
private theorem box21995_10_gram199_run0_eq : (box21995_10_gram198_left.bind (run row21995Orientation.signs 4 0xa1b991b0b690b051)) = box21995_10_gram199_run0 := by decide +kernel

private theorem box21995_10_gram199_run : box21995_10_gram198_left.bind (run row21995Orientation.signs 4 0xa1b991b0b690b051) = box21995_10_gram199_run0 :=
  box21995_10_gram199_run0_eq

private def box21995_10_gram199_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_10_gram199_run0 0 0 0 5 (180992528717309) false).map Grid.toRows)
private def box21995_10_gram199_left : Option (Grid 12) := box21995_10_gram199_leftRows.map Grid.ofRows
private theorem box21995_10_gram199_left_eq : splitChild? row21995Orientation.signs box21995_10_gram199_run0 0 0 0 5 (180992528717309) false = box21995_10_gram199_left := by decide +kernel

private def box21995_10_gram199_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_10_gram199_run0 0 0 0 5 (180992528717309) true).map Grid.toRows)
private def box21995_10_gram199_right : Option (Grid 12) := box21995_10_gram199_rightRows.map Grid.ofRows
private theorem box21995_10_gram199_right_eq : splitChild? row21995Orientation.signs box21995_10_gram199_run0 0 0 0 5 (180992528717309) true = box21995_10_gram199_right := by decide +kernel

private def box21995_10_gram200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram199_left.bind (run row21995Orientation.signs 32 0x9761764176219140614074ba40baa0977194a06470547491a091978194715471b7419741a6b0b460946074baa097a16461b260b2b732713254b19741a6b0b690b460946074ba97b8a097a0877385a8b260b27052b7327532a091978191b061b0b690b4607120321097b8738598b3825380537053a0b260b2b73275327132b351b251b051325021505310))).map Grid.toRows)
private def box21995_10_gram200_run0 : Option (Grid 12) := box21995_10_gram200_run0Rows.map Grid.ofRows
private theorem box21995_10_gram200_run0_eq : (box21995_10_gram199_left.bind (run row21995Orientation.signs 32 0x9761764176219140614074ba40baa0977194a06470547491a091978194715471b7419741a6b0b460946074baa097a16461b260b2b732713254b19741a6b0b690b460946074ba97b8a097a0877385a8b260b27052b7327532a091978191b061b0b690b4607120321097b8738598b3825380537053a0b260b2b73275327132b351b251b051325021505310)) = box21995_10_gram200_run0 := by decide +kernel

private def box21995_10_gram200_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram200_run0.bind (run row21995Orientation.signs 32 0x9761764176219140614074ba40baa0977194a06470547491a091978194715471b7419741a6b0b460946074baa097a16461b260b2b732713254b19741a6b0b690b460946074ba97b8a097))).map Grid.toRows)
private def box21995_10_gram200_run32 : Option (Grid 12) := box21995_10_gram200_run32Rows.map Grid.ofRows
private theorem box21995_10_gram200_run32_eq : (box21995_10_gram200_run0.bind (run row21995Orientation.signs 32 0x9761764176219140614074ba40baa0977194a06470547491a091978194715471b7419741a6b0b460946074baa097a16461b260b2b732713254b19741a6b0b690b460946074ba97b8a097)) = box21995_10_gram200_run32 := by decide +kernel

private def box21995_10_gram200_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram200_run32.bind (run row21995Orientation.signs 5 0x97617641762191406140))).map Grid.toRows)
private def box21995_10_gram200_run64 : Option (Grid 12) := box21995_10_gram200_run64Rows.map Grid.ofRows
private theorem box21995_10_gram200_run64_eq : (box21995_10_gram200_run32.bind (run row21995Orientation.signs 5 0x97617641762191406140)) = box21995_10_gram200_run64 := by decide +kernel

private theorem box21995_10_gram200_run : box21995_10_gram199_left.bind (run row21995Orientation.signs 69 0x9761764176219140614074ba40baa0977194a06470547491a091978194715471b7419741a6b0b460946074baa097a16461b260b2b732713254b19741a6b0b690b460946074ba97b8a097a0877385a8b260b27052b7327532a091978191b061b0b690b4607120321097b8738598b3825380537053a0b260b2b73275327132b351b251b051325021505310) = box21995_10_gram200_run64 :=
  run_from_eq row21995Orientation.signs 32 37 0x9761764176219140614074ba40baa0977194a06470547491a091978194715471b7419741a6b0b460946074baa097a16461b260b2b732713254b19741a6b0b690b460946074ba97b8a097a0877385a8b260b27052b7327532a091978191b061b0b690b4607120321097b8738598b3825380537053a0b260b2b73275327132b351b251b051325021505310 box21995_10_gram200_run0_eq (run_from_eq row21995Orientation.signs 32 5 0x9761764176219140614074ba40baa0977194a06470547491a091978194715471b7419741a6b0b460946074baa097a16461b260b2b732713254b19741a6b0b690b460946074ba97b8a097 box21995_10_gram200_run32_eq (box21995_10_gram200_run64_eq))

def box21995_10_gram200 : Tree 12 := .close 69 0x9761764176219140614074ba40baa0977194a06470547491a091978194715471b7419741a6b0b460946074baa097a16461b260b2b732713254b19741a6b0b690b460946074ba97b8a097a0877385a8b260b27052b7327532a091978191b061b0b690b4607120321097b8738598b3825380537053a0b260b2b73275327132b351b251b051325021505310
private theorem box21995_10_gram200_checked : box21995_10_gram200.checkToFrom row21995Orientation.signs (fun _ => false) box21995_10_gram199_left = true :=
  Tree.checkToFrom_close_eq box21995_10_gram200_run (by decide +kernel)

private def box21995_10_gram201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram199_right.bind (run row21995Orientation.signs 32 0x978198719761764174ba71bab7a461a4a16461b2764242b174919781b741a6b0a1b0b4a0b46074baa197a0977194b7329741b690b460946074ba97b8738560b2b73275327132b690b460a0877385a8b260b27532b690b72071203210738598b3908380537053a0b260b2b351b251b05121505310))).map Grid.toRows)
private def box21995_10_gram201_run0 : Option (Grid 12) := box21995_10_gram201_run0Rows.map Grid.ofRows
private theorem box21995_10_gram201_run0_eq : (box21995_10_gram199_right.bind (run row21995Orientation.signs 32 0x978198719761764174ba71bab7a461a4a16461b2764242b174919781b741a6b0a1b0b4a0b46074baa197a0977194b7329741b690b460946074ba97b8738560b2b73275327132b690b460a0877385a8b260b27532b690b72071203210738598b3908380537053a0b260b2b351b251b05121505310)) = box21995_10_gram201_run0 := by decide +kernel

private def box21995_10_gram201_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram201_run0.bind (run row21995Orientation.signs 26 0x978198719761764174ba71bab7a461a4a16461b2764242b174919781b741a6b0a1b0b4a0b46074baa197a0977194b7329741b690))).map Grid.toRows)
private def box21995_10_gram201_run32 : Option (Grid 12) := box21995_10_gram201_run32Rows.map Grid.ofRows
private theorem box21995_10_gram201_run32_eq : (box21995_10_gram201_run0.bind (run row21995Orientation.signs 26 0x978198719761764174ba71bab7a461a4a16461b2764242b174919781b741a6b0a1b0b4a0b46074baa197a0977194b7329741b690)) = box21995_10_gram201_run32 := by decide +kernel

private theorem box21995_10_gram201_run : box21995_10_gram199_right.bind (run row21995Orientation.signs 58 0x978198719761764174ba71bab7a461a4a16461b2764242b174919781b741a6b0a1b0b4a0b46074baa197a0977194b7329741b690b460946074ba97b8738560b2b73275327132b690b460a0877385a8b260b27532b690b72071203210738598b3908380537053a0b260b2b351b251b05121505310) = box21995_10_gram201_run32 :=
  run_from_eq row21995Orientation.signs 32 26 0x978198719761764174ba71bab7a461a4a16461b2764242b174919781b741a6b0a1b0b4a0b46074baa197a0977194b7329741b690b460946074ba97b8738560b2b73275327132b690b460a0877385a8b260b27532b690b72071203210738598b3908380537053a0b260b2b351b251b05121505310 box21995_10_gram201_run0_eq (box21995_10_gram201_run32_eq)

def box21995_10_gram201 : Tree 12 := .close 58 0x978198719761764174ba71bab7a461a4a16461b2764242b174919781b741a6b0a1b0b4a0b46074baa197a0977194b7329741b690b460946074ba97b8738560b2b73275327132b690b460a0877385a8b260b27532b690b72071203210738598b3908380537053a0b260b2b351b251b05121505310
private theorem box21995_10_gram201_checked : box21995_10_gram201.checkToFrom row21995Orientation.signs (fun _ => false) box21995_10_gram199_right = true :=
  Tree.checkToFrom_close_eq box21995_10_gram201_run (by decide +kernel)

def box21995_10_gram199 : Tree 12 := .split 4 0xa1b991b0b690b051 0 5 (180992528717309) box21995_10_gram200 box21995_10_gram201
private theorem box21995_10_gram199_checked : box21995_10_gram199.checkToFrom row21995Orientation.signs (fun _ => false) box21995_10_gram198_left = true :=
  Tree.checkToFrom_split_eq box21995_10_gram199_run box21995_10_gram199_left_eq box21995_10_gram199_right_eq box21995_10_gram200_checked box21995_10_gram201_checked

private def box21995_10_gram202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram198_right.bind (run row21995Orientation.signs 10 0xb69060b2b69060b2b69060b2b253b690b310b051))).map Grid.toRows)
private def box21995_10_gram202_run0 : Option (Grid 12) := box21995_10_gram202_run0Rows.map Grid.ofRows
private theorem box21995_10_gram202_run0_eq : (box21995_10_gram198_right.bind (run row21995Orientation.signs 10 0xb69060b2b69060b2b69060b2b253b690b310b051)) = box21995_10_gram202_run0 := by decide +kernel

private theorem box21995_10_gram202_run : box21995_10_gram198_right.bind (run row21995Orientation.signs 10 0xb69060b2b69060b2b69060b2b253b690b310b051) = box21995_10_gram202_run0 :=
  box21995_10_gram202_run0_eq

private def box21995_10_gram202_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_10_gram202_run0 0 0 0 5 (180992528717309) false).map Grid.toRows)
private def box21995_10_gram202_left : Option (Grid 12) := box21995_10_gram202_leftRows.map Grid.ofRows
private theorem box21995_10_gram202_left_eq : splitChild? row21995Orientation.signs box21995_10_gram202_run0 0 0 0 5 (180992528717309) false = box21995_10_gram202_left := by decide +kernel

private def box21995_10_gram202_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_10_gram202_run0 0 0 0 5 (180992528717309) true).map Grid.toRows)
private def box21995_10_gram202_right : Option (Grid 12) := box21995_10_gram202_rightRows.map Grid.ofRows
private theorem box21995_10_gram202_right_eq : splitChild? row21995Orientation.signs box21995_10_gram202_run0 0 0 0 5 (180992528717309) true = box21995_10_gram202_right := by decide +kernel

private def box21995_10_gram203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram202_left.bind (run row21995Orientation.signs 32 0x9741946074ba71ba97b8a197b7a471a4a194a16461b260b2b7327491409194719741a6b0b690b460946074ba97b8a197a097a087738560b2b73275327132a891978191b0b690b460b7207120321097b8738598b380537053a0b260b2b7327532713290b1b351b251b051325021505310))).map Grid.toRows)
private def box21995_10_gram203_run0 : Option (Grid 12) := box21995_10_gram203_run0Rows.map Grid.ofRows
private theorem box21995_10_gram203_run0_eq : (box21995_10_gram202_left.bind (run row21995Orientation.signs 32 0x9741946074ba71ba97b8a197b7a471a4a194a16461b260b2b7327491409194719741a6b0b690b460946074ba97b8a197a097a087738560b2b73275327132a891978191b0b690b460b7207120321097b8738598b380537053a0b260b2b7327532713290b1b351b251b051325021505310)) = box21995_10_gram203_run0 := by decide +kernel

private def box21995_10_gram203_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram203_run0.bind (run row21995Orientation.signs 24 0x9741946074ba71ba97b8a197b7a471a4a194a16461b260b2b7327491409194719741a6b0b690b460946074ba97b8a197))).map Grid.toRows)
private def box21995_10_gram203_run32 : Option (Grid 12) := box21995_10_gram203_run32Rows.map Grid.ofRows
private theorem box21995_10_gram203_run32_eq : (box21995_10_gram203_run0.bind (run row21995Orientation.signs 24 0x9741946074ba71ba97b8a197b7a471a4a194a16461b260b2b7327491409194719741a6b0b690b460946074ba97b8a197)) = box21995_10_gram203_run32 := by decide +kernel

private theorem box21995_10_gram203_run : box21995_10_gram202_left.bind (run row21995Orientation.signs 56 0x9741946074ba71ba97b8a197b7a471a4a194a16461b260b2b7327491409194719741a6b0b690b460946074ba97b8a197a097a087738560b2b73275327132a891978191b0b690b460b7207120321097b8738598b380537053a0b260b2b7327532713290b1b351b251b051325021505310) = box21995_10_gram203_run32 :=
  run_from_eq row21995Orientation.signs 32 24 0x9741946074ba71ba97b8a197b7a471a4a194a16461b260b2b7327491409194719741a6b0b690b460946074ba97b8a197a097a087738560b2b73275327132a891978191b0b690b460b7207120321097b8738598b380537053a0b260b2b7327532713290b1b351b251b051325021505310 box21995_10_gram203_run0_eq (box21995_10_gram203_run32_eq)

def box21995_10_gram203 : Tree 12 := .close 56 0x9741946074ba71ba97b8a197b7a471a4a194a16461b260b2b7327491409194719741a6b0b690b460946074ba97b8a197a097a087738560b2b73275327132a891978191b0b690b460b7207120321097b8738598b380537053a0b260b2b7327532713290b1b351b251b051325021505310
private theorem box21995_10_gram203_checked : box21995_10_gram203.checkToFrom row21995Orientation.signs (fun _ => false) box21995_10_gram202_left = true :=
  Tree.checkToFrom_close_eq box21995_10_gram203_run (by decide +kernel)

private def box21995_10_gram204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram202_right.bind (run row21995Orientation.signs 32 0xb1a7a197b7a471a4a194a16474919781b7419741a6b0b4a0b460946074baa197a097719461b260b29741b690b460946074ba97b8a08760b27052b73275327132a89191b0b690b460b72071203210738598b390838053705360b2b251b05121505310))).map Grid.toRows)
private def box21995_10_gram204_run0 : Option (Grid 12) := box21995_10_gram204_run0Rows.map Grid.ofRows
private theorem box21995_10_gram204_run0_eq : (box21995_10_gram202_right.bind (run row21995Orientation.signs 32 0xb1a7a197b7a471a4a194a16474919781b7419741a6b0b4a0b460946074baa197a097719461b260b29741b690b460946074ba97b8a08760b27052b73275327132a89191b0b690b460b72071203210738598b390838053705360b2b251b05121505310)) = box21995_10_gram204_run0 := by decide +kernel

private def box21995_10_gram204_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram204_run0.bind (run row21995Orientation.signs 17 0xb1a7a197b7a471a4a194a16474919781b7419741a6b0b4a0b460946074baa197a097))).map Grid.toRows)
private def box21995_10_gram204_run32 : Option (Grid 12) := box21995_10_gram204_run32Rows.map Grid.ofRows
private theorem box21995_10_gram204_run32_eq : (box21995_10_gram204_run0.bind (run row21995Orientation.signs 17 0xb1a7a197b7a471a4a194a16474919781b7419741a6b0b4a0b460946074baa197a097)) = box21995_10_gram204_run32 := by decide +kernel

private theorem box21995_10_gram204_run : box21995_10_gram202_right.bind (run row21995Orientation.signs 49 0xb1a7a197b7a471a4a194a16474919781b7419741a6b0b4a0b460946074baa197a097719461b260b29741b690b460946074ba97b8a08760b27052b73275327132a89191b0b690b460b72071203210738598b390838053705360b2b251b05121505310) = box21995_10_gram204_run32 :=
  run_from_eq row21995Orientation.signs 32 17 0xb1a7a197b7a471a4a194a16474919781b7419741a6b0b4a0b460946074baa197a097719461b260b29741b690b460946074ba97b8a08760b27052b73275327132a89191b0b690b460b72071203210738598b390838053705360b2b251b05121505310 box21995_10_gram204_run0_eq (box21995_10_gram204_run32_eq)

def box21995_10_gram204 : Tree 12 := .close 49 0xb1a7a197b7a471a4a194a16474919781b7419741a6b0b4a0b460946074baa197a097719461b260b29741b690b460946074ba97b8a08760b27052b73275327132a89191b0b690b460b72071203210738598b390838053705360b2b251b05121505310
private theorem box21995_10_gram204_checked : box21995_10_gram204.checkToFrom row21995Orientation.signs (fun _ => false) box21995_10_gram202_right = true :=
  Tree.checkToFrom_close_eq box21995_10_gram204_run (by decide +kernel)

def box21995_10_gram202 : Tree 12 := .split 10 0xb69060b2b69060b2b69060b2b253b690b310b051 0 5 (180992528717309) box21995_10_gram203 box21995_10_gram204
private theorem box21995_10_gram202_checked : box21995_10_gram202.checkToFrom row21995Orientation.signs (fun _ => false) box21995_10_gram198_right = true :=
  Tree.checkToFrom_split_eq box21995_10_gram202_run box21995_10_gram202_left_eq box21995_10_gram202_right_eq box21995_10_gram203_checked box21995_10_gram204_checked

def box21995_10_gram198 : Tree 12 := .split 2 0x73855310 1 11 (120625149446872) box21995_10_gram199 box21995_10_gram202
private theorem box21995_10_gram198_checked : box21995_10_gram198.checkToFrom row21995Orientation.signs (fun _ => false) box21995_10_gram192_right = true :=
  Tree.checkToFrom_split_eq box21995_10_gram198_run box21995_10_gram198_left_eq box21995_10_gram198_right_eq box21995_10_gram199_checked box21995_10_gram202_checked

def box21995_10_gram192 : Tree 12 := .split 0 0x0 0 5 (175620698837816) box21995_10_gram193 box21995_10_gram198
private theorem box21995_10_gram192_checked : box21995_10_gram192.checkToFrom row21995Orientation.signs (fun _ => false) box21995_10_gram191_left = true :=
  Tree.checkToFrom_split_eq box21995_10_gram192_run box21995_10_gram192_left_eq box21995_10_gram192_right_eq box21995_10_gram193_checked box21995_10_gram198_checked

private def box21995_10_gram205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram191_right.bind (run row21995Orientation.signs 4 0xa1b991b0b690b051))).map Grid.toRows)
private def box21995_10_gram205_run0 : Option (Grid 12) := box21995_10_gram205_run0Rows.map Grid.ofRows
private theorem box21995_10_gram205_run0_eq : (box21995_10_gram191_right.bind (run row21995Orientation.signs 4 0xa1b991b0b690b051)) = box21995_10_gram205_run0 := by decide +kernel

private theorem box21995_10_gram205_run : box21995_10_gram191_right.bind (run row21995Orientation.signs 4 0xa1b991b0b690b051) = box21995_10_gram205_run0 :=
  box21995_10_gram205_run0_eq

private def box21995_10_gram205_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_10_gram205_run0 0 0 0 5 (175620698837816) false).map Grid.toRows)
private def box21995_10_gram205_left : Option (Grid 12) := box21995_10_gram205_leftRows.map Grid.ofRows
private theorem box21995_10_gram205_left_eq : splitChild? row21995Orientation.signs box21995_10_gram205_run0 0 0 0 5 (175620698837816) false = box21995_10_gram205_left := by decide +kernel

private def box21995_10_gram205_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_10_gram205_run0 0 0 0 5 (175620698837816) true).map Grid.toRows)
private def box21995_10_gram205_right : Option (Grid 12) := box21995_10_gram205_rightRows.map Grid.ofRows
private theorem box21995_10_gram205_right_eq : splitChild? row21995Orientation.signs box21995_10_gram205_run0 0 0 0 5 (175620698837816) true = box21995_10_gram205_right := by decide +kernel

private def box21995_10_gram206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram205_left.bind (run row21995Orientation.signs 32 0x3120219661a4a174a164928361b27491978182719741a6b021307120321074baa197a0977194a064b73297819471b2519741a6b0b690b460946074baa09773857194a06460b2b73275329741a6b0b690b460946021307120321074baa0977385705360b2b732753271329781b251b321b690b46021307120321097b8738598b3705360b2b73275327132a091b25191b0b690b390213032107385a0b260b290b1b351b251b051a05121505310))).map Grid.toRows)
private def box21995_10_gram206_run0 : Option (Grid 12) := box21995_10_gram206_run0Rows.map Grid.ofRows
private theorem box21995_10_gram206_run0_eq : (box21995_10_gram205_left.bind (run row21995Orientation.signs 32 0x3120219661a4a174a164928361b27491978182719741a6b021307120321074baa197a0977194a064b73297819471b2519741a6b0b690b460946074baa09773857194a06460b2b73275329741a6b0b690b460946021307120321074baa0977385705360b2b732753271329781b251b321b690b46021307120321097b8738598b3705360b2b73275327132a091b25191b0b690b390213032107385a0b260b290b1b351b251b051a05121505310)) = box21995_10_gram206_run0 := by decide +kernel

private def box21995_10_gram206_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram206_run0.bind (run row21995Orientation.signs 32 0x3120219661a4a174a164928361b27491978182719741a6b021307120321074baa197a0977194a064b73297819471b2519741a6b0b690b460946074baa09773857194a06460b2b73275329741a6b0b690b460946021307120321074baa0977385705360b2b732753271329781))).map Grid.toRows)
private def box21995_10_gram206_run32 : Option (Grid 12) := box21995_10_gram206_run32Rows.map Grid.ofRows
private theorem box21995_10_gram206_run32_eq : (box21995_10_gram206_run0.bind (run row21995Orientation.signs 32 0x3120219661a4a174a164928361b27491978182719741a6b021307120321074baa197a0977194a064b73297819471b2519741a6b0b690b460946074baa09773857194a06460b2b73275329741a6b0b690b460946021307120321074baa0977385705360b2b732753271329781)) = box21995_10_gram206_run32 := by decide +kernel

private def box21995_10_gram206_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram206_run32.bind (run row21995Orientation.signs 22 0x3120219661a4a174a164928361b27491978182719741a6b021307120321074baa197a0977194a064b7329781))).map Grid.toRows)
private def box21995_10_gram206_run64 : Option (Grid 12) := box21995_10_gram206_run64Rows.map Grid.ofRows
private theorem box21995_10_gram206_run64_eq : (box21995_10_gram206_run32.bind (run row21995Orientation.signs 22 0x3120219661a4a174a164928361b27491978182719741a6b021307120321074baa197a0977194a064b7329781)) = box21995_10_gram206_run64 := by decide +kernel

private theorem box21995_10_gram206_run : box21995_10_gram205_left.bind (run row21995Orientation.signs 86 0x3120219661a4a174a164928361b27491978182719741a6b021307120321074baa197a0977194a064b73297819471b2519741a6b0b690b460946074baa09773857194a06460b2b73275329741a6b0b690b460946021307120321074baa0977385705360b2b732753271329781b251b321b690b46021307120321097b8738598b3705360b2b73275327132a091b25191b0b690b390213032107385a0b260b290b1b351b251b051a05121505310) = box21995_10_gram206_run64 :=
  run_from_eq row21995Orientation.signs 32 54 0x3120219661a4a174a164928361b27491978182719741a6b021307120321074baa197a0977194a064b73297819471b2519741a6b0b690b460946074baa09773857194a06460b2b73275329741a6b0b690b460946021307120321074baa0977385705360b2b732753271329781b251b321b690b46021307120321097b8738598b3705360b2b73275327132a091b25191b0b690b390213032107385a0b260b290b1b351b251b051a05121505310 box21995_10_gram206_run0_eq (run_from_eq row21995Orientation.signs 32 22 0x3120219661a4a174a164928361b27491978182719741a6b021307120321074baa197a0977194a064b73297819471b2519741a6b0b690b460946074baa09773857194a06460b2b73275329741a6b0b690b460946021307120321074baa0977385705360b2b732753271329781 box21995_10_gram206_run32_eq (box21995_10_gram206_run64_eq))

def box21995_10_gram206 : Tree 12 := .close 86 0x3120219661a4a174a164928361b27491978182719741a6b021307120321074baa197a0977194a064b73297819471b2519741a6b0b690b460946074baa09773857194a06460b2b73275329741a6b0b690b460946021307120321074baa0977385705360b2b732753271329781b251b321b690b46021307120321097b8738598b3705360b2b73275327132a091b25191b0b690b390213032107385a0b260b290b1b351b251b051a05121505310
private theorem box21995_10_gram206_checked : box21995_10_gram206.checkToFrom row21995Orientation.signs (fun _ => false) box21995_10_gram205_left = true :=
  Tree.checkToFrom_close_eq box21995_10_gram206_run (by decide +kernel)

private def box21995_10_gram207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram205_right.bind (run row21995Orientation.signs 8 0x7120321073857053a0b2b25121505310))).map Grid.toRows)
private def box21995_10_gram207_run0 : Option (Grid 12) := box21995_10_gram207_run0Rows.map Grid.ofRows
private theorem box21995_10_gram207_run0_eq : (box21995_10_gram205_right.bind (run row21995Orientation.signs 8 0x7120321073857053a0b2b25121505310)) = box21995_10_gram207_run0 := by decide +kernel

private theorem box21995_10_gram207_run : box21995_10_gram205_right.bind (run row21995Orientation.signs 8 0x7120321073857053a0b2b25121505310) = box21995_10_gram207_run0 :=
  box21995_10_gram207_run0_eq

private def box21995_10_gram207_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_10_gram207_run0 0 0 1 11 (131945082456592) false).map Grid.toRows)
private def box21995_10_gram207_left : Option (Grid 12) := box21995_10_gram207_leftRows.map Grid.ofRows
private theorem box21995_10_gram207_left_eq : splitChild? row21995Orientation.signs box21995_10_gram207_run0 0 0 1 11 (131945082456592) false = box21995_10_gram207_left := by decide +kernel

private def box21995_10_gram207_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_10_gram207_run0 0 0 1 11 (131945082456592) true).map Grid.toRows)
private def box21995_10_gram207_right : Option (Grid 12) := box21995_10_gram207_rightRows.map Grid.ofRows
private theorem box21995_10_gram207_right_eq : splitChild? row21995Orientation.signs box21995_10_gram207_run0 0 0 1 11 (131945082456592) true = box21995_10_gram207_right := by decide +kernel

private def box21995_10_gram208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram207_left.bind (run row21995Orientation.signs 10 0xb69060b2b69060b2b690b253b31090b1b251b051))).map Grid.toRows)
private def box21995_10_gram208_run0 : Option (Grid 12) := box21995_10_gram208_run0Rows.map Grid.ofRows
private theorem box21995_10_gram208_run0_eq : (box21995_10_gram207_left.bind (run row21995Orientation.signs 10 0xb69060b2b69060b2b690b253b31090b1b251b051)) = box21995_10_gram208_run0 := by decide +kernel

private theorem box21995_10_gram208_run : box21995_10_gram207_left.bind (run row21995Orientation.signs 10 0xb69060b2b69060b2b690b253b31090b1b251b051) = box21995_10_gram208_run0 :=
  box21995_10_gram208_run0_eq

private def box21995_10_gram208_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_10_gram208_run0 0 0 0 5 (180992528717309) false).map Grid.toRows)
private def box21995_10_gram208_left : Option (Grid 12) := box21995_10_gram208_leftRows.map Grid.ofRows
private theorem box21995_10_gram208_left_eq : splitChild? row21995Orientation.signs box21995_10_gram208_run0 0 0 0 5 (180992528717309) false = box21995_10_gram208_left := by decide +kernel

private def box21995_10_gram208_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_10_gram208_run0 0 0 0 5 (180992528717309) true).map Grid.toRows)
private def box21995_10_gram208_right : Option (Grid 12) := box21995_10_gram208_rightRows.map Grid.ofRows
private theorem box21995_10_gram208_right_eq : splitChild? row21995Orientation.signs box21995_10_gram208_run0 0 0 0 5 (180992528717309) true = box21995_10_gram208_right := by decide +kernel

private def box21995_10_gram209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram208_left.bind (run row21995Orientation.signs 32 0x978198719741946074ba719460b2b7324091978191b0b690b46094607120321074ba97b8738598b3b25360b2b7327532713290b1b351b251b051b460325021505310))).map Grid.toRows)
private def box21995_10_gram209_run0 : Option (Grid 12) := box21995_10_gram209_run0Rows.map Grid.ofRows
private theorem box21995_10_gram209_run0_eq : (box21995_10_gram208_left.bind (run row21995Orientation.signs 32 0x978198719741946074ba719460b2b7324091978191b0b690b46094607120321074ba97b8738598b3b25360b2b7327532713290b1b351b251b051b460325021505310)) = box21995_10_gram209_run0 := by decide +kernel

private def box21995_10_gram209_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram209_run0.bind (run row21995Orientation.signs 1 0x9781))).map Grid.toRows)
private def box21995_10_gram209_run32 : Option (Grid 12) := box21995_10_gram209_run32Rows.map Grid.ofRows
private theorem box21995_10_gram209_run32_eq : (box21995_10_gram209_run0.bind (run row21995Orientation.signs 1 0x9781)) = box21995_10_gram209_run32 := by decide +kernel

private theorem box21995_10_gram209_run : box21995_10_gram208_left.bind (run row21995Orientation.signs 33 0x978198719741946074ba719460b2b7324091978191b0b690b46094607120321074ba97b8738598b3b25360b2b7327532713290b1b351b251b051b460325021505310) = box21995_10_gram209_run32 :=
  run_from_eq row21995Orientation.signs 32 1 0x978198719741946074ba719460b2b7324091978191b0b690b46094607120321074ba97b8738598b3b25360b2b7327532713290b1b351b251b051b460325021505310 box21995_10_gram209_run0_eq (box21995_10_gram209_run32_eq)

def box21995_10_gram209 : Tree 12 := .close 33 0x978198719741946074ba719460b2b7324091978191b0b690b46094607120321074ba97b8738598b3b25360b2b7327532713290b1b351b251b051b460325021505310
private theorem box21995_10_gram209_checked : box21995_10_gram209.checkToFrom row21995Orientation.signs (fun _ => false) box21995_10_gram208_left = true :=
  Tree.checkToFrom_close_eq box21995_10_gram209_run (by decide +kernel)

private def box21995_10_gram210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram208_right.bind (run row21995Orientation.signs 32 0xa194a1749174749197819471946074baa197719460b2b73240919781974191b0b690b46094607120321074ba97b8738598b3b25360b2b7327132b351b251b051b460325021505310))).map Grid.toRows)
private def box21995_10_gram210_run0 : Option (Grid 12) := box21995_10_gram210_run0Rows.map Grid.ofRows
private theorem box21995_10_gram210_run0_eq : (box21995_10_gram208_right.bind (run row21995Orientation.signs 32 0xa194a1749174749197819471946074baa197719460b2b73240919781974191b0b690b46094607120321074ba97b8738598b3b25360b2b7327132b351b251b051b460325021505310)) = box21995_10_gram210_run0 := by decide +kernel

private def box21995_10_gram210_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram210_run0.bind (run row21995Orientation.signs 4 0xa194a17491747491))).map Grid.toRows)
private def box21995_10_gram210_run32 : Option (Grid 12) := box21995_10_gram210_run32Rows.map Grid.ofRows
private theorem box21995_10_gram210_run32_eq : (box21995_10_gram210_run0.bind (run row21995Orientation.signs 4 0xa194a17491747491)) = box21995_10_gram210_run32 := by decide +kernel

private theorem box21995_10_gram210_run : box21995_10_gram208_right.bind (run row21995Orientation.signs 36 0xa194a1749174749197819471946074baa197719460b2b73240919781974191b0b690b46094607120321074ba97b8738598b3b25360b2b7327132b351b251b051b460325021505310) = box21995_10_gram210_run32 :=
  run_from_eq row21995Orientation.signs 32 4 0xa194a1749174749197819471946074baa197719460b2b73240919781974191b0b690b46094607120321074ba97b8738598b3b25360b2b7327132b351b251b051b460325021505310 box21995_10_gram210_run0_eq (box21995_10_gram210_run32_eq)

def box21995_10_gram210 : Tree 12 := .close 36 0xa194a1749174749197819471946074baa197719460b2b73240919781974191b0b690b46094607120321074ba97b8738598b3b25360b2b7327132b351b251b051b460325021505310
private theorem box21995_10_gram210_checked : box21995_10_gram210.checkToFrom row21995Orientation.signs (fun _ => false) box21995_10_gram208_right = true :=
  Tree.checkToFrom_close_eq box21995_10_gram210_run (by decide +kernel)

def box21995_10_gram208 : Tree 12 := .split 10 0xb69060b2b69060b2b690b253b31090b1b251b051 0 5 (180992528717309) box21995_10_gram209 box21995_10_gram210
private theorem box21995_10_gram208_checked : box21995_10_gram208.checkToFrom row21995Orientation.signs (fun _ => false) box21995_10_gram207_left = true :=
  Tree.checkToFrom_split_eq box21995_10_gram208_run box21995_10_gram208_left_eq box21995_10_gram208_right_eq box21995_10_gram209_checked box21995_10_gram210_checked

private def box21995_10_gram211_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram207_right.bind (run row21995Orientation.signs 32 0x97419460712074ba71ba97b82196b7a461a4a194a174a16492836072b762764242b1769174917091409197818271a6b0b4a06190b460946074baa197a0977194a094a0644091978194719741a6b061b0b460946074ba7194a06460b2a6b0b690b460946074ba97b8a09760b2b732b690b46097b898b3b25360b2b73291b0b690b720b310a0b9b25360b290b1a091b351b251b05191b0))).map Grid.toRows)
private def box21995_10_gram211_run0 : Option (Grid 12) := box21995_10_gram211_run0Rows.map Grid.ofRows
private theorem box21995_10_gram211_run0_eq : (box21995_10_gram207_right.bind (run row21995Orientation.signs 32 0x97419460712074ba71ba97b82196b7a461a4a194a174a16492836072b762764242b1769174917091409197818271a6b0b4a06190b460946074baa197a0977194a094a0644091978194719741a6b061b0b460946074ba7194a06460b2a6b0b690b460946074ba97b8a09760b2b732b690b46097b898b3b25360b2b73291b0b690b720b310a0b9b25360b290b1a091b351b251b05191b0)) = box21995_10_gram211_run0 := by decide +kernel

private def box21995_10_gram211_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram211_run0.bind (run row21995Orientation.signs 32 0x97419460712074ba71ba97b82196b7a461a4a194a174a16492836072b762764242b1769174917091409197818271a6b0b4a06190b460946074baa197a0977194a094a0644091978194719741a6b061b0b460946074ba))).map Grid.toRows)
private def box21995_10_gram211_run32 : Option (Grid 12) := box21995_10_gram211_run32Rows.map Grid.ofRows
private theorem box21995_10_gram211_run32_eq : (box21995_10_gram211_run0.bind (run row21995Orientation.signs 32 0x97419460712074ba71ba97b82196b7a461a4a194a174a16492836072b762764242b1769174917091409197818271a6b0b4a06190b460946074baa197a0977194a094a0644091978194719741a6b061b0b460946074ba)) = box21995_10_gram211_run32 := by decide +kernel

private def box21995_10_gram211_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram211_run32.bind (run row21995Orientation.signs 11 0x97419460712074ba71ba97b82196b7a461a4a194a174))).map Grid.toRows)
private def box21995_10_gram211_run64 : Option (Grid 12) := box21995_10_gram211_run64Rows.map Grid.ofRows
private theorem box21995_10_gram211_run64_eq : (box21995_10_gram211_run32.bind (run row21995Orientation.signs 11 0x97419460712074ba71ba97b82196b7a461a4a194a174)) = box21995_10_gram211_run64 := by decide +kernel

private theorem box21995_10_gram211_run : box21995_10_gram207_right.bind (run row21995Orientation.signs 75 0x97419460712074ba71ba97b82196b7a461a4a194a174a16492836072b762764242b1769174917091409197818271a6b0b4a06190b460946074baa197a0977194a094a0644091978194719741a6b061b0b460946074ba7194a06460b2a6b0b690b460946074ba97b8a09760b2b732b690b46097b898b3b25360b2b73291b0b690b720b310a0b9b25360b290b1a091b351b251b05191b0) = box21995_10_gram211_run64 :=
  run_from_eq row21995Orientation.signs 32 43 0x97419460712074ba71ba97b82196b7a461a4a194a174a16492836072b762764242b1769174917091409197818271a6b0b4a06190b460946074baa197a0977194a094a0644091978194719741a6b061b0b460946074ba7194a06460b2a6b0b690b460946074ba97b8a09760b2b732b690b46097b898b3b25360b2b73291b0b690b720b310a0b9b25360b290b1a091b351b251b05191b0 box21995_10_gram211_run0_eq (run_from_eq row21995Orientation.signs 32 11 0x97419460712074ba71ba97b82196b7a461a4a194a174a16492836072b762764242b1769174917091409197818271a6b0b4a06190b460946074baa197a0977194a094a0644091978194719741a6b061b0b460946074ba box21995_10_gram211_run32_eq (box21995_10_gram211_run64_eq))

def box21995_10_gram211 : Tree 12 := .close 75 0x97419460712074ba71ba97b82196b7a461a4a194a174a16492836072b762764242b1769174917091409197818271a6b0b4a06190b460946074baa197a0977194a094a0644091978194719741a6b061b0b460946074ba7194a06460b2a6b0b690b460946074ba97b8a09760b2b732b690b46097b898b3b25360b2b73291b0b690b720b310a0b9b25360b290b1a091b351b251b05191b0
private theorem box21995_10_gram211_checked : box21995_10_gram211.checkToFrom row21995Orientation.signs (fun _ => false) box21995_10_gram207_right = true :=
  Tree.checkToFrom_close_eq box21995_10_gram211_run (by decide +kernel)

def box21995_10_gram207 : Tree 12 := .split 8 0x7120321073857053a0b2b25121505310 1 11 (131945082456592) box21995_10_gram208 box21995_10_gram211
private theorem box21995_10_gram207_checked : box21995_10_gram207.checkToFrom row21995Orientation.signs (fun _ => false) box21995_10_gram205_right = true :=
  Tree.checkToFrom_split_eq box21995_10_gram207_run box21995_10_gram207_left_eq box21995_10_gram207_right_eq box21995_10_gram208_checked box21995_10_gram211_checked

def box21995_10_gram205 : Tree 12 := .split 4 0xa1b991b0b690b051 0 5 (175620698837816) box21995_10_gram206 box21995_10_gram207
private theorem box21995_10_gram205_checked : box21995_10_gram205.checkToFrom row21995Orientation.signs (fun _ => false) box21995_10_gram191_right = true :=
  Tree.checkToFrom_split_eq box21995_10_gram205_run box21995_10_gram205_left_eq box21995_10_gram205_right_eq box21995_10_gram206_checked box21995_10_gram207_checked

def box21995_10_gram191 : Tree 12 := .split 9 0x213032102130321073857032325021505310 1 11 (126285115951732) box21995_10_gram192 box21995_10_gram205
theorem box21995_10_gram191_checked : box21995_10_gram191.checkToFrom row21995Orientation.signs (fun _ => false) box21995_10_gram190_left = true :=
  Tree.checkToFrom_split_eq box21995_10_gram191_run box21995_10_gram191_left_eq box21995_10_gram191_right_eq box21995_10_gram192_checked box21995_10_gram205_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
