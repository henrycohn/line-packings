module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box06.Bounds

/-! # Gram checks for row 21995 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box21995_6_gram104_run : box21995_6_gram103_left.bind (run row21995Orientation.signs 0 0x0) = box21995_6_gram103_left :=
  run_from_zero row21995Orientation.signs 0 box21995_6_gram103_left

private def box21995_6_gram104_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_6_gram103_left 0 0 0 5 (184853645763409) false).map Grid.toRows)
private def box21995_6_gram104_left : Option (Grid 12) := box21995_6_gram104_leftRows.map Grid.ofRows
private theorem box21995_6_gram104_left_eq : splitChild? row21995Orientation.signs box21995_6_gram103_left 0 0 0 5 (184853645763409) false = box21995_6_gram104_left := by decide +kernel

private def box21995_6_gram104_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_6_gram103_left 0 0 0 5 (184853645763409) true).map Grid.toRows)
private def box21995_6_gram104_right : Option (Grid 12) := box21995_6_gram104_rightRows.map Grid.ofRows
private theorem box21995_6_gram104_right_eq : splitChild? row21995Orientation.signs box21995_6_gram103_left 0 0 0 5 (184853645763409) true = box21995_6_gram104_right := by decide +kernel

private def box21995_6_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_6_gram104_left.bind (run row21995Orientation.signs 6 0x213032102130321021505310))).map Grid.toRows)
private def box21995_6_gram105_run0 : Option (Grid 12) := box21995_6_gram105_run0Rows.map Grid.ofRows
private theorem box21995_6_gram105_run0_eq : (box21995_6_gram104_left.bind (run row21995Orientation.signs 6 0x213032102130321021505310)) = box21995_6_gram105_run0 := by decide +kernel

private theorem box21995_6_gram105_run : box21995_6_gram104_left.bind (run row21995Orientation.signs 6 0x213032102130321021505310) = box21995_6_gram105_run0 :=
  box21995_6_gram105_run0_eq

private def box21995_6_gram105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_6_gram105_run0 0 0 1 11 (124863385436576) false).map Grid.toRows)
private def box21995_6_gram105_left : Option (Grid 12) := box21995_6_gram105_leftRows.map Grid.ofRows
private theorem box21995_6_gram105_left_eq : splitChild? row21995Orientation.signs box21995_6_gram105_run0 0 0 1 11 (124863385436576) false = box21995_6_gram105_left := by decide +kernel

private def box21995_6_gram105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_6_gram105_run0 0 0 1 11 (124863385436576) true).map Grid.toRows)
private def box21995_6_gram105_right : Option (Grid 12) := box21995_6_gram105_rightRows.map Grid.ofRows
private theorem box21995_6_gram105_right_eq : splitChild? row21995Orientation.signs box21995_6_gram105_run0 0 0 1 11 (124863385436576) true = box21995_6_gram105_right := by decide +kernel

private def box21995_6_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_6_gram105_left.bind (run row21995Orientation.signs 18 0x73857532738575327385753273857532738575327385753254b1b460b6907385b0513210))).map Grid.toRows)
private def box21995_6_gram106_run0 : Option (Grid 12) := box21995_6_gram106_run0Rows.map Grid.ofRows
private theorem box21995_6_gram106_run0_eq : (box21995_6_gram105_left.bind (run row21995Orientation.signs 18 0x73857532738575327385753273857532738575327385753254b1b460b6907385b0513210)) = box21995_6_gram106_run0 := by decide +kernel

private theorem box21995_6_gram106_run : box21995_6_gram105_left.bind (run row21995Orientation.signs 18 0x73857532738575327385753273857532738575327385753254b1b460b6907385b0513210) = box21995_6_gram106_run0 :=
  box21995_6_gram106_run0_eq

private def box21995_6_gram106_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_6_gram106_run0 0 0 0 5 (174093501401592) false).map Grid.toRows)
private def box21995_6_gram106_left : Option (Grid 12) := box21995_6_gram106_leftRows.map Grid.ofRows
private theorem box21995_6_gram106_left_eq : splitChild? row21995Orientation.signs box21995_6_gram106_run0 0 0 0 5 (174093501401592) false = box21995_6_gram106_left := by decide +kernel

private def box21995_6_gram106_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_6_gram106_run0 0 0 0 5 (174093501401592) true).map Grid.toRows)
private def box21995_6_gram106_right : Option (Grid 12) := box21995_6_gram106_rightRows.map Grid.ofRows
private theorem box21995_6_gram106_right_eq : splitChild? row21995Orientation.signs box21995_6_gram106_run0 0 0 0 5 (174093501401592) true = box21995_6_gram106_right := by decide +kernel

private def box21995_6_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_6_gram106_left.bind (run row21995Orientation.signs 32 0x5420541040baa0974296705474919781947154719741b46094607120921074ba719460b2b73275329781b25191b0b69021307120321074ba97b8738598b371537053b7327532b351b251b051325021505310))).map Grid.toRows)
private def box21995_6_gram107_run0 : Option (Grid 12) := box21995_6_gram107_run0Rows.map Grid.ofRows
private theorem box21995_6_gram107_run0_eq : (box21995_6_gram106_left.bind (run row21995Orientation.signs 32 0x5420541040baa0974296705474919781947154719741b46094607120921074ba719460b2b73275329781b25191b0b69021307120321074ba97b8738598b371537053b7327532b351b251b051325021505310)) = box21995_6_gram107_run0 := by decide +kernel

private def box21995_6_gram107_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_6_gram107_run0.bind (run row21995Orientation.signs 9 0x5420541040baa09742967054749197819471))).map Grid.toRows)
private def box21995_6_gram107_run32 : Option (Grid 12) := box21995_6_gram107_run32Rows.map Grid.ofRows
private theorem box21995_6_gram107_run32_eq : (box21995_6_gram107_run0.bind (run row21995Orientation.signs 9 0x5420541040baa09742967054749197819471)) = box21995_6_gram107_run32 := by decide +kernel

private theorem box21995_6_gram107_run : box21995_6_gram106_left.bind (run row21995Orientation.signs 41 0x5420541040baa0974296705474919781947154719741b46094607120921074ba719460b2b73275329781b25191b0b69021307120321074ba97b8738598b371537053b7327532b351b251b051325021505310) = box21995_6_gram107_run32 :=
  run_from_eq row21995Orientation.signs 32 9 0x5420541040baa0974296705474919781947154719741b46094607120921074ba719460b2b73275329781b25191b0b69021307120321074ba97b8738598b371537053b7327532b351b251b051325021505310 box21995_6_gram107_run0_eq (box21995_6_gram107_run32_eq)

def box21995_6_gram107 : Tree 12 := .close 41 0x5420541040baa0974296705474919781947154719741b46094607120921074ba719460b2b73275329781b25191b0b69021307120321074ba97b8738598b371537053b7327532b351b251b051325021505310
private theorem box21995_6_gram107_checked : box21995_6_gram107.checkToFrom row21995Orientation.signs (fun _ => false) box21995_6_gram106_left = true :=
  Tree.checkToFrom_close_eq box21995_6_gram107_run (by decide +kernel)

private def box21995_6_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_6_gram106_right.bind (run row21995Orientation.signs 32 0x764242b1769197819871b2619741b4a0b6906190b46094609160712074baa097a0874296219671946184928360727642869176918491978194718271b751705198419741864074ba429684757194618486939283753284919781948154718271b75198414231403174ba73858475437571948453b732753274919781547174ba738543757194b73275328691978174ba97b873858693715361b2b732753254b163b091b061b0b460712084103210738598b3b253805370537532b351b251b051325021505310))).map Grid.toRows)
private def box21995_6_gram108_run0 : Option (Grid 12) := box21995_6_gram108_run0Rows.map Grid.ofRows
private theorem box21995_6_gram108_run0_eq : (box21995_6_gram106_right.bind (run row21995Orientation.signs 32 0x764242b1769197819871b2619741b4a0b6906190b46094609160712074baa097a0874296219671946184928360727642869176918491978194718271b751705198419741864074ba429684757194618486939283753284919781948154718271b75198414231403174ba73858475437571948453b732753274919781547174ba738543757194b73275328691978174ba97b873858693715361b2b732753254b163b091b061b0b460712084103210738598b3b253805370537532b351b251b051325021505310)) = box21995_6_gram108_run0 := by decide +kernel

private def box21995_6_gram108_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_6_gram108_run0.bind (run row21995Orientation.signs 32 0x764242b1769197819871b2619741b4a0b6906190b46094609160712074baa097a0874296219671946184928360727642869176918491978194718271b751705198419741864074ba429684757194618486939283753284919781948154718271b75198414231403174ba73858475437571948453b732753274919781547174ba738543757194))).map Grid.toRows)
private def box21995_6_gram108_run32 : Option (Grid 12) := box21995_6_gram108_run32Rows.map Grid.ofRows
private theorem box21995_6_gram108_run32_eq : (box21995_6_gram108_run0.bind (run row21995Orientation.signs 32 0x764242b1769197819871b2619741b4a0b6906190b46094609160712074baa097a0874296219671946184928360727642869176918491978194718271b751705198419741864074ba429684757194618486939283753284919781948154718271b75198414231403174ba73858475437571948453b732753274919781547174ba738543757194)) = box21995_6_gram108_run32 := by decide +kernel

private def box21995_6_gram108_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_6_gram108_run32.bind (run row21995Orientation.signs 32 0x764242b1769197819871b2619741b4a0b6906190b46094609160712074baa097a0874296219671946184928360727642869176918491978194718271b7517051984197418640))).map Grid.toRows)
private def box21995_6_gram108_run64 : Option (Grid 12) := box21995_6_gram108_run64Rows.map Grid.ofRows
private theorem box21995_6_gram108_run64_eq : (box21995_6_gram108_run32.bind (run row21995Orientation.signs 32 0x764242b1769197819871b2619741b4a0b6906190b46094609160712074baa097a0874296219671946184928360727642869176918491978194718271b7517051984197418640)) = box21995_6_gram108_run64 := by decide +kernel

private def box21995_6_gram108_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_6_gram108_run64.bind (run row21995Orientation.signs 3 0x764242b17691))).map Grid.toRows)
private def box21995_6_gram108_run96 : Option (Grid 12) := box21995_6_gram108_run96Rows.map Grid.ofRows
private theorem box21995_6_gram108_run96_eq : (box21995_6_gram108_run64.bind (run row21995Orientation.signs 3 0x764242b17691)) = box21995_6_gram108_run96 := by decide +kernel

private theorem box21995_6_gram108_run : box21995_6_gram106_right.bind (run row21995Orientation.signs 99 0x764242b1769197819871b2619741b4a0b6906190b46094609160712074baa097a0874296219671946184928360727642869176918491978194718271b751705198419741864074ba429684757194618486939283753284919781948154718271b75198414231403174ba73858475437571948453b732753274919781547174ba738543757194b73275328691978174ba97b873858693715361b2b732753254b163b091b061b0b460712084103210738598b3b253805370537532b351b251b051325021505310) = box21995_6_gram108_run96 :=
  run_from_eq row21995Orientation.signs 32 67 0x764242b1769197819871b2619741b4a0b6906190b46094609160712074baa097a0874296219671946184928360727642869176918491978194718271b751705198419741864074ba429684757194618486939283753284919781948154718271b75198414231403174ba73858475437571948453b732753274919781547174ba738543757194b73275328691978174ba97b873858693715361b2b732753254b163b091b061b0b460712084103210738598b3b253805370537532b351b251b051325021505310 box21995_6_gram108_run0_eq (run_from_eq row21995Orientation.signs 32 35 0x764242b1769197819871b2619741b4a0b6906190b46094609160712074baa097a0874296219671946184928360727642869176918491978194718271b751705198419741864074ba429684757194618486939283753284919781948154718271b75198414231403174ba73858475437571948453b732753274919781547174ba738543757194 box21995_6_gram108_run32_eq (run_from_eq row21995Orientation.signs 32 3 0x764242b1769197819871b2619741b4a0b6906190b46094609160712074baa097a0874296219671946184928360727642869176918491978194718271b7517051984197418640 box21995_6_gram108_run64_eq (box21995_6_gram108_run96_eq)))

def box21995_6_gram108 : Tree 12 := .close 99 0x764242b1769197819871b2619741b4a0b6906190b46094609160712074baa097a0874296219671946184928360727642869176918491978194718271b751705198419741864074ba429684757194618486939283753284919781948154718271b75198414231403174ba73858475437571948453b732753274919781547174ba738543757194b73275328691978174ba97b873858693715361b2b732753254b163b091b061b0b460712084103210738598b3b253805370537532b351b251b051325021505310
private theorem box21995_6_gram108_checked : box21995_6_gram108.checkToFrom row21995Orientation.signs (fun _ => false) box21995_6_gram106_right = true :=
  Tree.checkToFrom_close_eq box21995_6_gram108_run (by decide +kernel)

def box21995_6_gram106 : Tree 12 := .split 18 0x73857532738575327385753273857532738575327385753254b1b460b6907385b0513210 0 5 (174093501401592) box21995_6_gram107 box21995_6_gram108
private theorem box21995_6_gram106_checked : box21995_6_gram106.checkToFrom row21995Orientation.signs (fun _ => false) box21995_6_gram105_left = true :=
  Tree.checkToFrom_split_eq box21995_6_gram106_run box21995_6_gram106_left_eq box21995_6_gram106_right_eq box21995_6_gram107_checked box21995_6_gram108_checked

private def box21995_6_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_6_gram105_right.bind (run row21995Orientation.signs 10 0x73857532738575327385b460a1b991b0b690b051))).map Grid.toRows)
private def box21995_6_gram109_run0 : Option (Grid 12) := box21995_6_gram109_run0Rows.map Grid.ofRows
private theorem box21995_6_gram109_run0_eq : (box21995_6_gram105_right.bind (run row21995Orientation.signs 10 0x73857532738575327385b460a1b991b0b690b051)) = box21995_6_gram109_run0 := by decide +kernel

private theorem box21995_6_gram109_run : box21995_6_gram105_right.bind (run row21995Orientation.signs 10 0x73857532738575327385b460a1b991b0b690b051) = box21995_6_gram109_run0 :=
  box21995_6_gram109_run0_eq

private def box21995_6_gram109_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_6_gram109_run0 0 0 0 5 (174093501401592) false).map Grid.toRows)
private def box21995_6_gram109_left : Option (Grid 12) := box21995_6_gram109_leftRows.map Grid.ofRows
private theorem box21995_6_gram109_left_eq : splitChild? row21995Orientation.signs box21995_6_gram109_run0 0 0 0 5 (174093501401592) false = box21995_6_gram109_left := by decide +kernel

private def box21995_6_gram109_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_6_gram109_run0 0 0 0 5 (174093501401592) true).map Grid.toRows)
private def box21995_6_gram109_right : Option (Grid 12) := box21995_6_gram109_rightRows.map Grid.ofRows
private theorem box21995_6_gram109_right_eq : splitChild? row21995Orientation.signs box21995_6_gram109_run0 0 0 0 5 (174093501401592) true = box21995_6_gram109_right := by decide +kernel

private def box21995_6_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_6_gram109_left.bind (run row21995Orientation.signs 25 0x40baa097a09140919781974191b0b4909460712074ba97b898b371537053a0b260b2b73290b1b351b251b051325021505310))).map Grid.toRows)
private def box21995_6_gram110_run0 : Option (Grid 12) := box21995_6_gram110_run0Rows.map Grid.ofRows
private theorem box21995_6_gram110_run0_eq : (box21995_6_gram109_left.bind (run row21995Orientation.signs 25 0x40baa097a09140919781974191b0b4909460712074ba97b898b371537053a0b260b2b73290b1b351b251b051325021505310)) = box21995_6_gram110_run0 := by decide +kernel

private theorem box21995_6_gram110_run : box21995_6_gram109_left.bind (run row21995Orientation.signs 25 0x40baa097a09140919781974191b0b4909460712074ba97b898b371537053a0b260b2b73290b1b351b251b051325021505310) = box21995_6_gram110_run0 :=
  box21995_6_gram110_run0_eq

def box21995_6_gram110 : Tree 12 := .close 25 0x40baa097a09140919781974191b0b4909460712074ba97b898b371537053a0b260b2b73290b1b351b251b051325021505310
private theorem box21995_6_gram110_checked : box21995_6_gram110.checkToFrom row21995Orientation.signs (fun _ => false) box21995_6_gram109_left = true :=
  Tree.checkToFrom_close_eq box21995_6_gram110_run (by decide +kernel)

private def box21995_6_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_6_gram109_right.bind (run row21995Orientation.signs 32 0xb175b7a471947532b491749197819471b460946074ba97b87385719460b2b7327532978191b0b690b4609460b7207120321074ba97b8738598b3b2537153705360b2b7327532b351b251b051325021505310))).map Grid.toRows)
private def box21995_6_gram111_run0 : Option (Grid 12) := box21995_6_gram111_run0Rows.map Grid.ofRows
private theorem box21995_6_gram111_run0_eq : (box21995_6_gram109_right.bind (run row21995Orientation.signs 32 0xb175b7a471947532b491749197819471b460946074ba97b87385719460b2b7327532978191b0b690b4609460b7207120321074ba97b8738598b3b2537153705360b2b7327532b351b251b051325021505310)) = box21995_6_gram111_run0 := by decide +kernel

private def box21995_6_gram111_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_6_gram111_run0.bind (run row21995Orientation.signs 9 0xb175b7a471947532b491749197819471b460))).map Grid.toRows)
private def box21995_6_gram111_run32 : Option (Grid 12) := box21995_6_gram111_run32Rows.map Grid.ofRows
private theorem box21995_6_gram111_run32_eq : (box21995_6_gram111_run0.bind (run row21995Orientation.signs 9 0xb175b7a471947532b491749197819471b460)) = box21995_6_gram111_run32 := by decide +kernel

private theorem box21995_6_gram111_run : box21995_6_gram109_right.bind (run row21995Orientation.signs 41 0xb175b7a471947532b491749197819471b460946074ba97b87385719460b2b7327532978191b0b690b4609460b7207120321074ba97b8738598b3b2537153705360b2b7327532b351b251b051325021505310) = box21995_6_gram111_run32 :=
  run_from_eq row21995Orientation.signs 32 9 0xb175b7a471947532b491749197819471b460946074ba97b87385719460b2b7327532978191b0b690b4609460b7207120321074ba97b8738598b3b2537153705360b2b7327532b351b251b051325021505310 box21995_6_gram111_run0_eq (box21995_6_gram111_run32_eq)

def box21995_6_gram111 : Tree 12 := .close 41 0xb175b7a471947532b491749197819471b460946074ba97b87385719460b2b7327532978191b0b690b4609460b7207120321074ba97b8738598b3b2537153705360b2b7327532b351b251b051325021505310
private theorem box21995_6_gram111_checked : box21995_6_gram111.checkToFrom row21995Orientation.signs (fun _ => false) box21995_6_gram109_right = true :=
  Tree.checkToFrom_close_eq box21995_6_gram111_run (by decide +kernel)

def box21995_6_gram109 : Tree 12 := .split 10 0x73857532738575327385b460a1b991b0b690b051 0 5 (174093501401592) box21995_6_gram110 box21995_6_gram111
private theorem box21995_6_gram109_checked : box21995_6_gram109.checkToFrom row21995Orientation.signs (fun _ => false) box21995_6_gram105_right = true :=
  Tree.checkToFrom_split_eq box21995_6_gram109_run box21995_6_gram109_left_eq box21995_6_gram109_right_eq box21995_6_gram110_checked box21995_6_gram111_checked

def box21995_6_gram105 : Tree 12 := .split 6 0x213032102130321021505310 1 11 (124863385436576) box21995_6_gram106 box21995_6_gram109
private theorem box21995_6_gram105_checked : box21995_6_gram105.checkToFrom row21995Orientation.signs (fun _ => false) box21995_6_gram104_left = true :=
  Tree.checkToFrom_split_eq box21995_6_gram105_run box21995_6_gram105_left_eq box21995_6_gram105_right_eq box21995_6_gram106_checked box21995_6_gram109_checked

private def box21995_6_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_6_gram104_right.bind (run row21995Orientation.signs 2 0x73855310))).map Grid.toRows)
private def box21995_6_gram112_run0 : Option (Grid 12) := box21995_6_gram112_run0Rows.map Grid.ofRows
private theorem box21995_6_gram112_run0_eq : (box21995_6_gram104_right.bind (run row21995Orientation.signs 2 0x73855310)) = box21995_6_gram112_run0 := by decide +kernel

private theorem box21995_6_gram112_run : box21995_6_gram104_right.bind (run row21995Orientation.signs 2 0x73855310) = box21995_6_gram112_run0 :=
  box21995_6_gram112_run0_eq

private def box21995_6_gram112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_6_gram112_run0 0 0 1 11 (124863385436576) false).map Grid.toRows)
private def box21995_6_gram112_left : Option (Grid 12) := box21995_6_gram112_leftRows.map Grid.ofRows
private theorem box21995_6_gram112_left_eq : splitChild? row21995Orientation.signs box21995_6_gram112_run0 0 0 1 11 (124863385436576) false = box21995_6_gram112_left := by decide +kernel

private def box21995_6_gram112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_6_gram112_run0 0 0 1 11 (124863385436576) true).map Grid.toRows)
private def box21995_6_gram112_right : Option (Grid 12) := box21995_6_gram112_rightRows.map Grid.ofRows
private theorem box21995_6_gram112_right_eq : splitChild? row21995Orientation.signs box21995_6_gram112_run0 0 0 1 11 (124863385436576) true = box21995_6_gram112_right := by decide +kernel

private def box21995_6_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_6_gram112_left.bind (run row21995Orientation.signs 2 0x98b3b351))).map Grid.toRows)
private def box21995_6_gram113_run0 : Option (Grid 12) := box21995_6_gram113_run0Rows.map Grid.ofRows
private theorem box21995_6_gram113_run0_eq : (box21995_6_gram112_left.bind (run row21995Orientation.signs 2 0x98b3b351)) = box21995_6_gram113_run0 := by decide +kernel

private theorem box21995_6_gram113_run : box21995_6_gram112_left.bind (run row21995Orientation.signs 2 0x98b3b351) = box21995_6_gram113_run0 :=
  box21995_6_gram113_run0_eq

private def box21995_6_gram113_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_6_gram113_run0 0 0 0 5 (195613790125226) false).map Grid.toRows)
private def box21995_6_gram113_left : Option (Grid 12) := box21995_6_gram113_leftRows.map Grid.ofRows
private theorem box21995_6_gram113_left_eq : splitChild? row21995Orientation.signs box21995_6_gram113_run0 0 0 0 5 (195613790125226) false = box21995_6_gram113_left := by decide +kernel

private def box21995_6_gram113_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_6_gram113_run0 0 0 0 5 (195613790125226) true).map Grid.toRows)
private def box21995_6_gram113_right : Option (Grid 12) := box21995_6_gram113_rightRows.map Grid.ofRows
private theorem box21995_6_gram113_right_eq : splitChild? row21995Orientation.signs box21995_6_gram113_run0 0 0 0 5 (195613790125226) true = box21995_6_gram113_right := by decide +kernel

private def box21995_6_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_6_gram113_left.bind (run row21995Orientation.signs 9 0x712032107385825371537053703221505310))).map Grid.toRows)
private def box21995_6_gram114_run0 : Option (Grid 12) := box21995_6_gram114_run0Rows.map Grid.ofRows
private theorem box21995_6_gram114_run0_eq : (box21995_6_gram113_left.bind (run row21995Orientation.signs 9 0x712032107385825371537053703221505310)) = box21995_6_gram114_run0 := by decide +kernel

private theorem box21995_6_gram114_run : box21995_6_gram113_left.bind (run row21995Orientation.signs 9 0x712032107385825371537053703221505310) = box21995_6_gram114_run0 :=
  box21995_6_gram114_run0_eq

private def box21995_6_gram114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_6_gram114_run0 0 0 1 11 (119041203361543) false).map Grid.toRows)
private def box21995_6_gram114_left : Option (Grid 12) := box21995_6_gram114_leftRows.map Grid.ofRows
private theorem box21995_6_gram114_left_eq : splitChild? row21995Orientation.signs box21995_6_gram114_run0 0 0 1 11 (119041203361543) false = box21995_6_gram114_left := by decide +kernel

private def box21995_6_gram114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_6_gram114_run0 0 0 1 11 (119041203361543) true).map Grid.toRows)
private def box21995_6_gram114_right : Option (Grid 12) := box21995_6_gram114_rightRows.map Grid.ofRows
private theorem box21995_6_gram114_right_eq : splitChild? row21995Orientation.signs box21995_6_gram114_run0 0 0 1 11 (119041203361543) true = box21995_6_gram114_right := by decide +kernel

private def box21995_6_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_6_gram114_left.bind (run row21995Orientation.signs 12 0x74919781b46097b891b0b690b72098b3b732b351b251b051))).map Grid.toRows)
private def box21995_6_gram115_run0 : Option (Grid 12) := box21995_6_gram115_run0Rows.map Grid.ofRows
private theorem box21995_6_gram115_run0_eq : (box21995_6_gram114_left.bind (run row21995Orientation.signs 12 0x74919781b46097b891b0b690b72098b3b732b351b251b051)) = box21995_6_gram115_run0 := by decide +kernel

private theorem box21995_6_gram115_run : box21995_6_gram114_left.bind (run row21995Orientation.signs 12 0x74919781b46097b891b0b690b72098b3b732b351b251b051) = box21995_6_gram115_run0 :=
  box21995_6_gram115_run0_eq

private def box21995_6_gram115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_6_gram115_run0 0 0 0 5 (190233717944317) false).map Grid.toRows)
private def box21995_6_gram115_left : Option (Grid 12) := box21995_6_gram115_leftRows.map Grid.ofRows
private theorem box21995_6_gram115_left_eq : splitChild? row21995Orientation.signs box21995_6_gram115_run0 0 0 0 5 (190233717944317) false = box21995_6_gram115_left := by decide +kernel

private def box21995_6_gram115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_6_gram115_run0 0 0 0 5 (190233717944317) true).map Grid.toRows)
private def box21995_6_gram115_right : Option (Grid 12) := box21995_6_gram115_rightRows.map Grid.ofRows
private theorem box21995_6_gram115_right_eq : splitChild? row21995Orientation.signs box21995_6_gram115_run0 0 0 0 5 (190233717944317) true = box21995_6_gram115_right := by decide +kernel

private def box21995_6_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_6_gram115_left.bind (run row21995Orientation.signs 31 0xa197a19471949174a16461b2749194719741a6b0b6909460712074ba97b8a08798b380b380537053a8b2a0b260b2b7327132b351b251b051325021505310))).map Grid.toRows)
private def box21995_6_gram116_run0 : Option (Grid 12) := box21995_6_gram116_run0Rows.map Grid.ofRows
private theorem box21995_6_gram116_run0_eq : (box21995_6_gram115_left.bind (run row21995Orientation.signs 31 0xa197a19471949174a16461b2749194719741a6b0b6909460712074ba97b8a08798b380b380537053a8b2a0b260b2b7327132b351b251b051325021505310)) = box21995_6_gram116_run0 := by decide +kernel

private theorem box21995_6_gram116_run : box21995_6_gram115_left.bind (run row21995Orientation.signs 31 0xa197a19471949174a16461b2749194719741a6b0b6909460712074ba97b8a08798b380b380537053a8b2a0b260b2b7327132b351b251b051325021505310) = box21995_6_gram116_run0 :=
  box21995_6_gram116_run0_eq

def box21995_6_gram116 : Tree 12 := .close 31 0xa197a19471949174a16461b2749194719741a6b0b6909460712074ba97b8a08798b380b380537053a8b2a0b260b2b7327132b351b251b051325021505310
private theorem box21995_6_gram116_checked : box21995_6_gram116.checkToFrom row21995Orientation.signs (fun _ => false) box21995_6_gram115_left = true :=
  Tree.checkToFrom_close_eq box21995_6_gram116_run (by decide +kernel)

private def box21995_6_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_6_gram115_right.bind (run row21995Orientation.signs 27 0x9741946074ba97b8719460b24091b74191b0b690b4609460b720712074ba97b89083805360b2b7327132b351b251b051325021505310))).map Grid.toRows)
private def box21995_6_gram117_run0 : Option (Grid 12) := box21995_6_gram117_run0Rows.map Grid.ofRows
private theorem box21995_6_gram117_run0_eq : (box21995_6_gram115_right.bind (run row21995Orientation.signs 27 0x9741946074ba97b8719460b24091b74191b0b690b4609460b720712074ba97b89083805360b2b7327132b351b251b051325021505310)) = box21995_6_gram117_run0 := by decide +kernel

private theorem box21995_6_gram117_run : box21995_6_gram115_right.bind (run row21995Orientation.signs 27 0x9741946074ba97b8719460b24091b74191b0b690b4609460b720712074ba97b89083805360b2b7327132b351b251b051325021505310) = box21995_6_gram117_run0 :=
  box21995_6_gram117_run0_eq

def box21995_6_gram117 : Tree 12 := .close 27 0x9741946074ba97b8719460b24091b74191b0b690b4609460b720712074ba97b89083805360b2b7327132b351b251b051325021505310
private theorem box21995_6_gram117_checked : box21995_6_gram117.checkToFrom row21995Orientation.signs (fun _ => false) box21995_6_gram115_right = true :=
  Tree.checkToFrom_close_eq box21995_6_gram117_run (by decide +kernel)

def box21995_6_gram115 : Tree 12 := .split 12 0x74919781b46097b891b0b690b72098b3b732b351b251b051 0 5 (190233717944317) box21995_6_gram116 box21995_6_gram117
private theorem box21995_6_gram115_checked : box21995_6_gram115.checkToFrom row21995Orientation.signs (fun _ => false) box21995_6_gram114_left = true :=
  Tree.checkToFrom_split_eq box21995_6_gram115_run box21995_6_gram115_left_eq box21995_6_gram115_right_eq box21995_6_gram116_checked box21995_6_gram117_checked

private def box21995_6_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_6_gram114_right.bind (run row21995Orientation.signs 32 0x74ba71949781b46074ba71949781b690b4609460719460b29781b69074ba7194b46074ba60b27491b690b460946060b2b69060b2b73297b898b3b253b73291b0b690b720b310b253b351b251b051))).map Grid.toRows)
private def box21995_6_gram118_run0 : Option (Grid 12) := box21995_6_gram118_run0Rows.map Grid.ofRows
private theorem box21995_6_gram118_run0_eq : (box21995_6_gram114_right.bind (run row21995Orientation.signs 32 0x74ba71949781b46074ba71949781b690b4609460719460b29781b69074ba7194b46074ba60b27491b690b460946060b2b69060b2b73297b898b3b253b73291b0b690b720b310b253b351b251b051)) = box21995_6_gram118_run0 := by decide +kernel

private def box21995_6_gram118_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_6_gram118_run0.bind (run row21995Orientation.signs 7 0x74ba71949781b46074ba71949781))).map Grid.toRows)
private def box21995_6_gram118_run32 : Option (Grid 12) := box21995_6_gram118_run32Rows.map Grid.ofRows
private theorem box21995_6_gram118_run32_eq : (box21995_6_gram118_run0.bind (run row21995Orientation.signs 7 0x74ba71949781b46074ba71949781)) = box21995_6_gram118_run32 := by decide +kernel

private theorem box21995_6_gram118_run : box21995_6_gram114_right.bind (run row21995Orientation.signs 39 0x74ba71949781b46074ba71949781b690b4609460719460b29781b69074ba7194b46074ba60b27491b690b460946060b2b69060b2b73297b898b3b253b73291b0b690b720b310b253b351b251b051) = box21995_6_gram118_run32 :=
  run_from_eq row21995Orientation.signs 32 7 0x74ba71949781b46074ba71949781b690b4609460719460b29781b69074ba7194b46074ba60b27491b690b460946060b2b69060b2b73297b898b3b253b73291b0b690b720b310b253b351b251b051 box21995_6_gram118_run0_eq (box21995_6_gram118_run32_eq)

private def box21995_6_gram118_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_6_gram118_run32 0 0 0 5 (190233717944317) false).map Grid.toRows)
private def box21995_6_gram118_left : Option (Grid 12) := box21995_6_gram118_leftRows.map Grid.ofRows
private theorem box21995_6_gram118_left_eq : splitChild? row21995Orientation.signs box21995_6_gram118_run32 0 0 0 5 (190233717944317) false = box21995_6_gram118_left := by decide +kernel

private def box21995_6_gram118_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_6_gram118_run32 0 0 0 5 (190233717944317) true).map Grid.toRows)
private def box21995_6_gram118_right : Option (Grid 12) := box21995_6_gram118_rightRows.map Grid.ofRows
private theorem box21995_6_gram118_right_eq : splitChild? row21995Orientation.signs box21995_6_gram118_run32 0 0 0 5 (190233717944317) true = box21995_6_gram118_right := by decide +kernel

private def box21995_6_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_6_gram118_left.bind (run row21995Orientation.signs 26 0x9074906460b240b1b491978198719471974191b0b690b4609460712074ba7194b25360b2b7329781b351b251b051325021505310))).map Grid.toRows)
private def box21995_6_gram119_run0 : Option (Grid 12) := box21995_6_gram119_run0Rows.map Grid.ofRows
private theorem box21995_6_gram119_run0_eq : (box21995_6_gram118_left.bind (run row21995Orientation.signs 26 0x9074906460b240b1b491978198719471974191b0b690b4609460712074ba7194b25360b2b7329781b351b251b051325021505310)) = box21995_6_gram119_run0 := by decide +kernel

private theorem box21995_6_gram119_run : box21995_6_gram118_left.bind (run row21995Orientation.signs 26 0x9074906460b240b1b491978198719471974191b0b690b4609460712074ba7194b25360b2b7329781b351b251b051325021505310) = box21995_6_gram119_run0 :=
  box21995_6_gram119_run0_eq

def box21995_6_gram119 : Tree 12 := .close 26 0x9074906460b240b1b491978198719471974191b0b690b4609460712074ba7194b25360b2b7329781b351b251b051325021505310
private theorem box21995_6_gram119_checked : box21995_6_gram119.checkToFrom row21995Orientation.signs (fun _ => false) box21995_6_gram118_left = true :=
  Tree.checkToFrom_close_eq box21995_6_gram119_run (by decide +kernel)

private def box21995_6_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_6_gram118_right.bind (run row21995Orientation.signs 22 0x91749164749197819471974191b061b0b6909460712074ba9083805360b2b7329781b251b051325021505310))).map Grid.toRows)
private def box21995_6_gram120_run0 : Option (Grid 12) := box21995_6_gram120_run0Rows.map Grid.ofRows
private theorem box21995_6_gram120_run0_eq : (box21995_6_gram118_right.bind (run row21995Orientation.signs 22 0x91749164749197819471974191b061b0b6909460712074ba9083805360b2b7329781b251b051325021505310)) = box21995_6_gram120_run0 := by decide +kernel

private theorem box21995_6_gram120_run : box21995_6_gram118_right.bind (run row21995Orientation.signs 22 0x91749164749197819471974191b061b0b6909460712074ba9083805360b2b7329781b251b051325021505310) = box21995_6_gram120_run0 :=
  box21995_6_gram120_run0_eq

def box21995_6_gram120 : Tree 12 := .close 22 0x91749164749197819471974191b061b0b6909460712074ba9083805360b2b7329781b251b051325021505310
private theorem box21995_6_gram120_checked : box21995_6_gram120.checkToFrom row21995Orientation.signs (fun _ => false) box21995_6_gram118_right = true :=
  Tree.checkToFrom_close_eq box21995_6_gram120_run (by decide +kernel)

def box21995_6_gram118 : Tree 12 := .split 39 0x74ba71949781b46074ba71949781b690b4609460719460b29781b69074ba7194b46074ba60b27491b690b460946060b2b69060b2b73297b898b3b253b73291b0b690b720b310b253b351b251b051 0 5 (190233717944317) box21995_6_gram119 box21995_6_gram120
private theorem box21995_6_gram118_checked : box21995_6_gram118.checkToFrom row21995Orientation.signs (fun _ => false) box21995_6_gram114_right = true :=
  Tree.checkToFrom_split_eq box21995_6_gram118_run box21995_6_gram118_left_eq box21995_6_gram118_right_eq box21995_6_gram119_checked box21995_6_gram120_checked

def box21995_6_gram114 : Tree 12 := .split 9 0x712032107385825371537053703221505310 1 11 (119041203361543) box21995_6_gram115 box21995_6_gram118
private theorem box21995_6_gram114_checked : box21995_6_gram114.checkToFrom row21995Orientation.signs (fun _ => false) box21995_6_gram113_left = true :=
  Tree.checkToFrom_split_eq box21995_6_gram114_run box21995_6_gram114_left_eq box21995_6_gram114_right_eq box21995_6_gram115_checked box21995_6_gram118_checked

private def box21995_6_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_6_gram113_right.bind (run row21995Orientation.signs 14 0x7120715321537032b69032107385908321538053b051325021505310))).map Grid.toRows)
private def box21995_6_gram121_run0 : Option (Grid 12) := box21995_6_gram121_run0Rows.map Grid.ofRows
private theorem box21995_6_gram121_run0_eq : (box21995_6_gram113_right.bind (run row21995Orientation.signs 14 0x7120715321537032b69032107385908321538053b051325021505310)) = box21995_6_gram121_run0 := by decide +kernel

private theorem box21995_6_gram121_run : box21995_6_gram113_right.bind (run row21995Orientation.signs 14 0x7120715321537032b69032107385908321538053b051325021505310) = box21995_6_gram121_run0 :=
  box21995_6_gram121_run0_eq

private def box21995_6_gram121_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_6_gram121_run0 0 0 1 11 (119041203361543) false).map Grid.toRows)
private def box21995_6_gram121_left : Option (Grid 12) := box21995_6_gram121_leftRows.map Grid.ofRows
private theorem box21995_6_gram121_left_eq : splitChild? row21995Orientation.signs box21995_6_gram121_run0 0 0 1 11 (119041203361543) false = box21995_6_gram121_left := by decide +kernel

private def box21995_6_gram121_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_6_gram121_run0 0 0 1 11 (119041203361543) true).map Grid.toRows)
private def box21995_6_gram121_right : Option (Grid 12) := box21995_6_gram121_rightRows.map Grid.ofRows
private theorem box21995_6_gram121_right_eq : splitChild? row21995Orientation.signs box21995_6_gram121_run0 0 0 1 11 (119041203361543) true = box21995_6_gram121_right := by decide +kernel

private def box21995_6_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_6_gram121_left.bind (run row21995Orientation.signs 8 0xb690b46060b2b690b253b351b251b051))).map Grid.toRows)
private def box21995_6_gram122_run0 : Option (Grid 12) := box21995_6_gram122_run0Rows.map Grid.ofRows
private theorem box21995_6_gram122_run0_eq : (box21995_6_gram121_left.bind (run row21995Orientation.signs 8 0xb690b46060b2b690b253b351b251b051)) = box21995_6_gram122_run0 := by decide +kernel

private theorem box21995_6_gram122_run : box21995_6_gram121_left.bind (run row21995Orientation.signs 8 0xb690b46060b2b690b253b351b251b051) = box21995_6_gram122_run0 :=
  box21995_6_gram122_run0_eq

private def box21995_6_gram122_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_6_gram122_run0 0 0 0 5 (200993862306134) false).map Grid.toRows)
private def box21995_6_gram122_left : Option (Grid 12) := box21995_6_gram122_leftRows.map Grid.ofRows
private theorem box21995_6_gram122_left_eq : splitChild? row21995Orientation.signs box21995_6_gram122_run0 0 0 0 5 (200993862306134) false = box21995_6_gram122_left := by decide +kernel

private def box21995_6_gram122_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_6_gram122_run0 0 0 0 5 (200993862306134) true).map Grid.toRows)
private def box21995_6_gram122_right : Option (Grid 12) := box21995_6_gram122_rightRows.map Grid.ofRows
private theorem box21995_6_gram122_right_eq : splitChild? row21995Orientation.signs box21995_6_gram122_run0 0 0 0 5 (200993862306134) true = box21995_6_gram122_right := by decide +kernel

private def box21995_6_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_6_gram122_left.bind (run row21995Orientation.signs 32 0x98719741946074ba71ba97b8a187a1947194a164a8b261b260b2b7327132409191b0b690a690b4909460b720321074baa0b997b8738598b385b382b390838053a0b260b2b732b351b251b051325021505310))).map Grid.toRows)
private def box21995_6_gram123_run0 : Option (Grid 12) := box21995_6_gram123_run0Rows.map Grid.ofRows
private theorem box21995_6_gram123_run0_eq : (box21995_6_gram122_left.bind (run row21995Orientation.signs 32 0x98719741946074ba71ba97b8a187a1947194a164a8b261b260b2b7327132409191b0b690a690b4909460b720321074baa0b997b8738598b385b382b390838053a0b260b2b732b351b251b051325021505310)) = box21995_6_gram123_run0 := by decide +kernel

private def box21995_6_gram123_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_6_gram123_run0.bind (run row21995Orientation.signs 9 0x98719741946074ba71ba97b8a187a1947194))).map Grid.toRows)
private def box21995_6_gram123_run32 : Option (Grid 12) := box21995_6_gram123_run32Rows.map Grid.ofRows
private theorem box21995_6_gram123_run32_eq : (box21995_6_gram123_run0.bind (run row21995Orientation.signs 9 0x98719741946074ba71ba97b8a187a1947194)) = box21995_6_gram123_run32 := by decide +kernel

private theorem box21995_6_gram123_run : box21995_6_gram122_left.bind (run row21995Orientation.signs 41 0x98719741946074ba71ba97b8a187a1947194a164a8b261b260b2b7327132409191b0b690a690b4909460b720321074baa0b997b8738598b385b382b390838053a0b260b2b732b351b251b051325021505310) = box21995_6_gram123_run32 :=
  run_from_eq row21995Orientation.signs 32 9 0x98719741946074ba71ba97b8a187a1947194a164a8b261b260b2b7327132409191b0b690a690b4909460b720321074baa0b997b8738598b385b382b390838053a0b260b2b732b351b251b051325021505310 box21995_6_gram123_run0_eq (box21995_6_gram123_run32_eq)

def box21995_6_gram123 : Tree 12 := .close 41 0x98719741946074ba71ba97b8a187a1947194a164a8b261b260b2b7327132409191b0b690a690b4909460b720321074baa0b997b8738598b385b382b390838053a0b260b2b732b351b251b051325021505310
private theorem box21995_6_gram123_checked : box21995_6_gram123.checkToFrom row21995Orientation.signs (fun _ => false) box21995_6_gram122_left = true :=
  Tree.checkToFrom_close_eq box21995_6_gram123_run (by decide +kernel)

private def box21995_6_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_6_gram122_right.bind (run row21995Orientation.signs 24 0x71baa194a164b732713291b0a6909460b720a0b9738585b39083b253805361b2a0b260b2b351b251b051325021505310))).map Grid.toRows)
private def box21995_6_gram124_run0 : Option (Grid 12) := box21995_6_gram124_run0Rows.map Grid.ofRows
private theorem box21995_6_gram124_run0_eq : (box21995_6_gram122_right.bind (run row21995Orientation.signs 24 0x71baa194a164b732713291b0a6909460b720a0b9738585b39083b253805361b2a0b260b2b351b251b051325021505310)) = box21995_6_gram124_run0 := by decide +kernel

private theorem box21995_6_gram124_run : box21995_6_gram122_right.bind (run row21995Orientation.signs 24 0x71baa194a164b732713291b0a6909460b720a0b9738585b39083b253805361b2a0b260b2b351b251b051325021505310) = box21995_6_gram124_run0 :=
  box21995_6_gram124_run0_eq

def box21995_6_gram124 : Tree 12 := .close 24 0x71baa194a164b732713291b0a6909460b720a0b9738585b39083b253805361b2a0b260b2b351b251b051325021505310
private theorem box21995_6_gram124_checked : box21995_6_gram124.checkToFrom row21995Orientation.signs (fun _ => false) box21995_6_gram122_right = true :=
  Tree.checkToFrom_close_eq box21995_6_gram124_run (by decide +kernel)

def box21995_6_gram122 : Tree 12 := .split 8 0xb690b46060b2b690b253b351b251b051 0 5 (200993862306134) box21995_6_gram123 box21995_6_gram124
private theorem box21995_6_gram122_checked : box21995_6_gram122.checkToFrom row21995Orientation.signs (fun _ => false) box21995_6_gram121_left = true :=
  Tree.checkToFrom_split_eq box21995_6_gram122_run box21995_6_gram122_left_eq box21995_6_gram122_right_eq box21995_6_gram123_checked box21995_6_gram124_checked

private def box21995_6_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_6_gram121_right.bind (run row21995Orientation.signs 32 0x9741946074ba71949781b7514031b4604375719440919781547143519460712074ba7194709460b254b140919781b690b460946074ba719460b274914091b690b460946074ba97b860b2b73291b0b690b460b72098b3b253b351b251b051))).map Grid.toRows)
private def box21995_6_gram125_run0 : Option (Grid 12) := box21995_6_gram125_run0Rows.map Grid.ofRows
private theorem box21995_6_gram125_run0_eq : (box21995_6_gram121_right.bind (run row21995Orientation.signs 32 0x9741946074ba71949781b7514031b4604375719440919781547143519460712074ba7194709460b254b140919781b690b460946074ba719460b274914091b690b460946074ba97b860b2b73291b0b690b460b72098b3b253b351b251b051)) = box21995_6_gram125_run0 := by decide +kernel

private def box21995_6_gram125_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_6_gram125_run0.bind (run row21995Orientation.signs 15 0x9741946074ba71949781b7514031b4604375719440919781547143519460))).map Grid.toRows)
private def box21995_6_gram125_run32 : Option (Grid 12) := box21995_6_gram125_run32Rows.map Grid.ofRows
private theorem box21995_6_gram125_run32_eq : (box21995_6_gram125_run0.bind (run row21995Orientation.signs 15 0x9741946074ba71949781b7514031b4604375719440919781547143519460)) = box21995_6_gram125_run32 := by decide +kernel

private theorem box21995_6_gram125_run : box21995_6_gram121_right.bind (run row21995Orientation.signs 47 0x9741946074ba71949781b7514031b4604375719440919781547143519460712074ba7194709460b254b140919781b690b460946074ba719460b274914091b690b460946074ba97b860b2b73291b0b690b460b72098b3b253b351b251b051) = box21995_6_gram125_run32 :=
  run_from_eq row21995Orientation.signs 32 15 0x9741946074ba71949781b7514031b4604375719440919781547143519460712074ba7194709460b254b140919781b690b460946074ba719460b274914091b690b460946074ba97b860b2b73291b0b690b460b72098b3b253b351b251b051 box21995_6_gram125_run0_eq (box21995_6_gram125_run32_eq)

def box21995_6_gram125 : Tree 12 := .close 47 0x9741946074ba71949781b7514031b4604375719440919781547143519460712074ba7194709460b254b140919781b690b460946074ba719460b274914091b690b460946074ba97b860b2b73291b0b690b460b72098b3b253b351b251b051
private theorem box21995_6_gram125_checked : box21995_6_gram125.checkToFrom row21995Orientation.signs (fun _ => false) box21995_6_gram121_right = true :=
  Tree.checkToFrom_close_eq box21995_6_gram125_run (by decide +kernel)

def box21995_6_gram121 : Tree 12 := .split 14 0x7120715321537032b69032107385908321538053b051325021505310 1 11 (119041203361543) box21995_6_gram122 box21995_6_gram125
private theorem box21995_6_gram121_checked : box21995_6_gram121.checkToFrom row21995Orientation.signs (fun _ => false) box21995_6_gram113_right = true :=
  Tree.checkToFrom_split_eq box21995_6_gram121_run box21995_6_gram121_left_eq box21995_6_gram121_right_eq box21995_6_gram122_checked box21995_6_gram125_checked

def box21995_6_gram113 : Tree 12 := .split 2 0x98b3b351 0 5 (195613790125226) box21995_6_gram114 box21995_6_gram121
private theorem box21995_6_gram113_checked : box21995_6_gram113.checkToFrom row21995Orientation.signs (fun _ => false) box21995_6_gram112_left = true :=
  Tree.checkToFrom_split_eq box21995_6_gram113_run box21995_6_gram113_left_eq box21995_6_gram113_right_eq box21995_6_gram114_checked box21995_6_gram121_checked

private def box21995_6_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_6_gram112_right.bind (run row21995Orientation.signs 1 0x98b1))).map Grid.toRows)
private def box21995_6_gram126_run0 : Option (Grid 12) := box21995_6_gram126_run0Rows.map Grid.ofRows
private theorem box21995_6_gram126_run0_eq : (box21995_6_gram112_right.bind (run row21995Orientation.signs 1 0x98b1)) = box21995_6_gram126_run0 := by decide +kernel

private theorem box21995_6_gram126_run : box21995_6_gram112_right.bind (run row21995Orientation.signs 1 0x98b1) = box21995_6_gram126_run0 :=
  box21995_6_gram126_run0_eq

private def box21995_6_gram126_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_6_gram126_run0 0 0 0 5 (195613790125226) false).map Grid.toRows)
private def box21995_6_gram126_left : Option (Grid 12) := box21995_6_gram126_leftRows.map Grid.ofRows
private theorem box21995_6_gram126_left_eq : splitChild? row21995Orientation.signs box21995_6_gram126_run0 0 0 0 5 (195613790125226) false = box21995_6_gram126_left := by decide +kernel

private def box21995_6_gram126_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_6_gram126_run0 0 0 0 5 (195613790125226) true).map Grid.toRows)
private def box21995_6_gram126_right : Option (Grid 12) := box21995_6_gram126_rightRows.map Grid.ofRows
private theorem box21995_6_gram126_right_eq : splitChild? row21995Orientation.signs box21995_6_gram126_run0 0 0 0 5 (195613790125226) true = box21995_6_gram126_right := by decide +kernel

private def box21995_6_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_6_gram126_left.bind (run row21995Orientation.signs 32 0xb421b4a0a097a08742969283947182717051974174ba9781b75171949781b460946074ba719460b29781b690b460946074ba719460b27491b690b460946074ba97b8715360b2b73291b0b690b490b72071203210738598b3b25370537032b351b051325021505310))).map Grid.toRows)
private def box21995_6_gram127_run0 : Option (Grid 12) := box21995_6_gram127_run0Rows.map Grid.ofRows
private theorem box21995_6_gram127_run0_eq : (box21995_6_gram126_left.bind (run row21995Orientation.signs 32 0xb421b4a0a097a08742969283947182717051974174ba9781b75171949781b460946074ba719460b29781b690b460946074ba719460b27491b690b460946074ba97b8715360b2b73291b0b690b490b72071203210738598b3b25370537032b351b051325021505310)) = box21995_6_gram127_run0 := by decide +kernel

private def box21995_6_gram127_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_6_gram127_run0.bind (run row21995Orientation.signs 20 0xb421b4a0a097a08742969283947182717051974174ba9781b75171949781b460946074ba719460b2))).map Grid.toRows)
private def box21995_6_gram127_run32 : Option (Grid 12) := box21995_6_gram127_run32Rows.map Grid.ofRows
private theorem box21995_6_gram127_run32_eq : (box21995_6_gram127_run0.bind (run row21995Orientation.signs 20 0xb421b4a0a097a08742969283947182717051974174ba9781b75171949781b460946074ba719460b2)) = box21995_6_gram127_run32 := by decide +kernel

private theorem box21995_6_gram127_run : box21995_6_gram126_left.bind (run row21995Orientation.signs 52 0xb421b4a0a097a08742969283947182717051974174ba9781b75171949781b460946074ba719460b29781b690b460946074ba719460b27491b690b460946074ba97b8715360b2b73291b0b690b490b72071203210738598b3b25370537032b351b051325021505310) = box21995_6_gram127_run32 :=
  run_from_eq row21995Orientation.signs 32 20 0xb421b4a0a097a08742969283947182717051974174ba9781b75171949781b460946074ba719460b29781b690b460946074ba719460b27491b690b460946074ba97b8715360b2b73291b0b690b490b72071203210738598b3b25370537032b351b051325021505310 box21995_6_gram127_run0_eq (box21995_6_gram127_run32_eq)

def box21995_6_gram127 : Tree 12 := .close 52 0xb421b4a0a097a08742969283947182717051974174ba9781b75171949781b460946074ba719460b29781b690b460946074ba719460b27491b690b460946074ba97b8715360b2b73291b0b690b490b72071203210738598b3b25370537032b351b051325021505310
private theorem box21995_6_gram127_checked : box21995_6_gram127.checkToFrom row21995Orientation.signs (fun _ => false) box21995_6_gram126_left = true :=
  Tree.checkToFrom_close_eq box21995_6_gram127_run (by decide +kernel)

private def box21995_6_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_6_gram126_right.bind (run row21995Orientation.signs 32 0x9781987197419470946074ba97a471947094975460b27491409197815471b751b690b4609460712074ba71947094b253215360b240919781b690b46094607120321074ba7194b253215360b2b73254b174914091b690b46094607120321074ba97b8b25371532153705360b2b732b25191b0b690b4909460b72095103210738598b39083b2532153805370537032b351b251b051325021505310))).map Grid.toRows)
private def box21995_6_gram128_run0 : Option (Grid 12) := box21995_6_gram128_run0Rows.map Grid.ofRows
private theorem box21995_6_gram128_run0_eq : (box21995_6_gram126_right.bind (run row21995Orientation.signs 32 0x9781987197419470946074ba97a471947094975460b27491409197815471b751b690b4609460712074ba71947094b253215360b240919781b690b46094607120321074ba7194b253215360b2b73254b174914091b690b46094607120321074ba97b8b25371532153705360b2b732b25191b0b690b4909460b72095103210738598b39083b2532153805370537032b351b251b051325021505310)) = box21995_6_gram128_run0 := by decide +kernel

private def box21995_6_gram128_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_6_gram128_run0.bind (run row21995Orientation.signs 32 0x9781987197419470946074ba97a471947094975460b27491409197815471b751b690b4609460712074ba71947094b253215360b240919781b690b46094607120321074ba7194b253215360b2b73254b174914091b690b4609460))).map Grid.toRows)
private def box21995_6_gram128_run32 : Option (Grid 12) := box21995_6_gram128_run32Rows.map Grid.ofRows
private theorem box21995_6_gram128_run32_eq : (box21995_6_gram128_run0.bind (run row21995Orientation.signs 32 0x9781987197419470946074ba97a471947094975460b27491409197815471b751b690b4609460712074ba71947094b253215360b240919781b690b46094607120321074ba7194b253215360b2b73254b174914091b690b4609460)) = box21995_6_gram128_run32 := by decide +kernel

private def box21995_6_gram128_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_6_gram128_run32.bind (run row21995Orientation.signs 13 0x9781987197419470946074ba97a471947094975460b274914091))).map Grid.toRows)
private def box21995_6_gram128_run64 : Option (Grid 12) := box21995_6_gram128_run64Rows.map Grid.ofRows
private theorem box21995_6_gram128_run64_eq : (box21995_6_gram128_run32.bind (run row21995Orientation.signs 13 0x9781987197419470946074ba97a471947094975460b274914091)) = box21995_6_gram128_run64 := by decide +kernel

private theorem box21995_6_gram128_run : box21995_6_gram126_right.bind (run row21995Orientation.signs 77 0x9781987197419470946074ba97a471947094975460b27491409197815471b751b690b4609460712074ba71947094b253215360b240919781b690b46094607120321074ba7194b253215360b2b73254b174914091b690b46094607120321074ba97b8b25371532153705360b2b732b25191b0b690b4909460b72095103210738598b39083b2532153805370537032b351b251b051325021505310) = box21995_6_gram128_run64 :=
  run_from_eq row21995Orientation.signs 32 45 0x9781987197419470946074ba97a471947094975460b27491409197815471b751b690b4609460712074ba71947094b253215360b240919781b690b46094607120321074ba7194b253215360b2b73254b174914091b690b46094607120321074ba97b8b25371532153705360b2b732b25191b0b690b4909460b72095103210738598b39083b2532153805370537032b351b251b051325021505310 box21995_6_gram128_run0_eq (run_from_eq row21995Orientation.signs 32 13 0x9781987197419470946074ba97a471947094975460b27491409197815471b751b690b4609460712074ba71947094b253215360b240919781b690b46094607120321074ba7194b253215360b2b73254b174914091b690b4609460 box21995_6_gram128_run32_eq (box21995_6_gram128_run64_eq))

def box21995_6_gram128 : Tree 12 := .close 77 0x9781987197419470946074ba97a471947094975460b27491409197815471b751b690b4609460712074ba71947094b253215360b240919781b690b46094607120321074ba7194b253215360b2b73254b174914091b690b46094607120321074ba97b8b25371532153705360b2b732b25191b0b690b4909460b72095103210738598b39083b2532153805370537032b351b251b051325021505310
private theorem box21995_6_gram128_checked : box21995_6_gram128.checkToFrom row21995Orientation.signs (fun _ => false) box21995_6_gram126_right = true :=
  Tree.checkToFrom_close_eq box21995_6_gram128_run (by decide +kernel)

def box21995_6_gram126 : Tree 12 := .split 1 0x98b1 0 5 (195613790125226) box21995_6_gram127 box21995_6_gram128
private theorem box21995_6_gram126_checked : box21995_6_gram126.checkToFrom row21995Orientation.signs (fun _ => false) box21995_6_gram112_right = true :=
  Tree.checkToFrom_split_eq box21995_6_gram126_run box21995_6_gram126_left_eq box21995_6_gram126_right_eq box21995_6_gram127_checked box21995_6_gram128_checked

def box21995_6_gram112 : Tree 12 := .split 2 0x73855310 1 11 (124863385436576) box21995_6_gram113 box21995_6_gram126
private theorem box21995_6_gram112_checked : box21995_6_gram112.checkToFrom row21995Orientation.signs (fun _ => false) box21995_6_gram104_right = true :=
  Tree.checkToFrom_split_eq box21995_6_gram112_run box21995_6_gram112_left_eq box21995_6_gram112_right_eq box21995_6_gram113_checked box21995_6_gram126_checked

def box21995_6_gram104 : Tree 12 := .split 0 0x0 0 5 (184853645763409) box21995_6_gram105 box21995_6_gram112
theorem box21995_6_gram104_checked : box21995_6_gram104.checkToFrom row21995Orientation.signs (fun _ => false) box21995_6_gram103_left = true :=
  Tree.checkToFrom_split_eq box21995_6_gram104_run box21995_6_gram104_left_eq box21995_6_gram104_right_eq box21995_6_gram105_checked box21995_6_gram112_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
