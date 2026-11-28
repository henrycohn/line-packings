module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box04.Bounds

/-! # Gram checks for row 21995 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box21995_4_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_4_gram0_right.bind (run row21995Orientation.signs 15 0x502121303210215321303210215321303210215321303210215398b13210))).map Grid.toRows)
private def box21995_4_gram64_run0 : Option (Grid 12) := box21995_4_gram64_run0Rows.map Grid.ofRows
private theorem box21995_4_gram64_run0_eq : (box21995_4_gram0_right.bind (run row21995Orientation.signs 15 0x502121303210215321303210215321303210215321303210215398b13210)) = box21995_4_gram64_run0 := by decide +kernel

private theorem box21995_4_gram64_run : box21995_4_gram0_right.bind (run row21995Orientation.signs 15 0x502121303210215321303210215321303210215321303210215398b13210) = box21995_4_gram64_run0 :=
  box21995_4_gram64_run0_eq

private def box21995_4_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_4_gram64_run0 0 0 1 11 (158702531986860) false).map Grid.toRows)
private def box21995_4_gram64_left : Option (Grid 12) := box21995_4_gram64_leftRows.map Grid.ofRows
private theorem box21995_4_gram64_left_eq : splitChild? row21995Orientation.signs box21995_4_gram64_run0 0 0 1 11 (158702531986860) false = box21995_4_gram64_left := by decide +kernel

private def box21995_4_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_4_gram64_run0 0 0 1 11 (158702531986860) true).map Grid.toRows)
private def box21995_4_gram64_right : Option (Grid 12) := box21995_4_gram64_rightRows.map Grid.ofRows
private theorem box21995_4_gram64_right_eq : splitChild? row21995Orientation.signs box21995_4_gram64_run0 0 0 1 11 (158702531986860) true = box21995_4_gram64_right := by decide +kernel

private theorem box21995_4_gram65_run : box21995_4_gram64_left.bind (run row21995Orientation.signs 0 0x0) = box21995_4_gram64_left :=
  run_from_zero row21995Orientation.signs 0 box21995_4_gram64_left

private def box21995_4_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_4_gram64_left 0 0 0 5 (162541575793228) false).map Grid.toRows)
private def box21995_4_gram65_left : Option (Grid 12) := box21995_4_gram65_leftRows.map Grid.ofRows
private theorem box21995_4_gram65_left_eq : splitChild? row21995Orientation.signs box21995_4_gram64_left 0 0 0 5 (162541575793228) false = box21995_4_gram65_left := by decide +kernel

private def box21995_4_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_4_gram64_left 0 0 0 5 (162541575793228) true).map Grid.toRows)
private def box21995_4_gram65_right : Option (Grid 12) := box21995_4_gram65_rightRows.map Grid.ofRows
private theorem box21995_4_gram65_right_eq : splitChild? row21995Orientation.signs box21995_4_gram64_left 0 0 0 5 (162541575793228) true = box21995_4_gram65_right := by decide +kernel

private def box21995_4_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_4_gram65_left.bind (run row21995Orientation.signs 32 0x5041547074ba7054b75375327032749197815471b3217450215021305320321074ba97b8738571537053b7327532713254b1b251b321502191b0b490b460215021305310321073857532b251b0515021215021305320321073857532502121505310))).map Grid.toRows)
private def box21995_4_gram66_run0 : Option (Grid 12) := box21995_4_gram66_run0Rows.map Grid.ofRows
private theorem box21995_4_gram66_run0_eq : (box21995_4_gram65_left.bind (run row21995Orientation.signs 32 0x5041547074ba7054b75375327032749197815471b3217450215021305320321074ba97b8738571537053b7327532713254b1b251b321502191b0b490b460215021305310321073857532b251b0515021215021305320321073857532502121505310)) = box21995_4_gram66_run0 := by decide +kernel

private def box21995_4_gram66_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_4_gram66_run0.bind (run row21995Orientation.signs 17 0x5041547074ba7054b75375327032749197815471b3217450215021305320321074ba))).map Grid.toRows)
private def box21995_4_gram66_run32 : Option (Grid 12) := box21995_4_gram66_run32Rows.map Grid.ofRows
private theorem box21995_4_gram66_run32_eq : (box21995_4_gram66_run0.bind (run row21995Orientation.signs 17 0x5041547074ba7054b75375327032749197815471b3217450215021305320321074ba)) = box21995_4_gram66_run32 := by decide +kernel

private theorem box21995_4_gram66_run : box21995_4_gram65_left.bind (run row21995Orientation.signs 49 0x5041547074ba7054b75375327032749197815471b3217450215021305320321074ba97b8738571537053b7327532713254b1b251b321502191b0b490b460215021305310321073857532b251b0515021215021305320321073857532502121505310) = box21995_4_gram66_run32 :=
  run_from_eq row21995Orientation.signs 32 17 0x5041547074ba7054b75375327032749197815471b3217450215021305320321074ba97b8738571537053b7327532713254b1b251b321502191b0b490b460215021305310321073857532b251b0515021215021305320321073857532502121505310 box21995_4_gram66_run0_eq (box21995_4_gram66_run32_eq)

def box21995_4_gram66 : Tree 12 := .close 49 0x5041547074ba7054b75375327032749197815471b3217450215021305320321074ba97b8738571537053b7327532713254b1b251b321502191b0b490b460215021305310321073857532b251b0515021215021305320321073857532502121505310
private theorem box21995_4_gram66_checked : box21995_4_gram66.checkToFrom row21995Orientation.signs (fun _ => false) box21995_4_gram65_left = true :=
  Tree.checkToFrom_close_eq box21995_4_gram66_run (by decide +kernel)

private theorem box21995_4_gram67_run : box21995_4_gram65_right.bind (run row21995Orientation.signs 0 0x0) = box21995_4_gram65_right :=
  run_from_zero row21995Orientation.signs 0 box21995_4_gram65_right

private def box21995_4_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_4_gram65_right 0 0 1 11 (135236266643701) false).map Grid.toRows)
private def box21995_4_gram67_left : Option (Grid 12) := box21995_4_gram67_leftRows.map Grid.ofRows
private theorem box21995_4_gram67_left_eq : splitChild? row21995Orientation.signs box21995_4_gram65_right 0 0 1 11 (135236266643701) false = box21995_4_gram67_left := by decide +kernel

private def box21995_4_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_4_gram65_right 0 0 1 11 (135236266643701) true).map Grid.toRows)
private def box21995_4_gram67_right : Option (Grid 12) := box21995_4_gram67_rightRows.map Grid.ofRows
private theorem box21995_4_gram67_right_eq : splitChild? row21995Orientation.signs box21995_4_gram65_right 0 0 1 11 (135236266643701) true = box21995_4_gram67_right := by decide +kernel

private theorem box21995_4_gram68_run : box21995_4_gram67_left.bind (run row21995Orientation.signs 0 0x0) = box21995_4_gram67_left :=
  run_from_zero row21995Orientation.signs 0 box21995_4_gram67_left

private def box21995_4_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_4_gram67_left 0 0 0 5 (184088319233202) false).map Grid.toRows)
private def box21995_4_gram68_left : Option (Grid 12) := box21995_4_gram68_leftRows.map Grid.ofRows
private theorem box21995_4_gram68_left_eq : splitChild? row21995Orientation.signs box21995_4_gram67_left 0 0 0 5 (184088319233202) false = box21995_4_gram68_left := by decide +kernel

private def box21995_4_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_4_gram67_left 0 0 0 5 (184088319233202) true).map Grid.toRows)
private def box21995_4_gram68_right : Option (Grid 12) := box21995_4_gram68_rightRows.map Grid.ofRows
private theorem box21995_4_gram68_right_eq : splitChild? row21995Orientation.signs box21995_4_gram67_left 0 0 0 5 (184088319233202) true = box21995_4_gram68_right := by decide +kernel

private def box21995_4_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_4_gram68_left.bind (run row21995Orientation.signs 23 0x7385753221303210738597832153753273857532b4602130321073857532b690b390213032107385b05121505310))).map Grid.toRows)
private def box21995_4_gram69_run0 : Option (Grid 12) := box21995_4_gram69_run0Rows.map Grid.ofRows
private theorem box21995_4_gram69_run0_eq : (box21995_4_gram68_left.bind (run row21995Orientation.signs 23 0x7385753221303210738597832153753273857532b4602130321073857532b690b390213032107385b05121505310)) = box21995_4_gram69_run0 := by decide +kernel

private theorem box21995_4_gram69_run : box21995_4_gram68_left.bind (run row21995Orientation.signs 23 0x7385753221303210738597832153753273857532b4602130321073857532b690b390213032107385b05121505310) = box21995_4_gram69_run0 :=
  box21995_4_gram69_run0_eq

private def box21995_4_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_4_gram69_run0 0 0 1 11 (123503133972122) false).map Grid.toRows)
private def box21995_4_gram69_left : Option (Grid 12) := box21995_4_gram69_leftRows.map Grid.ofRows
private theorem box21995_4_gram69_left_eq : splitChild? row21995Orientation.signs box21995_4_gram69_run0 0 0 1 11 (123503133972122) false = box21995_4_gram69_left := by decide +kernel

private def box21995_4_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_4_gram69_run0 0 0 1 11 (123503133972122) true).map Grid.toRows)
private def box21995_4_gram69_right : Option (Grid 12) := box21995_4_gram69_rightRows.map Grid.ofRows
private theorem box21995_4_gram69_right_eq : splitChild? row21995Orientation.signs box21995_4_gram69_run0 0 0 1 11 (123503133972122) true = box21995_4_gram69_right := by decide +kernel

private def box21995_4_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_4_gram69_left.bind (run row21995Orientation.signs 9 0xb4607491978191b0b6907153713254b1b051))).map Grid.toRows)
private def box21995_4_gram70_run0 : Option (Grid 12) := box21995_4_gram70_run0Rows.map Grid.ofRows
private theorem box21995_4_gram70_run0_eq : (box21995_4_gram69_left.bind (run row21995Orientation.signs 9 0xb4607491978191b0b6907153713254b1b051)) = box21995_4_gram70_run0 := by decide +kernel

private theorem box21995_4_gram70_run : box21995_4_gram69_left.bind (run row21995Orientation.signs 9 0xb4607491978191b0b6907153713254b1b051) = box21995_4_gram70_run0 :=
  box21995_4_gram70_run0_eq

private def box21995_4_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_4_gram70_run0 0 0 0 5 (173314947513215) false).map Grid.toRows)
private def box21995_4_gram70_left : Option (Grid 12) := box21995_4_gram70_leftRows.map Grid.ofRows
private theorem box21995_4_gram70_left_eq : splitChild? row21995Orientation.signs box21995_4_gram70_run0 0 0 0 5 (173314947513215) false = box21995_4_gram70_left := by decide +kernel

private def box21995_4_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_4_gram70_run0 0 0 0 5 (173314947513215) true).map Grid.toRows)
private def box21995_4_gram70_right : Option (Grid 12) := box21995_4_gram70_rightRows.map Grid.ofRows
private theorem box21995_4_gram70_right_eq : splitChild? row21995Orientation.signs box21995_4_gram70_run0 0 0 0 5 (173314947513215) true = box21995_4_gram70_right := by decide +kernel

private def box21995_4_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_4_gram70_left.bind (run row21995Orientation.signs 32 0x8174715454737453847243727532713242b1b491849194715471b251974191b0213071208410321074ba97b8738582538153715380537053b7327532b351b251b051325021505310))).map Grid.toRows)
private def box21995_4_gram71_run0 : Option (Grid 12) := box21995_4_gram71_run0Rows.map Grid.ofRows
private theorem box21995_4_gram71_run0_eq : (box21995_4_gram70_left.bind (run row21995Orientation.signs 32 0x8174715454737453847243727532713242b1b491849194715471b251974191b0213071208410321074ba97b8738582538153715380537053b7327532b351b251b051325021505310)) = box21995_4_gram71_run0 := by decide +kernel

private def box21995_4_gram71_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_4_gram71_run0.bind (run row21995Orientation.signs 4 0x8174715454737453))).map Grid.toRows)
private def box21995_4_gram71_run32 : Option (Grid 12) := box21995_4_gram71_run32Rows.map Grid.ofRows
private theorem box21995_4_gram71_run32_eq : (box21995_4_gram71_run0.bind (run row21995Orientation.signs 4 0x8174715454737453)) = box21995_4_gram71_run32 := by decide +kernel

private theorem box21995_4_gram71_run : box21995_4_gram70_left.bind (run row21995Orientation.signs 36 0x8174715454737453847243727532713242b1b491849194715471b251974191b0213071208410321074ba97b8738582538153715380537053b7327532b351b251b051325021505310) = box21995_4_gram71_run32 :=
  run_from_eq row21995Orientation.signs 32 4 0x8174715454737453847243727532713242b1b491849194715471b251974191b0213071208410321074ba97b8738582538153715380537053b7327532b351b251b051325021505310 box21995_4_gram71_run0_eq (box21995_4_gram71_run32_eq)

def box21995_4_gram71 : Tree 12 := .close 36 0x8174715454737453847243727532713242b1b491849194715471b251974191b0213071208410321074ba97b8738582538153715380537053b7327532b351b251b051325021505310
private theorem box21995_4_gram71_checked : box21995_4_gram71.checkToFrom row21995Orientation.signs (fun _ => false) box21995_4_gram70_left = true :=
  Tree.checkToFrom_close_eq box21995_4_gram71_run (by decide +kernel)

private def box21995_4_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_4_gram70_right.bind (run row21995Orientation.signs 28 0x974174ba97b8b7a471947453437275327132749197815471b741b460321074ba73857153b7327532713242b1b351b251b051325021505310))).map Grid.toRows)
private def box21995_4_gram72_run0 : Option (Grid 12) := box21995_4_gram72_run0Rows.map Grid.ofRows
private theorem box21995_4_gram72_run0_eq : (box21995_4_gram70_right.bind (run row21995Orientation.signs 28 0x974174ba97b8b7a471947453437275327132749197815471b741b460321074ba73857153b7327532713242b1b351b251b051325021505310)) = box21995_4_gram72_run0 := by decide +kernel

private theorem box21995_4_gram72_run : box21995_4_gram70_right.bind (run row21995Orientation.signs 28 0x974174ba97b8b7a471947453437275327132749197815471b741b460321074ba73857153b7327532713242b1b351b251b051325021505310) = box21995_4_gram72_run0 :=
  box21995_4_gram72_run0_eq

def box21995_4_gram72 : Tree 12 := .close 28 0x974174ba97b8b7a471947453437275327132749197815471b741b460321074ba73857153b7327532713242b1b351b251b051325021505310
private theorem box21995_4_gram72_checked : box21995_4_gram72.checkToFrom row21995Orientation.signs (fun _ => false) box21995_4_gram70_right = true :=
  Tree.checkToFrom_close_eq box21995_4_gram72_run (by decide +kernel)

def box21995_4_gram70 : Tree 12 := .split 9 0xb4607491978191b0b6907153713254b1b051 0 5 (173314947513215) box21995_4_gram71 box21995_4_gram72
private theorem box21995_4_gram70_checked : box21995_4_gram70.checkToFrom row21995Orientation.signs (fun _ => false) box21995_4_gram69_left = true :=
  Tree.checkToFrom_split_eq box21995_4_gram70_run box21995_4_gram70_left_eq box21995_4_gram70_right_eq box21995_4_gram71_checked box21995_4_gram72_checked

private def box21995_4_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_4_gram69_right.bind (run row21995Orientation.signs 32 0xb1a7a1b5b7a4a1947194a5749174749197819481b751984174ba84757194845384b2978154714371b7514231b46074ba43757194b7327532713254b17491978191b0b690b460b31074ba7385b753b25371537532713298b1b351b251b0513210))).map Grid.toRows)
private def box21995_4_gram73_run0 : Option (Grid 12) := box21995_4_gram73_run0Rows.map Grid.ofRows
private theorem box21995_4_gram73_run0_eq : (box21995_4_gram69_right.bind (run row21995Orientation.signs 32 0xb1a7a1b5b7a4a1947194a5749174749197819481b751984174ba84757194845384b2978154714371b7514231b46074ba43757194b7327532713254b17491978191b0b690b460b31074ba7385b753b25371537532713298b1b351b251b0513210)) = box21995_4_gram73_run0 := by decide +kernel

private def box21995_4_gram73_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_4_gram73_run0.bind (run row21995Orientation.signs 16 0xb1a7a1b5b7a4a1947194a5749174749197819481b751984174ba847571948453))).map Grid.toRows)
private def box21995_4_gram73_run32 : Option (Grid 12) := box21995_4_gram73_run32Rows.map Grid.ofRows
private theorem box21995_4_gram73_run32_eq : (box21995_4_gram73_run0.bind (run row21995Orientation.signs 16 0xb1a7a1b5b7a4a1947194a5749174749197819481b751984174ba847571948453)) = box21995_4_gram73_run32 := by decide +kernel

private theorem box21995_4_gram73_run : box21995_4_gram69_right.bind (run row21995Orientation.signs 48 0xb1a7a1b5b7a4a1947194a5749174749197819481b751984174ba84757194845384b2978154714371b7514231b46074ba43757194b7327532713254b17491978191b0b690b460b31074ba7385b753b25371537532713298b1b351b251b0513210) = box21995_4_gram73_run32 :=
  run_from_eq row21995Orientation.signs 32 16 0xb1a7a1b5b7a4a1947194a5749174749197819481b751984174ba84757194845384b2978154714371b7514231b46074ba43757194b7327532713254b17491978191b0b690b460b31074ba7385b753b25371537532713298b1b351b251b0513210 box21995_4_gram73_run0_eq (box21995_4_gram73_run32_eq)

def box21995_4_gram73 : Tree 12 := .close 48 0xb1a7a1b5b7a4a1947194a5749174749197819481b751984174ba84757194845384b2978154714371b7514231b46074ba43757194b7327532713254b17491978191b0b690b460b31074ba7385b753b25371537532713298b1b351b251b0513210
private theorem box21995_4_gram73_checked : box21995_4_gram73.checkToFrom row21995Orientation.signs (fun _ => false) box21995_4_gram69_right = true :=
  Tree.checkToFrom_close_eq box21995_4_gram73_run (by decide +kernel)

def box21995_4_gram69 : Tree 12 := .split 23 0x7385753221303210738597832153753273857532b4602130321073857532b690b390213032107385b05121505310 1 11 (123503133972122) box21995_4_gram70 box21995_4_gram73
private theorem box21995_4_gram69_checked : box21995_4_gram69.checkToFrom row21995Orientation.signs (fun _ => false) box21995_4_gram68_left = true :=
  Tree.checkToFrom_split_eq box21995_4_gram69_run box21995_4_gram69_left_eq box21995_4_gram69_right_eq box21995_4_gram70_checked box21995_4_gram73_checked

private def box21995_4_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_4_gram68_right.bind (run row21995Orientation.signs 2 0x73855310))).map Grid.toRows)
private def box21995_4_gram74_run0 : Option (Grid 12) := box21995_4_gram74_run0Rows.map Grid.ofRows
private theorem box21995_4_gram74_run0_eq : (box21995_4_gram68_right.bind (run row21995Orientation.signs 2 0x73855310)) = box21995_4_gram74_run0 := by decide +kernel

private theorem box21995_4_gram74_run : box21995_4_gram68_right.bind (run row21995Orientation.signs 2 0x73855310) = box21995_4_gram74_run0 :=
  box21995_4_gram74_run0_eq

private def box21995_4_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_4_gram74_run0 0 0 1 11 (123503133972122) false).map Grid.toRows)
private def box21995_4_gram74_left : Option (Grid 12) := box21995_4_gram74_leftRows.map Grid.ofRows
private theorem box21995_4_gram74_left_eq : splitChild? row21995Orientation.signs box21995_4_gram74_run0 0 0 1 11 (123503133972122) false = box21995_4_gram74_left := by decide +kernel

private def box21995_4_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_4_gram74_run0 0 0 1 11 (123503133972122) true).map Grid.toRows)
private def box21995_4_gram74_right : Option (Grid 12) := box21995_4_gram74_rightRows.map Grid.ofRows
private theorem box21995_4_gram74_right_eq : splitChild? row21995Orientation.signs box21995_4_gram74_run0 0 0 1 11 (123503133972122) true = box21995_4_gram74_right := by decide +kernel

private theorem box21995_4_gram75_run : box21995_4_gram74_left.bind (run row21995Orientation.signs 0 0x0) = box21995_4_gram74_left :=
  run_from_zero row21995Orientation.signs 0 box21995_4_gram74_left

private def box21995_4_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_4_gram74_left 0 0 0 5 (194861690953189) false).map Grid.toRows)
private def box21995_4_gram75_left : Option (Grid 12) := box21995_4_gram75_leftRows.map Grid.ofRows
private theorem box21995_4_gram75_left_eq : splitChild? row21995Orientation.signs box21995_4_gram74_left 0 0 0 5 (194861690953189) false = box21995_4_gram75_left := by decide +kernel

private def box21995_4_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_4_gram74_left 0 0 0 5 (194861690953189) true).map Grid.toRows)
private def box21995_4_gram75_right : Option (Grid 12) := box21995_4_gram75_rightRows.map Grid.ofRows
private theorem box21995_4_gram75_right_eq : splitChild? row21995Orientation.signs box21995_4_gram74_left 0 0 0 5 (194861690953189) true = box21995_4_gram75_right := by decide +kernel

private def box21995_4_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_4_gram75_left.bind (run row21995Orientation.signs 32 0xb175b7a4719475848491749197819871b471947184715471b451974174bab7a4719471327491978194815471b4519841b741543173858475437571948453745384b275327132b4515431423174ba73854375b73275329781543174ba97b873854375b7327532713274ba73857153b732753254b1b4607385753291b0b6903210738598b3b2538253b351b251b051325021505310))).map Grid.toRows)
private def box21995_4_gram76_run0 : Option (Grid 12) := box21995_4_gram76_run0Rows.map Grid.ofRows
private theorem box21995_4_gram76_run0_eq : (box21995_4_gram75_left.bind (run row21995Orientation.signs 32 0xb175b7a4719475848491749197819871b471947184715471b451974174bab7a4719471327491978194815471b4519841b741543173858475437571948453745384b275327132b4515431423174ba73854375b73275329781543174ba97b873854375b7327532713274ba73857153b732753254b1b4607385753291b0b6903210738598b3b2538253b351b251b051325021505310)) = box21995_4_gram76_run0 := by decide +kernel

private def box21995_4_gram76_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_4_gram76_run0.bind (run row21995Orientation.signs 32 0xb175b7a4719475848491749197819871b471947184715471b451974174bab7a4719471327491978194815471b4519841b741543173858475437571948453745384b275327132b4515431423174ba73854375b732))).map Grid.toRows)
private def box21995_4_gram76_run32 : Option (Grid 12) := box21995_4_gram76_run32Rows.map Grid.ofRows
private theorem box21995_4_gram76_run32_eq : (box21995_4_gram76_run0.bind (run row21995Orientation.signs 32 0xb175b7a4719475848491749197819871b471947184715471b451974174bab7a4719471327491978194815471b4519841b741543173858475437571948453745384b275327132b4515431423174ba73854375b732)) = box21995_4_gram76_run32 := by decide +kernel

private def box21995_4_gram76_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_4_gram76_run32.bind (run row21995Orientation.signs 10 0xb175b7a4719475848491749197819871b4719471))).map Grid.toRows)
private def box21995_4_gram76_run64 : Option (Grid 12) := box21995_4_gram76_run64Rows.map Grid.ofRows
private theorem box21995_4_gram76_run64_eq : (box21995_4_gram76_run32.bind (run row21995Orientation.signs 10 0xb175b7a4719475848491749197819871b4719471)) = box21995_4_gram76_run64 := by decide +kernel

private theorem box21995_4_gram76_run : box21995_4_gram75_left.bind (run row21995Orientation.signs 74 0xb175b7a4719475848491749197819871b471947184715471b451974174bab7a4719471327491978194815471b4519841b741543173858475437571948453745384b275327132b4515431423174ba73854375b73275329781543174ba97b873854375b7327532713274ba73857153b732753254b1b4607385753291b0b6903210738598b3b2538253b351b251b051325021505310) = box21995_4_gram76_run64 :=
  run_from_eq row21995Orientation.signs 32 42 0xb175b7a4719475848491749197819871b471947184715471b451974174bab7a4719471327491978194815471b4519841b741543173858475437571948453745384b275327132b4515431423174ba73854375b73275329781543174ba97b873854375b7327532713274ba73857153b732753254b1b4607385753291b0b6903210738598b3b2538253b351b251b051325021505310 box21995_4_gram76_run0_eq (run_from_eq row21995Orientation.signs 32 10 0xb175b7a4719475848491749197819871b471947184715471b451974174bab7a4719471327491978194815471b4519841b741543173858475437571948453745384b275327132b4515431423174ba73854375b732 box21995_4_gram76_run32_eq (box21995_4_gram76_run64_eq))

def box21995_4_gram76 : Tree 12 := .close 74 0xb175b7a4719475848491749197819871b471947184715471b451974174bab7a4719471327491978194815471b4519841b741543173858475437571948453745384b275327132b4515431423174ba73854375b73275329781543174ba97b873854375b7327532713274ba73857153b732753254b1b4607385753291b0b6903210738598b3b2538253b351b251b051325021505310
private theorem box21995_4_gram76_checked : box21995_4_gram76.checkToFrom row21995Orientation.signs (fun _ => false) box21995_4_gram75_left = true :=
  Tree.checkToFrom_close_eq box21995_4_gram76_run (by decide +kernel)

private def box21995_4_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_4_gram75_right.bind (run row21995Orientation.signs 21 0x7132b7203210b251b46071532153b6909460321073859083b25321538053b351b251b051325021505310))).map Grid.toRows)
private def box21995_4_gram77_run0 : Option (Grid 12) := box21995_4_gram77_run0Rows.map Grid.ofRows
private theorem box21995_4_gram77_run0_eq : (box21995_4_gram75_right.bind (run row21995Orientation.signs 21 0x7132b7203210b251b46071532153b6909460321073859083b25321538053b351b251b051325021505310)) = box21995_4_gram77_run0 := by decide +kernel

private theorem box21995_4_gram77_run : box21995_4_gram75_right.bind (run row21995Orientation.signs 21 0x7132b7203210b251b46071532153b6909460321073859083b25321538053b351b251b051325021505310) = box21995_4_gram77_run0 :=
  box21995_4_gram77_run0_eq

private def box21995_4_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_4_gram77_run0 0 0 1 11 (117636567636332) false).map Grid.toRows)
private def box21995_4_gram77_left : Option (Grid 12) := box21995_4_gram77_leftRows.map Grid.ofRows
private theorem box21995_4_gram77_left_eq : splitChild? row21995Orientation.signs box21995_4_gram77_run0 0 0 1 11 (117636567636332) false = box21995_4_gram77_left := by decide +kernel

private def box21995_4_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_4_gram77_run0 0 0 1 11 (117636567636332) true).map Grid.toRows)
private def box21995_4_gram77_right : Option (Grid 12) := box21995_4_gram77_rightRows.map Grid.ofRows
private theorem box21995_4_gram77_right_eq : splitChild? row21995Orientation.signs box21995_4_gram77_run0 0 0 1 11 (117636567636332) true = box21995_4_gram77_right := by decide +kernel

private def box21995_4_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_4_gram77_left.bind (run row21995Orientation.signs 32 0x74b0b790b460b740974074ba97b8b4a7b7a47054745354b15471b451b741543140317321b460946074ba43757194b451435154314031b690b460946074ba4375745360b254b143515431b690b46074ba97b8437560b2b73254b191b0b690b460b72074ba98b3b253b732b351b251b051))).map Grid.toRows)
private def box21995_4_gram78_run0 : Option (Grid 12) := box21995_4_gram78_run0Rows.map Grid.ofRows
private theorem box21995_4_gram78_run0_eq : (box21995_4_gram77_left.bind (run row21995Orientation.signs 32 0x74b0b790b460b740974074ba97b8b4a7b7a47054745354b15471b451b741543140317321b460946074ba43757194b451435154314031b690b460946074ba4375745360b254b143515431b690b46074ba97b8437560b2b73254b191b0b690b460b72074ba98b3b253b732b351b251b051)) = box21995_4_gram78_run0 := by decide +kernel

private def box21995_4_gram78_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_4_gram78_run0.bind (run row21995Orientation.signs 24 0x74b0b790b460b740974074ba97b8b4a7b7a47054745354b15471b451b741543140317321b460946074ba43757194b451))).map Grid.toRows)
private def box21995_4_gram78_run32 : Option (Grid 12) := box21995_4_gram78_run32Rows.map Grid.ofRows
private theorem box21995_4_gram78_run32_eq : (box21995_4_gram78_run0.bind (run row21995Orientation.signs 24 0x74b0b790b460b740974074ba97b8b4a7b7a47054745354b15471b451b741543140317321b460946074ba43757194b451)) = box21995_4_gram78_run32 := by decide +kernel

private theorem box21995_4_gram78_run : box21995_4_gram77_left.bind (run row21995Orientation.signs 56 0x74b0b790b460b740974074ba97b8b4a7b7a47054745354b15471b451b741543140317321b460946074ba43757194b451435154314031b690b460946074ba4375745360b254b143515431b690b46074ba97b8437560b2b73254b191b0b690b460b72074ba98b3b253b732b351b251b051) = box21995_4_gram78_run32 :=
  run_from_eq row21995Orientation.signs 32 24 0x74b0b790b460b740974074ba97b8b4a7b7a47054745354b15471b451b741543140317321b460946074ba43757194b451435154314031b690b460946074ba4375745360b254b143515431b690b46074ba97b8437560b2b73254b191b0b690b460b72074ba98b3b253b732b351b251b051 box21995_4_gram78_run0_eq (box21995_4_gram78_run32_eq)

def box21995_4_gram78 : Tree 12 := .close 56 0x74b0b790b460b740974074ba97b8b4a7b7a47054745354b15471b451b741543140317321b460946074ba43757194b451435154314031b690b460946074ba4375745360b254b143515431b690b46074ba97b8437560b2b73254b191b0b690b460b72074ba98b3b253b732b351b251b051
private theorem box21995_4_gram78_checked : box21995_4_gram78.checkToFrom row21995Orientation.signs (fun _ => false) box21995_4_gram77_left = true :=
  Tree.checkToFrom_close_eq box21995_4_gram78_run (by decide +kernel)

private def box21995_4_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_4_gram77_right.bind (run row21995Orientation.signs 28 0x974074ba97b8b7a497547054749197815471b741b460946074ba719460b2b73254b1749191b0b690951074ba97b898b3b753b253b351b051))).map Grid.toRows)
private def box21995_4_gram79_run0 : Option (Grid 12) := box21995_4_gram79_run0Rows.map Grid.ofRows
private theorem box21995_4_gram79_run0_eq : (box21995_4_gram77_right.bind (run row21995Orientation.signs 28 0x974074ba97b8b7a497547054749197815471b741b460946074ba719460b2b73254b1749191b0b690951074ba97b898b3b753b253b351b051)) = box21995_4_gram79_run0 := by decide +kernel

private theorem box21995_4_gram79_run : box21995_4_gram77_right.bind (run row21995Orientation.signs 28 0x974074ba97b8b7a497547054749197815471b741b460946074ba719460b2b73254b1749191b0b690951074ba97b898b3b753b253b351b051) = box21995_4_gram79_run0 :=
  box21995_4_gram79_run0_eq

def box21995_4_gram79 : Tree 12 := .close 28 0x974074ba97b8b7a497547054749197815471b741b460946074ba719460b2b73254b1749191b0b690951074ba97b898b3b753b253b351b051
private theorem box21995_4_gram79_checked : box21995_4_gram79.checkToFrom row21995Orientation.signs (fun _ => false) box21995_4_gram77_right = true :=
  Tree.checkToFrom_close_eq box21995_4_gram79_run (by decide +kernel)

def box21995_4_gram77 : Tree 12 := .split 21 0x7132b7203210b251b46071532153b6909460321073859083b25321538053b351b251b051325021505310 1 11 (117636567636332) box21995_4_gram78 box21995_4_gram79
private theorem box21995_4_gram77_checked : box21995_4_gram77.checkToFrom row21995Orientation.signs (fun _ => false) box21995_4_gram75_right = true :=
  Tree.checkToFrom_split_eq box21995_4_gram77_run box21995_4_gram77_left_eq box21995_4_gram77_right_eq box21995_4_gram78_checked box21995_4_gram79_checked

def box21995_4_gram75 : Tree 12 := .split 0 0x0 0 5 (194861690953189) box21995_4_gram76 box21995_4_gram77
private theorem box21995_4_gram75_checked : box21995_4_gram75.checkToFrom row21995Orientation.signs (fun _ => false) box21995_4_gram74_left = true :=
  Tree.checkToFrom_split_eq box21995_4_gram75_run box21995_4_gram75_left_eq box21995_4_gram75_right_eq box21995_4_gram76_checked box21995_4_gram77_checked

private def box21995_4_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_4_gram74_right.bind (run row21995Orientation.signs 3 0xb460b690b051))).map Grid.toRows)
private def box21995_4_gram80_run0 : Option (Grid 12) := box21995_4_gram80_run0Rows.map Grid.ofRows
private theorem box21995_4_gram80_run0_eq : (box21995_4_gram74_right.bind (run row21995Orientation.signs 3 0xb460b690b051)) = box21995_4_gram80_run0 := by decide +kernel

private theorem box21995_4_gram80_run : box21995_4_gram74_right.bind (run row21995Orientation.signs 3 0xb460b690b051) = box21995_4_gram80_run0 :=
  box21995_4_gram80_run0_eq

private def box21995_4_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_4_gram80_run0 0 0 0 5 (194861690953189) false).map Grid.toRows)
private def box21995_4_gram80_left : Option (Grid 12) := box21995_4_gram80_leftRows.map Grid.ofRows
private theorem box21995_4_gram80_left_eq : splitChild? row21995Orientation.signs box21995_4_gram80_run0 0 0 0 5 (194861690953189) false = box21995_4_gram80_left := by decide +kernel

private def box21995_4_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_4_gram80_run0 0 0 0 5 (194861690953189) true).map Grid.toRows)
private def box21995_4_gram80_right : Option (Grid 12) := box21995_4_gram80_rightRows.map Grid.ofRows
private theorem box21995_4_gram80_right_eq : splitChild? row21995Orientation.signs box21995_4_gram80_run0 0 0 0 5 (194861690953189) true = box21995_4_gram80_right := by decide +kernel

private def box21995_4_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_4_gram80_left.bind (run row21995Orientation.signs 32 0xa197a194917471327491978194719741946074ba97b87385719460b2b732753271327491978191b0b690b490b720321074ba97b8738598b3b753b253715375327132b351b051325021505310))).map Grid.toRows)
private def box21995_4_gram81_run0 : Option (Grid 12) := box21995_4_gram81_run0Rows.map Grid.ofRows
private theorem box21995_4_gram81_run0_eq : (box21995_4_gram80_left.bind (run row21995Orientation.signs 32 0xa197a194917471327491978194719741946074ba97b87385719460b2b732753271327491978191b0b690b490b720321074ba97b8738598b3b753b253715375327132b351b051325021505310)) = box21995_4_gram81_run0 := by decide +kernel

private def box21995_4_gram81_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_4_gram81_run0.bind (run row21995Orientation.signs 6 0xa197a1949174713274919781))).map Grid.toRows)
private def box21995_4_gram81_run32 : Option (Grid 12) := box21995_4_gram81_run32Rows.map Grid.ofRows
private theorem box21995_4_gram81_run32_eq : (box21995_4_gram81_run0.bind (run row21995Orientation.signs 6 0xa197a1949174713274919781)) = box21995_4_gram81_run32 := by decide +kernel

private theorem box21995_4_gram81_run : box21995_4_gram80_left.bind (run row21995Orientation.signs 38 0xa197a194917471327491978194719741946074ba97b87385719460b2b732753271327491978191b0b690b490b720321074ba97b8738598b3b753b253715375327132b351b051325021505310) = box21995_4_gram81_run32 :=
  run_from_eq row21995Orientation.signs 32 6 0xa197a194917471327491978194719741946074ba97b87385719460b2b732753271327491978191b0b690b490b720321074ba97b8738598b3b753b253715375327132b351b051325021505310 box21995_4_gram81_run0_eq (box21995_4_gram81_run32_eq)

def box21995_4_gram81 : Tree 12 := .close 38 0xa197a194917471327491978194719741946074ba97b87385719460b2b732753271327491978191b0b690b490b720321074ba97b8738598b3b753b253715375327132b351b051325021505310
private theorem box21995_4_gram81_checked : box21995_4_gram81.checkToFrom row21995Orientation.signs (fun _ => false) box21995_4_gram80_left = true :=
  Tree.checkToFrom_close_eq box21995_4_gram81_run (by decide +kernel)

private def box21995_4_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_4_gram80_right.bind (run row21995Orientation.signs 32 0x9140941040baa097a0877094409194719741b460946074ba97b860b2b7327132b25191b0b690b460b7203210738598b39083b2537153215380537032b351b251b051325021505310))).map Grid.toRows)
private def box21995_4_gram82_run0 : Option (Grid 12) := box21995_4_gram82_run0Rows.map Grid.ofRows
private theorem box21995_4_gram82_run0_eq : (box21995_4_gram80_right.bind (run row21995Orientation.signs 32 0x9140941040baa097a0877094409194719741b460946074ba97b860b2b7327132b25191b0b690b460b7203210738598b39083b2537153215380537032b351b251b051325021505310)) = box21995_4_gram82_run0 := by decide +kernel

private def box21995_4_gram82_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_4_gram82_run0.bind (run row21995Orientation.signs 4 0x9140941040baa097))).map Grid.toRows)
private def box21995_4_gram82_run32 : Option (Grid 12) := box21995_4_gram82_run32Rows.map Grid.ofRows
private theorem box21995_4_gram82_run32_eq : (box21995_4_gram82_run0.bind (run row21995Orientation.signs 4 0x9140941040baa097)) = box21995_4_gram82_run32 := by decide +kernel

private theorem box21995_4_gram82_run : box21995_4_gram80_right.bind (run row21995Orientation.signs 36 0x9140941040baa097a0877094409194719741b460946074ba97b860b2b7327132b25191b0b690b460b7203210738598b39083b2537153215380537032b351b251b051325021505310) = box21995_4_gram82_run32 :=
  run_from_eq row21995Orientation.signs 32 4 0x9140941040baa097a0877094409194719741b460946074ba97b860b2b7327132b25191b0b690b460b7203210738598b39083b2537153215380537032b351b251b051325021505310 box21995_4_gram82_run0_eq (box21995_4_gram82_run32_eq)

def box21995_4_gram82 : Tree 12 := .close 36 0x9140941040baa097a0877094409194719741b460946074ba97b860b2b7327132b25191b0b690b460b7203210738598b39083b2537153215380537032b351b251b051325021505310
private theorem box21995_4_gram82_checked : box21995_4_gram82.checkToFrom row21995Orientation.signs (fun _ => false) box21995_4_gram80_right = true :=
  Tree.checkToFrom_close_eq box21995_4_gram82_run (by decide +kernel)

def box21995_4_gram80 : Tree 12 := .split 3 0xb460b690b051 0 5 (194861690953189) box21995_4_gram81 box21995_4_gram82
private theorem box21995_4_gram80_checked : box21995_4_gram80.checkToFrom row21995Orientation.signs (fun _ => false) box21995_4_gram74_right = true :=
  Tree.checkToFrom_split_eq box21995_4_gram80_run box21995_4_gram80_left_eq box21995_4_gram80_right_eq box21995_4_gram81_checked box21995_4_gram82_checked

def box21995_4_gram74 : Tree 12 := .split 2 0x73855310 1 11 (123503133972122) box21995_4_gram75 box21995_4_gram80
private theorem box21995_4_gram74_checked : box21995_4_gram74.checkToFrom row21995Orientation.signs (fun _ => false) box21995_4_gram68_right = true :=
  Tree.checkToFrom_split_eq box21995_4_gram74_run box21995_4_gram74_left_eq box21995_4_gram74_right_eq box21995_4_gram75_checked box21995_4_gram80_checked

def box21995_4_gram68 : Tree 12 := .split 0 0x0 0 5 (184088319233202) box21995_4_gram69 box21995_4_gram74
private theorem box21995_4_gram68_checked : box21995_4_gram68.checkToFrom row21995Orientation.signs (fun _ => false) box21995_4_gram67_left = true :=
  Tree.checkToFrom_split_eq box21995_4_gram68_run box21995_4_gram68_left_eq box21995_4_gram68_right_eq box21995_4_gram69_checked box21995_4_gram74_checked

private theorem box21995_4_gram83_run : box21995_4_gram67_right.bind (run row21995Orientation.signs 0 0x0) = box21995_4_gram67_right :=
  run_from_zero row21995Orientation.signs 0 box21995_4_gram67_right

private def box21995_4_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_4_gram67_right 0 0 0 5 (184088319233202) false).map Grid.toRows)
private def box21995_4_gram83_left : Option (Grid 12) := box21995_4_gram83_leftRows.map Grid.ofRows
private theorem box21995_4_gram83_left_eq : splitChild? row21995Orientation.signs box21995_4_gram67_right 0 0 0 5 (184088319233202) false = box21995_4_gram83_left := by decide +kernel

private def box21995_4_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_4_gram67_right 0 0 0 5 (184088319233202) true).map Grid.toRows)
private def box21995_4_gram83_right : Option (Grid 12) := box21995_4_gram83_rightRows.map Grid.ofRows
private theorem box21995_4_gram83_right_eq : splitChild? row21995Orientation.signs box21995_4_gram67_right 0 0 0 5 (184088319233202) true = box21995_4_gram83_right := by decide +kernel

private def box21995_4_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_4_gram83_left.bind (run row21995Orientation.signs 32 0x978198719741946074ba719460b2b732713274914091b690b46094602130321074ba97b8738598b3b25360b2b732753291b0b690b490b390213032107385b253b351b251b051325021505310))).map Grid.toRows)
private def box21995_4_gram84_run0 : Option (Grid 12) := box21995_4_gram84_run0Rows.map Grid.ofRows
private theorem box21995_4_gram84_run0_eq : (box21995_4_gram83_left.bind (run row21995Orientation.signs 32 0x978198719741946074ba719460b2b732713274914091b690b46094602130321074ba97b8738598b3b25360b2b732753291b0b690b490b390213032107385b253b351b251b051325021505310)) = box21995_4_gram84_run0 := by decide +kernel

private def box21995_4_gram84_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_4_gram84_run0.bind (run row21995Orientation.signs 6 0x978198719741946074ba7194))).map Grid.toRows)
private def box21995_4_gram84_run32 : Option (Grid 12) := box21995_4_gram84_run32Rows.map Grid.ofRows
private theorem box21995_4_gram84_run32_eq : (box21995_4_gram84_run0.bind (run row21995Orientation.signs 6 0x978198719741946074ba7194)) = box21995_4_gram84_run32 := by decide +kernel

private theorem box21995_4_gram84_run : box21995_4_gram83_left.bind (run row21995Orientation.signs 38 0x978198719741946074ba719460b2b732713274914091b690b46094602130321074ba97b8738598b3b25360b2b732753291b0b690b490b390213032107385b253b351b251b051325021505310) = box21995_4_gram84_run32 :=
  run_from_eq row21995Orientation.signs 32 6 0x978198719741946074ba719460b2b732713274914091b690b46094602130321074ba97b8738598b3b25360b2b732753291b0b690b490b390213032107385b253b351b251b051325021505310 box21995_4_gram84_run0_eq (box21995_4_gram84_run32_eq)

def box21995_4_gram84 : Tree 12 := .close 38 0x978198719741946074ba719460b2b732713274914091b690b46094602130321074ba97b8738598b3b25360b2b732753291b0b690b490b390213032107385b253b351b251b051325021505310
private theorem box21995_4_gram84_checked : box21995_4_gram84.checkToFrom row21995Orientation.signs (fun _ => false) box21995_4_gram83_left = true :=
  Tree.checkToFrom_close_eq box21995_4_gram84_run (by decide +kernel)

private def box21995_4_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_4_gram83_right.bind (run row21995Orientation.signs 32 0x74ba709460b2b690b460946074ba60b2b690b46060b2b69097b860b2b732b6903210215360b2b6903210215360b2b6903210b253715321533210738598b32153b351b05121505310))).map Grid.toRows)
private def box21995_4_gram85_run0 : Option (Grid 12) := box21995_4_gram85_run0Rows.map Grid.ofRows
private theorem box21995_4_gram85_run0_eq : (box21995_4_gram83_right.bind (run row21995Orientation.signs 32 0x74ba709460b2b690b460946074ba60b2b690b46060b2b69097b860b2b732b6903210215360b2b6903210215360b2b6903210b253715321533210738598b32153b351b05121505310)) = box21995_4_gram85_run0 := by decide +kernel

private def box21995_4_gram85_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_4_gram85_run0.bind (run row21995Orientation.signs 4 0x74ba709460b2b690))).map Grid.toRows)
private def box21995_4_gram85_run32 : Option (Grid 12) := box21995_4_gram85_run32Rows.map Grid.ofRows
private theorem box21995_4_gram85_run32_eq : (box21995_4_gram85_run0.bind (run row21995Orientation.signs 4 0x74ba709460b2b690)) = box21995_4_gram85_run32 := by decide +kernel

private theorem box21995_4_gram85_run : box21995_4_gram83_right.bind (run row21995Orientation.signs 36 0x74ba709460b2b690b460946074ba60b2b690b46060b2b69097b860b2b732b6903210215360b2b6903210215360b2b6903210b253715321533210738598b32153b351b05121505310) = box21995_4_gram85_run32 :=
  run_from_eq row21995Orientation.signs 32 4 0x74ba709460b2b690b460946074ba60b2b690b46060b2b69097b860b2b732b6903210215360b2b6903210215360b2b6903210b253715321533210738598b32153b351b05121505310 box21995_4_gram85_run0_eq (box21995_4_gram85_run32_eq)

private def box21995_4_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_4_gram85_run32 0 0 1 11 (146969399315280) false).map Grid.toRows)
private def box21995_4_gram85_left : Option (Grid 12) := box21995_4_gram85_leftRows.map Grid.ofRows
private theorem box21995_4_gram85_left_eq : splitChild? row21995Orientation.signs box21995_4_gram85_run32 0 0 1 11 (146969399315280) false = box21995_4_gram85_left := by decide +kernel

private def box21995_4_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_4_gram85_run32 0 0 1 11 (146969399315280) true).map Grid.toRows)
private def box21995_4_gram85_right : Option (Grid 12) := box21995_4_gram85_rightRows.map Grid.ofRows
private theorem box21995_4_gram85_right_eq : splitChild? row21995Orientation.signs box21995_4_gram85_run32 0 0 1 11 (146969399315280) true = box21995_4_gram85_right := by decide +kernel

private def box21995_4_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_4_gram85_left.bind (run row21995Orientation.signs 32 0xa194a17491747491978198719471974174ba97b871949781b751b4609460712074ba7194709460b274914091b690b460946074baa1b997b860b2b73291b0b690b460b72098b3b25360b2b351b051))).map Grid.toRows)
private def box21995_4_gram86_run0 : Option (Grid 12) := box21995_4_gram86_run0Rows.map Grid.ofRows
private theorem box21995_4_gram86_run0_eq : (box21995_4_gram85_left.bind (run row21995Orientation.signs 32 0xa194a17491747491978198719471974174ba97b871949781b751b4609460712074ba7194709460b274914091b690b460946074baa1b997b860b2b73291b0b690b460b72098b3b25360b2b351b051)) = box21995_4_gram86_run0 := by decide +kernel

private def box21995_4_gram86_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_4_gram86_run0.bind (run row21995Orientation.signs 7 0xa194a17491747491978198719471))).map Grid.toRows)
private def box21995_4_gram86_run32 : Option (Grid 12) := box21995_4_gram86_run32Rows.map Grid.ofRows
private theorem box21995_4_gram86_run32_eq : (box21995_4_gram86_run0.bind (run row21995Orientation.signs 7 0xa194a17491747491978198719471)) = box21995_4_gram86_run32 := by decide +kernel

private theorem box21995_4_gram86_run : box21995_4_gram85_left.bind (run row21995Orientation.signs 39 0xa194a17491747491978198719471974174ba97b871949781b751b4609460712074ba7194709460b274914091b690b460946074baa1b997b860b2b73291b0b690b460b72098b3b25360b2b351b051) = box21995_4_gram86_run32 :=
  run_from_eq row21995Orientation.signs 32 7 0xa194a17491747491978198719471974174ba97b871949781b751b4609460712074ba7194709460b274914091b690b460946074baa1b997b860b2b73291b0b690b460b72098b3b25360b2b351b051 box21995_4_gram86_run0_eq (box21995_4_gram86_run32_eq)

def box21995_4_gram86 : Tree 12 := .close 39 0xa194a17491747491978198719471974174ba97b871949781b751b4609460712074ba7194709460b274914091b690b460946074baa1b997b860b2b73291b0b690b460b72098b3b25360b2b351b051
private theorem box21995_4_gram86_checked : box21995_4_gram86.checkToFrom row21995Orientation.signs (fun _ => false) box21995_4_gram85_left = true :=
  Tree.checkToFrom_close_eq box21995_4_gram86_run (by decide +kernel)

private def box21995_4_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_4_gram85_right.bind (run row21995Orientation.signs 29 0x974171909460974074ba7194709460b2b73240919781b6907490b460946097b891b571949583b753b25360b298b17491b351b05191b094607120))).map Grid.toRows)
private def box21995_4_gram87_run0 : Option (Grid 12) := box21995_4_gram87_run0Rows.map Grid.ofRows
private theorem box21995_4_gram87_run0_eq : (box21995_4_gram85_right.bind (run row21995Orientation.signs 29 0x974171909460974074ba7194709460b2b73240919781b6907490b460946097b891b571949583b753b25360b298b17491b351b05191b094607120)) = box21995_4_gram87_run0 := by decide +kernel

private theorem box21995_4_gram87_run : box21995_4_gram85_right.bind (run row21995Orientation.signs 29 0x974171909460974074ba7194709460b2b73240919781b6907490b460946097b891b571949583b753b25360b298b17491b351b05191b094607120) = box21995_4_gram87_run0 :=
  box21995_4_gram87_run0_eq

def box21995_4_gram87 : Tree 12 := .close 29 0x974171909460974074ba7194709460b2b73240919781b6907490b460946097b891b571949583b753b25360b298b17491b351b05191b094607120
private theorem box21995_4_gram87_checked : box21995_4_gram87.checkToFrom row21995Orientation.signs (fun _ => false) box21995_4_gram85_right = true :=
  Tree.checkToFrom_close_eq box21995_4_gram87_run (by decide +kernel)

def box21995_4_gram85 : Tree 12 := .split 36 0x74ba709460b2b690b460946074ba60b2b690b46060b2b69097b860b2b732b6903210215360b2b6903210215360b2b6903210b253715321533210738598b32153b351b05121505310 1 11 (146969399315280) box21995_4_gram86 box21995_4_gram87
private theorem box21995_4_gram85_checked : box21995_4_gram85.checkToFrom row21995Orientation.signs (fun _ => false) box21995_4_gram83_right = true :=
  Tree.checkToFrom_split_eq box21995_4_gram85_run box21995_4_gram85_left_eq box21995_4_gram85_right_eq box21995_4_gram86_checked box21995_4_gram87_checked

def box21995_4_gram83 : Tree 12 := .split 0 0x0 0 5 (184088319233202) box21995_4_gram84 box21995_4_gram85
private theorem box21995_4_gram83_checked : box21995_4_gram83.checkToFrom row21995Orientation.signs (fun _ => false) box21995_4_gram67_right = true :=
  Tree.checkToFrom_split_eq box21995_4_gram83_run box21995_4_gram83_left_eq box21995_4_gram83_right_eq box21995_4_gram84_checked box21995_4_gram85_checked

def box21995_4_gram67 : Tree 12 := .split 0 0x0 1 11 (135236266643701) box21995_4_gram68 box21995_4_gram83
private theorem box21995_4_gram67_checked : box21995_4_gram67.checkToFrom row21995Orientation.signs (fun _ => false) box21995_4_gram65_right = true :=
  Tree.checkToFrom_split_eq box21995_4_gram67_run box21995_4_gram67_left_eq box21995_4_gram67_right_eq box21995_4_gram68_checked box21995_4_gram83_checked

def box21995_4_gram65 : Tree 12 := .split 0 0x0 0 5 (162541575793228) box21995_4_gram66 box21995_4_gram67
private theorem box21995_4_gram65_checked : box21995_4_gram65.checkToFrom row21995Orientation.signs (fun _ => false) box21995_4_gram64_left = true :=
  Tree.checkToFrom_split_eq box21995_4_gram65_run box21995_4_gram65_left_eq box21995_4_gram65_right_eq box21995_4_gram66_checked box21995_4_gram67_checked

private def box21995_4_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_4_gram64_right.bind (run row21995Orientation.signs 1 0x98b1))).map Grid.toRows)
private def box21995_4_gram88_run0 : Option (Grid 12) := box21995_4_gram88_run0Rows.map Grid.ofRows
private theorem box21995_4_gram88_run0_eq : (box21995_4_gram64_right.bind (run row21995Orientation.signs 1 0x98b1)) = box21995_4_gram88_run0 := by decide +kernel

private theorem box21995_4_gram88_run : box21995_4_gram64_right.bind (run row21995Orientation.signs 1 0x98b1) = box21995_4_gram88_run0 :=
  box21995_4_gram88_run0_eq

def box21995_4_gram88 : Tree 12 := .close 1 0x98b1
private theorem box21995_4_gram88_checked : box21995_4_gram88.checkToFrom row21995Orientation.signs (fun _ => false) box21995_4_gram64_right = true :=
  Tree.checkToFrom_close_eq box21995_4_gram88_run (by decide +kernel)

def box21995_4_gram64 : Tree 12 := .split 15 0x502121303210215321303210215321303210215321303210215398b13210 1 11 (158702531986860) box21995_4_gram65 box21995_4_gram88
theorem box21995_4_gram64_checked : box21995_4_gram64.checkToFrom row21995Orientation.signs (fun _ => false) box21995_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box21995_4_gram64_run box21995_4_gram64_left_eq box21995_4_gram64_right_eq box21995_4_gram65_checked box21995_4_gram88_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
